# Plan directeur `purjs`

**Description cible :**
> 🟨 A super-optimized PureScript-to-JavaScript compiler, leveraging its ubiquity (browsers, Node, Bun, Deno), JIT speed, and entire PureScript & npm ecosystems.

**Objectif :** amener `purjs` au même niveau d'aboutissement, de rigueur qualité, de documentation, de CI/CD, de packaging et de présence dans `polypurs` (ex `altbak.pub`) que `phpurs` (`v1.4.0`), tout en tirant parti de l'avantage structurel de JS : **zéro portage `purjs-*` à maintenir** (100 % de compatibilité drop-in avec le PureScript Registry et les `foreign.js` existants), codegen ESM inspiré de `purescript-backend-optimizer/backend-es` et de `purescript-iris/compiler-backend/javascript`, et optimisation dédiée aux moteurs JIT (V8 / Node.js, JavaScriptCore / Bun, navigateurs).

---

## Principes non négociables

- **Isolation par worktree :** travailler exclusivement dans `htdocs/purjs` et dans des worktrees dédiés (`htdocs/polypurs-purjs`, `htdocs/purescript-backend-optimizer-purjs`, `htdocs/mu-purjs`). Ne jamais modifier les checkouts principaux (`htdocs/polypurs` / `htdocs/altbak.pub`, `htdocs/purescript-backend-optimizer`, `htdocs/mu`) ni les worktrees d'autres backends.
- **Zéro portage `purjs-*` :** aucune réécriture ni fork des paquets du PureScript Registry. Toute accélération de FFI standard (`Data.Array`, `Data.Foldable`, `Effect.Ref`, `Control.Monad.ST`, `Data.String.*`, `Foreign.Object`, etc.) repose sur des contrats vérifiés (empreinte SHA-256 + signature) avec repli garanti sur le `foreign.js` original.
- **Compatibilité ABI JS aux frontières (modèle Arista `purs-backend-es` + PureScript 0.15) :** les représentations internes (workers exacts, `Effect` direct, régions privées, scalarisation TCO, hints `Int32`) sont libres à l'intérieur des modules `purjs`. Aux frontières publiques et FFI, `purjs` respecte l'ABI PureScript 0.15 standard (fonctions curriées, thunks `() => a`, records JS plats, et encodage ADT `{ tag, _1, ... }` + entiers bruts pour enums 0-arité, 100 % compatible avec les `foreign.js` du Registry qui reçoivent les constructeurs en arguments). La limite sur les rares anciens `foreign.js` inspectant `.value0` ou `instanceof` directement doit être documentée clairement dans `docs/ffi-contract.md` et `docs/limitations.md`.
- **Généralité stricte et empirisme :** chaque optimisation est une passe générale préservant la sémantique, validée par inspection du JS généré et profiling réel (`node --cpu-prof`, `--trace-opt`, `--trace-deopt`, `--trace-ic`, et contrôle croisé sous Bun / JavaScriptCore). Aucun pattern-match calibré sur un benchmark. Tests multi-types (`Int`, `Number`, `String`, `Boolean`, `Record`, ADT, `newtype`) et cas limites IEEE-754 (`NaN`, `-0.0`, `±Inf`, non-associativité flottante, overflow `Int` 32 bits, aliasing).
- **Parité multi-hôtes octet-pour-octet :** l'hôte JS (`bin/purjs.js`) et l'hôte natif autonome (`bin/purjs-native`, compilé via `purust`/Rust et optionnellement `gopurs`/Go) doivent produire exactement les mêmes fichiers JS, source maps et diagnostics JSON octet-pour-octet.
- **Pureté, budgets et zéro dette :** toutes les passes TAST et JsAst sont pures, sans mutation ni I/O ; tous les seuils sont centralisés dans `Purjs.Budget` ; architecture en couches vérifiée en CI (`0` erreur, `0` warning).
- **Visibilité GitHub :** conserver le dépôt en **Private** jusqu'au premier jalon démontrable (binaire natif autonome, suite `polypurs` complète verte + `b8x`, gains nets face à `purs` et Arista `purs-backend-es`, README et SVGs prêts), puis basculer en **Public**.

---

## Phase 0 : Fondation, worktrees et socle d'architecture

### 0.1 Environnement et worktrees dédiés
- [x] Créer les worktrees dédiés sans toucher aux checkouts principaux :
  - `htdocs/purescript-backend-optimizer-purjs` (branche dédiée `edge-purjs`)
  - `htdocs/mu-purjs` (branche dédiée `edge-purjs` ; inclut le fix `data StrInterner` préservant l'arité 1 sous `purust`)
  - `htdocs/polypurs-purjs` (branche dédiée `edge-purjs`, worktree créé depuis le dépôt `polypurs`)
- [x] Mettre à jour en lecture de référence `htdocs/purescript-iris` (utilisé pour l'inspection `compiler-backend/javascript/src/` et les benchmarks `iris` 151/151 + Extended).
- [x] Définir et figer la stratégie de mutualisation avec PBO (documentée dans `docs/decisions/ADR-0002-tast-passes-and-pbo-upstreaming.md`).

### 0.2 Squelette de dépôt (parité `phpurs`)
- [x] Initialiser les fichiers racine : `package.json`, `spago.yaml`, `spago.lock`, `Cargo.toml` (pour `build:native` via `purust`), `.gitignore`, `.gitattributes`, `.editorconfig`, `.prettierrc.json`, `.tidyrc.json`.
- [x] Ajouter les fichiers de gouvernance et licences : `LICENSE` (MIT), `NOTICE`, `THIRD_PARTY_NOTICES.md` (crédits `mu`, Arista PBO, `purescript-iris`, `phpurs`/`gopurs`/`purust`), `SECURITY.md`, `CODE_OF_CONDUCT.md`, `CONTRIBUTING.md`, `CHANGELOG.md`.
- [x] Créer `tools/check/toolchain.json` (épinglage exact de `pbo` et `mu`) et `bootstrap-sources.json` (épinglage exact de `pbo`, `mu`, `purust`, `gopurs`, `polypurs` ; sans section `libraries` de ports FFI puisque le Registry officiel est utilisé directement).

### 0.3 Architecture 10 couches (`src/`)
- [x] Mettre en place l'architecture modulaire calquée sur `phpurs`, avec frontières de dépendances vérifiées en CI (`npm run check:conventions`, 70 modules, 0 erreur, 0 warning) :
  1. **CLI & Orchestration :** `Main`, `Main.{Options,Init,Inputs,Selection,Prepare,Generate,GenerateNative,Watch,Outputs}` (+ `Main.js`, `Main.rs`, `Main.go`).
  2. **Core Leaves :** `Purjs.Budget`, `Purjs.Hash`, `Purjs.RuntimeNames`.
  3. **JS AST :** `Purjs.JsAst`, `Purjs.JsAst.*` (nœuds AST ES2022+ combinant la propreté de `backend-es` et `purescript-iris/compiler-backend/javascript/src/tree.rs`, analyse CFG/liveness/boucles, variables libres mémoïsées, métriques AST, échappement d'identifiants JS et mots réservés).
  4. **Frontend :** `Purjs.Frontend.*` (`mu` embarqué : `Compile`, `MuBridge`, `MuHost`, `MuHost.{Dag,Fs,Pack,Perf}`, `Path`, `SpagoSources`, `SpagoLock`, `SpagoYaml`).
  5. **FFI JS :** `Purjs.Foreign`, `Purjs.Foreign.*` (localisation/capture des `.js` à côté des `.purs`, parsing/validation des exports ESM `export const`/`export function`/`export { ... }`, détection des imports relatifs/npm, contrats SHA-256 `NativeCallbacks` et `Traversals`).
  6. **TAST Passes :** `Purjs.TastPass.*` (protocole commun `Protocol`, helpers `Common.*`, passes pures sur `BackendModule` / `NeutralExpr`).
  7. **Code Generation :** `Purjs.CodeGen`, `Purjs.CodeGen.*` (`Pipeline`, `Bindings`, `Tco`, `TcoHelpers`, `Effects`, `Expr.*`, `Intrinsics.*`, `Loops.*`, `ScalarRecord`).
  8. **JS AST Passes :** `Purjs.JsPass.*` (`Pipeline` + passes ciblées JIT V8/JSC).
  9. **Printer & Runtime :** `Purjs.Printer`, `Purjs.Printer.*` (`Call`, `Decl`, `DeclExact`, `Curry`, `Partial`, `Purity` pour `/*#__PURE__*/`, `SourceMap` v3 inspiré d'Iris `source_map.rs`, `File`, `EntryPoint`, `Bundle`, `Runtime`).
  10. **Build, Cache & Parallel :** `Purjs.Build.*` (`Cache`, `CacheKey`, `ModuleCache`, `ModuleState`, `NativeCache*`, `CacheBin`, `CacheWire*`, `StubCache`, `FfiDiagnostics`, `FileEmission`, `OutputManifest`, `Profile`, `PurmetaProfile`, `PurmetaBudget`, `RewriteLimit`, `Parallel`, `Watch`).

---

## Phase 1 : MVP compilateur bout-en-bout (`mu` + PBO + codegen JS + binaire natif)

### 1.1 Codegen JS socle (inspiré de `backend-es` + `purescript-iris`)
- [x] Implémenter le runtime partagé minimal (`runtime.js`, inspiré de `purescript-iris/compiler-backend/javascript/src/runtime.js`) :
  - initialisation paresseuse anti-cycles (`binding(name, init)`) ;
  - division et modulo entiers 32 bits conformes PureScript (`intDiv`, `intMod`, `y === 0 -> 0`) ;
  - helpers minimaux émis sélectivement (uniquement ce qui est utilisé).
- [x] Implémenter la traduction complète `BackendModule` -> `JsAst` -> ESM propre (socle MVP) :
  - modules ESM (`output/<Module>/index.js` + `foreign.js` copié/résolu + `runtime.js` partagé) ;
  - émissions `/*#__PURE__*/` sur les expressions top-level prouvées pures ;
  - ABI 100 % compatible `purs` aux frontières publiques et FFI (tags entiers pour enums 0-arité, constructeurs monomorphiques, currying, `Effect` = `() => a`, records JS plats, `for` natifs sur `ST.for`/`Effect.forE`/`ST.foreach`/`Effect.foreachE`) ;
  - TCO complet (self-recursion et mutual recursion -> boucles `while` propres) ;
  - modes de sortie : modulaire par défaut, `--bundle`, `--bundle-only`.
- [x] Compléter 1.1 :
  - validation fine des exports ESM dans `foreign.js` ;
  - émission de source maps v3 (`--source-maps`, `index.js.map`) et conservation de noms de fonctions lisibles dans les stack traces ;
  - compatibilité 100 % zéro-friction du mode **ESM modulaire** avec `esbuild`/Vite/Rollup/Node/Bun/Deno + bundling autonome (`--bundle` / `--bundle-only`) avec périmètre documenté dans `docs/ffi-contract.md` et `docs/deployment.md`.

### 1.2 CLI complète (parité `phpurs`)
- [x] Implémenter `purjs init [dir] [--force]` (projet starter zéro-dépendance exécutable directement avec `node` ou `bun`).
- [x] Implémenter le socle CLI : `--main`, `--output`, `--ffi`, `--dev`, `--release`, `--bundle`, `--bundle-only`, `--spago`, `--spago-test`, `--spago-package`, `--sources`, `--from-corefn`, `--emit-tcorefn`, `--force`, `--strict`, `--censor-codes`, `--json-errors`, `--rewrite-limit`, `--no-cache`, `--verbose`, `-q`/`--quiet`, `-v`/`-V`/`--version`, `-h`/`--help` + exclusions mutuelles et codes de sortie.
- [x] Compléter 1.2 : `--watch`, `--source-maps`, `--from-corefn` complet, `--profile-build`, `PURJS_JOBS`.

### 1.3 Cache incrémental, parallélisme et double hôte
- [x] Porter le système de cache modulaire v2 (`output/.purjs-cache/`, early-cutoff, persistance binaire, mode `--watch` sans démon).
- [x] Construire l'hôte JS (`npm run build` -> `bin/purjs.js` via `esbuild`).
- [x] Construire l'hôte natif autonome Rust (`npm run build:native` -> `bin/purjs-native` via `purust`) ; ajouter ensuite l'option Go (`build-native-go.sh`).
- [x] Mettre en place le wrapper `bin/purjs` (préfère `bin/purjs-native`, repli sur `bin/purjs.js` ou forcé via `PURJS_JS=1`).
- [x] Vérifier dès le MVP la parité stricte octet-pour-octet entre `bin/purjs.js` et `bin/purjs-native` (validée sur les 118 modules du Registry + bundle dans `tests/codegen/mvp.mjs` ; ajouter ensuite `tools/check/check-output-identity.mjs`).

---

## Phase 2 : Correctness totale (langage, FFI, Registry, applications réelles)

> **Priorité d'ordonnancement :** brancher `tests/passing/` (319+ fixtures Node + Bun) et `b8x` **dès la fin de la vague d'optimisations TAST actuelle**, avant d'empiler les passes JIT fines (3.4), afin de disposer d'un filet de sécurité complet contre les régressions subtiles.

### 2.1 Corpus officiel PureScript (`tests/passing/`)
- [x] Porter le runner `tools/test/run-passing.mjs` et le manifeste `tools/test/passing-fixtures.mjs` (zéro `purs`, dépendances du Registry officiel).
- [x] Passer **307/307 fixtures actives** de `tests/passing/` (`0` échec, `61` ignorées par manifeste) dans les 3 configurations :
  - Release modulaire (Node.js V8) ;
  - Release `--bundle-only` (Node.js V8) ;
  - `--dev` modulaire (Node.js V8).
- [x] Valider un passage complet sous **Bun (JavaScriptCore)** (`307/307` Release modulaire + bundle).

### 2.2 Corpus Golden et suites Codegen / FFI / CLI
- [x] Créer le corpus Golden (`tests/golden/run.mjs`) avec `7` snapshots JS & `.js.map` octet-pour-octet sur `4` cas.
- [x] Créer la suite `tests/codegen/` (`15` suites couvrant CLI, `init`, `--watch`, `--source-maps`, cache v2, `--from-corefn`, `--profile-build`, multi-types IEEE-754/`Int32`/ADTs/Records/TCO, repli contractuel SHA-256 FFI, `Purjs.TastPass`, `Purjs.JsPass` + Wave 2 multi-types, `Printer`).

### 2.3 Validation sur le PureScript Registry officiel et des applications réelles
- [x] Créer `tools/test/run-library-tests.mjs` : `36` paquets **officiels** du Registry (zéro `purjs-*`), validés en Release modulaire + bundle et `--dev` sur Node 24 (V8) et Bun 1.4 (JSC).
- [x] Valider `b8x` (2 711 modules workspace, 1 288 atteignables depuis `Test.Main`, ESM vérifié via `esbuild`, parité JS == Native sur 1 399 fichiers) et `examples/browser-demo` + `examples/task-list-api`.

---

## Phase 3 : Optimisation Runtime JIT (V8 & JSC) et Compilation

> **Méthode obligatoire :** avant chaque passe, mesurer la baseline `purjs` sur `polypurs`, inspecter le JS émis et profiler V8 (`node --cpu-prof`, `--trace-opt`, `--trace-deopt`, `--trace-ic`) + Bun (JSC). Valider que chaque passe est générale, préserve la sémantique multi-types et ne fait régresser ni V8 ni JSC.

### 3.1 Baseline empirique v0 et vagues d'optimisation (Wave 1 & Wave 2)
- [x] Mesurer `purjs` sur les 151/151 benchmarks `polypurs` (3 processus indépendants, oracles 100 % exacts) :
  - **151/151 total :** **`92.43 ms`** (`0.27x /JS`, `3.69x /C`, `μ/JS = 0.36x`, `Q₂/JS = 0.28x`, `Q₄/JS = 1.20x`, `G/JS = 0.17x`), devant `purs` (`340.71 ms`), `iris` (`285.56 ms`), Arista `purs-backend-es` (`226.37 ms`), JS FFI FP (`115.35 ms`) et `phpurs` (`234.32 ms`).
  - **148 benchs purs :** **`38.08 ms`** (devant JS FFI impératif `38.19 ms` !) + `ArrayIndexing` **`3.13 ms`** (devant JS FFI impératif `3.90 ms`).

### 3.2 Passes TAST (`Purjs.TastPass.*`)
- [x] `Simplify` (réductions `NeutralExpr`, eta-expansion `Abs (LetRec [(go, Abs ...)] go)`, projections records/ctors, constantes), `StaticSpec` (`RecSpec` + `NonRecInline` + dictionnaires cross-module), `CountedEndoFusion`, `ThunkFusion`, directives PBO (`Data.Generic.Rep`, `Data.Show`, `Effect.Ref`, `tailRecM`, `Data.Map.Internal`, `Data.Set`).

### 3.3 Intrinsics FFI JS contractuels (SHA-256 vérifié, zéro `purjs-*`)
- [x] `Effect.Ref`, `Control.Monad.ST.Ref`, `Data.Array`, `Data.Array.ST`, `Data.Foldable`, `Data.Functor`, `Data.FunctorWithIndex`, `Data.Traversable` (y compris `traverseArrayImpl` partiel 4-args), `Data.Eq`, `Data.Ord` (comparateurs monomorphiques dédiés par type primitif), `Data.Enum`, `Data.String.CodeUnits`, `Data.String.Common`, `Foreign.Object`, `Effect.Exception`, records fermés sans spread `{ ...r }`.

### 3.4 Passes JsAst dédiées JIT (V8 TurboFan & JSC FTL)
- [x] `EffectDirect` (compagnons `$e` + workers uncurried `$u`), représentation ADT zéro-tag singleton pour 2-ctors (`Nothing`/`Leaf`/`Nil` = `{}`, préservant `Data.Nullable`), littéraux objets inline par constructeur, `Math.imul` exact pour constantes `|k| <= 4194303`, `TcoRecordOpt` (scalarisation records/tuples TCO avec garde write-before-read `noAliasReadAfterAssign`), `ProductDeforest`, `MaybeDeforest`, `OrdDeforest`, `IifeSimplify` (aplatissement avec alpha-renaming, hoisting sur `return`/`const` unaires/binaires, inlining de `go` tail-called non récursifs), `LoopClean` (propagation de tags entiers + élimination de gardes complémentaires `===`/`!==` sûre pour `NaN`), `DeadLocal`, `ScalarInduction` (forme fermée O(1) `Math.imul` gardée sur `c >= 0`).

### 3.5 Temps de compilation mesurés (`b8x` 2 711 modules + 8 projets cold)
- [x] `b8x` (2 711 modules, cold + 3 éditions incrémentales) :
  - `purjs --dev` : cold **`3.17 s`**, lit **`0.18 s`**, struct **`0.17 s`**, shared **`0.20 s`** (total **`3.72 s`**, `0.08x` vs `purs` `48.21 s`, devant `phpurs --dev` `4.11 s` et `iris` `9.79 s`).
  - `purjs` Release : cold **`4.68 s`**, lit **`0.25 s`**, struct **`0.24 s`**, shared **`5.62 s`** (total **`10.79 s`**, `0.22x` vs `purs` `48.21 s`, incrémental total `6.11 s` devant `iris` `7.07 s`).
- [x] 8 projets cold (`2 671` modules, `3 144` fichiers identiques octet-pour-octet entre JS host et Rust native) : JS host `85.28 s` -> Rust Release **`11.38 s`** (`0.13x`) -> Rust `--dev` **`7.65 s`** (`0.09x`).

### 3.6 Vague nocturne pré-`v1.0.0` (Wave 2b, Wave 2c & Wave 3 ratios)
- [x] **Fix cache incrémental `b8x` (`inc_shared_utility` `Util.Json.String`) et élimination des passes quadratiques** : `purjs` Release `b8x` Total ramené à **`9.20 s`** (`0.19x` vs `purs` `48.21 s`, devant `iris` `9.79 s`, incrémental total **`4.46 s`** vs `iris` `7.07 s` ; `--dev` **`4.04 s`**, incrémental **`0.59 s`**) avec cache exact (`37` misses sur `Util.Json.String`) et complexité linéaire sur `CtorRewrap`, `IifeSimplify`, `LoopClean`, `DeadLocal`, `EitherUnbox`, `ProductDeforest` et `StaticSpec`.
- [x] **Wave 2b (JSON / `Argonaut` / FFI contractuels SHA-256)** : intrinsics `Data.Argonaut.Core` / `Data.Int` / `Foreign.Object` (`Object.hasOwn`) + déforestation `Either` / `Array.traverse` + repli contractuel testé (`JsonDecoding` `5.74 -> 2.79 ms`, `JsonTypedAst` `45.49 -> 29.92 ms`).
- [x] **Wave 2c (`Either` unboxing inter-procédural & `GenericDeforest`)** : compagnons internes `$r` avec retour direct non-boxé sur `Right` et classe privée `$runtime.$Left(err)` sur `Left` (réentrant, callbacks curriés d'arité arbitraire `k >= 1`, ABI publique `{ tag, _1 }` intacte) + déforestation `Data.Generic.Rep` (`genericEq`, `genericCompare`, `genericShow`).
- [x] **Wave 3 nocturne (ratios `G/JS`, `μ/JS`, `Q₂/JS`, `G/C`, `Q₄/JS`, passes générales multi-types)** :
  - **Wave 3a :** streaming `Data.String.CodePoints` (`codePointAt`, `uncons`, `take`, `drop`, `length`) et intrinsics `Data.Show` (`showIntImpl`, `showNumberImpl`, `showStringImpl`, `showArrayImpl`).
  - **Wave 3b :** repli compile-time `Record.Builder` sur lignes fermées et fusion directe de boucles `tailRec` / `tailRecM`.
  - **Wave 3c :** `RecSpec` inter-module et uncurried (`Data.Map.Internal`, `Data.Set`, HOFs récursifs `Fn3`), spécialisation 5-args `Data.Ord.ord<Prim>Impl`, et repli des tags constructeurs nullaires.
  - **Wave 3d :** `CtorRewrap`, généralisation curried `EitherUnbox` (`cbParams :: Map Int Int` + aplatissement IIFE `$Left`), `EtaLift` (`StateT`/`ReaderT`/`ExceptT`), spécialisation `Data.Show` sur records fermés, et scalarisation de records ternaires (`ProductDeforest.Ternary`).
  - **Résultats 151/151 finaux :** **`70.25 ms`** (`2.81x /C`, `0.21x /JS`, `G/JS = 0.127x`, `G/C = 9.09x`, `μ/JS = 0.29x`, `Q₂/JS = 0.22x`, `Q₄/JS = 1.12x`), `148/148` `AppWip` **`34.33 ms`** (devant JS FFI impératif `38.19 ms`), `ArrayIndexing` **`3.21 ms`** (devant JS FFI impératif `3.90 ms`), `Extended` **`15.05 s`** (`1.02x`).
- [x] **Clôture propre obligatoire** : rebuild final `bin/purjs.js` + `bin/purjs-native`, `npm run check` (`106` modules, `29` docs, `7/7` goldens, `22/22` tests codegen), `307/307` `tests/passing/` (Node + Bun, Release + `--dev`), `36` suites Registry, parité JS/Natif, `release-smoke`, `task-list-api`, re-mesures `polypurs` (`151/151` + `Extended` + `b8x`), régénération des `64` SVG `polypurs-purjs` et des `7` SVG `purjs`, commits propres sur `edge` et `edge-purjs`.

---

## Phase 4 : Intégration complète dans `polypurs` (`htdocs/polypurs-purjs`)

- [x] Créer `bin/purjs/` (`driver.py`, `run`, `diagnostics.py`, `campaign.py`, `b8x_compile_bench.py`, `compile_bench.py`) et `bin/iris/` + `bin/js/campaign_all.py` + 90 fichiers `*FFI.js` / `*FFICheatcode.js` complétant 151/151 sans aucune cellule vide.
- [x] Intégrer `purjs` et `iris` (JS) dans `polypurs-purjs/README.md` et `bin/gen-readme-charts.mjs` (64 SVGs générés et validés par `--check`) :
  1. `#### JavaScript` (151/151 complet sur les 6 colonnes : `official purs`, `Arista`, `iris`, `purjs`, `JS FFI FP`, `JS FFI imp.`) + `#### C (reference)`
  2. `#### Extended Results` (5/5 benchs : `iris` + `purjs`)
  3. `##### Focus on b8x` (`purjs` Release + `--dev`)
  4. `#### ... to JS` (8 projets cold : JS host vs Rust native Release & `--dev`, parité octet-pour-octet)

---

## Phase 5 : CI/CD, garde-fous qualité, Nix et pipeline de release (parité `phpurs`)

### 5.1 Outillage `tools/` et scripts `package.json`
- [x] `tools/build/` (`bundle.mjs`, `build-native.sh`, `fetch-native-deps.mjs`, `clean.mjs`).
- [x] `tools/check/` (`check-conventions.mjs`, `conventions-rules.mjs`, `conventions-baseline.json`, `check-docs.mjs`, `check-output-identity.mjs`, `check-shell.sh`, `check-commit-msg.mjs`, `check-toolchain.mjs`, `toolchain.json`).
- [x] `tools/docs/` (`sync-docs.mjs`, `gen-readme-charts.mjs` avec règle 5 tranches + `--check`).
- [x] `tools/test/` (`run-passing.mjs`, `passing-fixtures.mjs`, `run-library-tests.mjs`, `spago-helper.mjs`, `release-smoke.mjs`, `ci-benchmark-guard.mjs`).
- [x] Scripts `package.json` câblés dans `npm run check` (`check:toolchain`, `format:check`, `check:conventions`, `check:charts`, `check:docs`, `check:version-sync`, `check:shell`, `build`, `test:golden`, `test:codegen`).

### 5.2 Workflows GitHub Actions (`.github/workflows/`)
- [x] `.github/workflows/check.yml` (Node 22/24 + Bun, native build + `SHA256SUMS`, `passing-fixtures` 4 shards, `library-tests`, `benchmark-guard`, `nix`, garde `git status` propre).
- [x] `.github/workflows/release.yml` (Tier-1 `linux-amd64`, `linux-arm64`, `darwin-arm64`, attestations build provenance, tarball npm, draft GitHub Release).
- [x] `.github/workflows/publish.yml` (vérification attestations + OIDC Trusted Publishing npm + promotion release).

### 5.3 Installation multi-canaux
- [x] `install.sh` (SHA-256 vérifié, `--from-file`, `PURJS_VERSION`, `PURJS_INSTALL_DIR`).
- [x] `flake.nix`, `shell.nix`.
- [x] Configurer le Trusted Publisher npmjs.com pour le package `@keywinf/purjs` (actif et vérifié sur `v1.0.0` avec provenance Sigstore).

---

## Phase 6 : Exemples, Documentation complète, Assets et README miroir `phpurs`

### 6.1 Exemples exécutables (`examples/`)
- [x] `examples/README.md`, `examples/hello-world/`, `examples/hello-ffi/`, `examples/npm-ffi/`, `examples/task-list-api/` (e2e CRUD + persistance + `SIGTERM` modulaire/bundle/`--dev`), `examples/browser-demo/`.

### 6.2 Documentation complète (`docs/`)
- [x] `17` pages de documentation vérifiées par `check-docs.mjs --strict` (`29 docs checked: 0 errors, 0 warnings`) : `docs/{index,quickstart,cli,migration,deployment,nix,limitations,troubleshooting,ffi-contract,architecture,development,testing,quality,publication-scope}.md` et `docs/decisions/{README,ADR-0001-typed-es2022-abi,ADR-0002-tast-passes-and-pbo-upstreaming}.md`.

### 6.3 Assets visuels et `README.md` (structure miroir exacte de `phpurs`)
- [x] Assets de marque (`assets/purjs-logo-{badge,black,white}.png`) et schéma pipeline (`docs/assets/purjs-funnel.png`).
- [x] 7 SVGs Neon DSO dark générés via `tools/docs/gen-readme-charts.mjs` (`bench-runtime*`, `bench-b8x*`, `bench-b8x-inc*`, `?v=<sha8>` synchronisé et vérifié par `npm run check:charts`).
- [x] `README.md` finalisé (en-tête validé, structure sobre miroir `gopurs`/`purust`/`phpurs`, guides, LSP, développement).

---

## Phase 7 : Passage en Public et Release `v1.0.0`

### 7.1 Critères de passage Private -> Public (jalon « wahou »)
- [x] Binaire natif autonome fonctionnel (`bin/purjs-native`) avec `install.sh` vérifié.
- [x] **307/307 fixtures `tests/passing/`** vertes (Node + Bun) + 36 paquets du Registry officiel verts + `b8x` vert.
- [x] Campagne officielle `polypurs` archivée (3 processus, 151/151 oracles exacts) montrant un gain net face à `purs`, `iris` et Arista `purs-backend-es` (runtime ET compilation `b8x`).
- [x] `README.md` complet avec tous les SVGs générés et `npm run check` 100 % vert en local.
- [x] Basculer le dépôt `0x000000000000000000001/purjs` en **Public** (sur feu vert explicite).

### 7.2 Release `v1.0.0`
- [x] Synchroniser version `1.0.0` (`package.json`, `sync-docs.mjs`, `CHANGELOG.md`, `check:toolchain`, `bootstrap-sources.json`).
- [x] Pousser la branche / fusionner dans `main` et vérifier la CI GitHub Actions verte.
- [x] Bootstrap npm + OIDC Trusted Publishing (`@keywinf/purjs`) + tag annoté `v1.0.0` + `.github/workflows/publish.yml` (vérifié live : GitHub Release `v1.0.0`, `install.sh`, `@keywinf/purjs@1.0.0` avec provenance Sigstore).

---

## Phase 8 : Post-`v1.0.0` (`v1.0.1` & `v1.1+`) : Suites upstream, Application Results et optimisation des ratios

### 8.1 Suites de tests upstream Registry (`bin/modtest`) et CI
- [x] Créer `bin/modtest` (`tools/test/modtest-runner.mjs` + `tools/test/modtest-manifest.json`) exécutant les **vraies suites de tests upstream complètes** (`Test.Main`, QuickCheck, Spec, Aff, Parsing, Node stdlib, etc.) de 40 paquets majeurs du Registry PureScript officiel épinglés à `77.10.1` (zéro fork `purjs-*`, modes Release et `--dev`, Node et Bun).
- [x] Intégrer `bin/modtest` dans `.github/workflows/check.yml` (`upstream-modtest`, 4 shards avec cache git/spago) et corriger les 3 bugs révélés (`ArrayLoops/Sort.purs` `undefined`, `TailBool.purs` TCO `&&`/`||`, `StaticSpec/Support.purs` `UncurriedAbs`) avec tests de régression dédiés.
- [x] Distinguer clairement le smoke test synthétique (`tools/test/run-library-tests.mjs`) des vraies suites upstream (`bin/modtest`) dans `check.yml`, `README.md` et `docs/testing.md`.
- [ ] Suivi frontend `mu` : résoudre les 2 échecs typechecker `mu` rencontrés sur les tests upstream de `profunctor-lenses@v8.0.0` (subsomption rank-2 `Wander`) et `variant@v8.0.0` (`over` sur ligne ouverte), puis les ajouter au manifeste `bin/modtest`.

### 8.2 `Application Results` dans `polypurs` (`polypurs-purjs`)
- [x] Ajouter la colonne `purjs` dans `#### Application Results` de `polypurs-purjs/README.md` et mesurer `purjs` sur les 7 scénarios d'applications réelles (`CST` corpus `35.82 ms` / `0.56x`, `CST` fixture `4.98 ms` / `0.54x`, `tidy` `8.06 ms` / `0.54x`, `tidy` 10x `249.18 ms` / `0.79x`, `b8x` 287 tests `11.58 s` / `0.99x`, `gopurs` 50 packages `146.86 s` / `0.84x`, `phpurs` 20 projects `37.71 s` / `0.79x` ; total **`196.45 s`**, `0.84x /JS`, `μ/JS = 0.72x`, `Q₂/JS = 0.79x`, `Q₄/JS = 0.99x`, `G/JS = 0.71x`, 0 régression). Corriger les 2 bugs de solidité révélés sur `phpurs` (`Names.isCtorHelperName` dans `ProductDeforest` / `MaybeDeforest` / `TcoRecordOpt`) et `gopurs` (`TcoRecordOpt.Shape` sur les paramètres ADT opaques reconstruits en sortie de boucle) avec tests de régression dédiés.
- [x] Régénérer `docs/assets/charts/apps-go.svg` et `docs/assets/charts/apps-go-ratio-js.svg` via `bin/gen-readme-charts.mjs` dans `polypurs-purjs` (isolation worktree stricte).

### 8.3 Optimisation systématique des ratios (`G/JS`, `μ/JS`, `Q₂/JS`, `G/C`, `Q₄/JS`)

> **Règle stricte :** améliorer autant que possible l'ensemble des **ratios** (moyenne géométrique `G/JS` & `G/C`, moyenne arithmétique `μ/JS` & `μ/C`, médiane `Q₂/JS`, pire cas `Q₄/JS`) et non uniquement les temps totaux, **exclusivement par des passes générales et préservant la sémantique (zéro overfitting benchmark, tests multi-types obligatoires)**.

- [ ] Auditer par famille structurelle les pires ratios `purjs / js-fficc` et `purjs / purs` sur les 151 benchmarks (sans cibler de nom de test).
- [ ] Pousser la spécialisation récursive d'`Ord` / `Eq` et les passes collections générales (`ListFusion`, déforestation `Data.Map` / `Data.Set`, `EnumRegions` avec `Leaf`/`Nothing` unboxés, `RecordBuilder` compile-time).
- [ ] Renforcer les passes monadiques et génériques générales (`EffectDirect` étendu aux chaînes `Effect`/`ST`, `StateFusion` / `ReaderT` / `ExceptT`, `GenericDeforest` sur `Data.Generic.Rep`, `LetRecLift`, `CallbackSpecialization`).
- [ ] Optimisations JIT générales sur chaînes, boucles et formes d'objets (`StringCursor`, `RegexCursor` sticky `/.../y`, `HoistCafs`, `PropPromote`, `ShapeStabilize`, `SmiInt32`, `TailInline` calibré sur V8 TurboFan et JSC FTL).
- [ ] Consolider vers `purescript-backend-optimizer` (upstream / fork partagé) les passes TAST les plus transversales (`docs/decisions/ADR-0002-tast-passes-and-pbo-upstreaming.md`).
- [ ] Renforcements CI post-Noël (SBOM signé, qualification multi-essais, matrice PR `linux-arm64`).
- [ ] Re-mesurer 151/151 (`polypurs`) + `b8x` compile time + vérifier `307/307` `tests/passing/`, 36 suites Registry, multi-types et non-régression `Q₄/JS` avant chaque release `v1.1.x`.
