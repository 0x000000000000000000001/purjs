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
- [ ] Mettre à jour en lecture de référence `htdocs/purescript-iris` (si utile pour inspecter les dernières évolutions de `compiler-backend/javascript/src/`).
- [ ] Définir et figer la stratégie de mutualisation avec PBO : itérer librement dans `Purjs.TastPass.*` pour converger vite sur les perfs, puis prévoir un jalon explicite de remontée dans `purescript-backend-optimizer` des passes réellement agnostiques à la cible (`Simplify`, `StaticSpec`, `GenericDeforest`, `LetRecLift`, `ListFusion`, `StateFusion`, `CountedEndoFusion`, `ThunkFusion`, `PartialBindings`, `EnumRegions`) afin d'éviter une duplication durable avec `phpurs`.

### 0.2 Squelette de dépôt (parité `phpurs`)
- [x] Initialiser les fichiers racine : `package.json`, `spago.yaml`, `spago.lock`, `Cargo.toml` (pour `build:native` via `purust`), `.gitignore`, `.gitattributes`, `.editorconfig`, `.prettierrc.json`, `.tidyrc.json`.
- [x] Ajouter les fichiers de gouvernance et licences : `LICENSE` (MIT), `NOTICE`, `THIRD_PARTY_NOTICES.md` (crédits `mu`, Arista PBO, `purescript-iris`, `phpurs`/`gopurs`/`purust`), `SECURITY.md`, `CODE_OF_CONDUCT.md`, `CONTRIBUTING.md`, `CHANGELOG.md`.
- [x] Créer `tools/check/toolchain.json` (épinglage exact de `pbo` et `mu`) et `bootstrap-sources.json` (épinglage exact de `pbo`, `mu`, `purust`, `gopurs`, `polypurs` ; sans section `libraries` de ports FFI puisque le Registry officiel est utilisé directement).

### 0.3 Architecture 10 couches (`src/`)
- [ ] Mettre en place l'architecture modulaire calquée sur `phpurs`, avec frontières de dépendances vérifiées dès le départ :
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
- [ ] Compléter 1.1 (**priorité haute pour la prod / projets clients**) :
  - validation fine des exports ESM dans `foreign.js` (`MissingJsFfiExport`) ;
  - émission de source maps v3 (`--source-maps`, `index.js.map` inspiré d'Iris `source_map.rs`) et conservation de noms de fonctions lisibles dans les stack traces ;
  - contrat clair du bundling : garantir une compatibilité 100 % zéro-friction du mode **ESM modulaire** avec `esbuild`/Vite/Rollup/Node/Bun/Deno pour les apps avec packages npm, et soit blinder un vrai lexer ESM pour `--bundle` / `--bundle-only`, soit documenter explicitement le périmètre supporté sur les `foreign.js` complexes (imports multi-lignes, `export default`, `export * from`, dépendances npm externes).

### 1.2 CLI complète (parité `phpurs`)
- [x] Implémenter `purjs init [dir] [--force]` (projet starter zéro-dépendance exécutable directement avec `node` ou `bun`).
- [x] Implémenter le socle CLI : `--main`, `--output`, `--ffi`, `--dev`, `--release`, `--bundle`, `--bundle-only`, `--spago`, `--spago-test`, `--spago-package`, `--sources`, `--from-corefn`, `--emit-tcorefn`, `--force`, `--strict`, `--censor-codes`, `--json-errors`, `--rewrite-limit`, `--no-cache`, `--verbose`, `-q`/`--quiet`, `-v`/`-V`/`--version`, `-h`/`--help` + exclusions mutuelles et codes de sortie.
- [ ] Compléter 1.2 : `--watch`, `--source-maps`, `--from-corefn` complet, `--profile-build`, `--profile-purmeta`, `--purmeta-cache-mib`, `PURJS_JOBS`.

### 1.3 Cache incrémental, parallélisme et double hôte
- [ ] Porter le système de cache modulaire v1/v2 (`output/.purjs-cache/`, early-cutoff, `NativeCache`, `OutputManifest` préservant les éditions utilisateur, mode `--watch` en RAM sans démon).
- [x] Construire l'hôte JS (`npm run build` -> `bin/purjs.js` via `esbuild`).
- [x] Construire l'hôte natif autonome Rust (`npm run build:native` -> `bin/purjs-native` via `purust`) ; ajouter ensuite l'option Go (`build-native-go.sh`).
- [x] Mettre en place le wrapper `bin/purjs` (préfère `bin/purjs-native`, repli sur `bin/purjs.js` ou forcé via `PURJS_JS=1`).
- [x] Vérifier dès le MVP la parité stricte octet-pour-octet entre `bin/purjs.js` et `bin/purjs-native` (validée sur les 118 modules du Registry + bundle dans `tests/codegen/mvp.mjs` ; ajouter ensuite `tools/check/check-output-identity.mjs`).

---

## Phase 2 : Correctness totale (langage, FFI, Registry, applications réelles)

> **Priorité d'ordonnancement :** brancher `tests/passing/` (319+ fixtures Node + Bun) et `b8x` **dès la fin de la vague d'optimisations TAST actuelle**, avant d'empiler les passes JIT fines (3.4), afin de disposer d'un filet de sécurité complet contre les régressions subtiles.

### 2.1 Corpus officiel PureScript (`tests/passing/`)
- [ ] Porter le runner `tools/test/run-passing.mjs` et le manifeste `tests/runner/` (zéro `purs`, dépendances du Registry officiel).
- [ ] Passer **100 % des ~319+ fixtures actives** de `tests/passing/` dans les 3 configurations :
  - Release modulaire (Node.js V8) ;
  - Release `--bundle-only` (Node.js V8) ;
  - `--dev` modulaire (Node.js V8).
- [ ] Valider un passage complet sous **Bun (JavaScriptCore)** pour détecter toute dépendance accidentelle aux comportements spécifiques de V8.

### 2.2 Corpus Golden et suites Codegen / FFI / CLI
- [ ] Créer le corpus Golden (`tests/golden/run.mjs`) avec snapshots JS octet-pour-octet : ADT, TCO, records, arrays, branches, nullable, FFI, runtime, `/*#__PURE__*/`, source maps, entrypoints, bundle.
- [ ] Créer la suite `tests/codegen/` découpée en 6 familles :
  - `tests/codegen/tast/` (tests de contrat + cas limites multi-types pour chaque passe TAST)
  - `tests/codegen/codegen/` (TCO, `Effect`, `ST`, intrinsics, boucles)
  - `tests/codegen/jspass/` (chaque passe `JsPass` + replis + non-régression IEEE-754)
  - `tests/codegen/printer/` (ESM, échappement, priorité d'opérateurs, `/*#__PURE__*/`, source maps, bundle)
  - `tests/codegen/cli/` (tous les flags, exclusions mutuelles, `init`, `--watch`, `--dev`, `--strict`, `--censor-codes`, `--json-errors`, cache incrémental, manifeste)
  - `tests/codegen/ffi/` (compatibilité `foreign.js` ESM, currying, `Effect`, `EffectFn*`, `Fn*`, `Aff`, contrats SHA-256 + repli si `foreign.js` custom, compatibilité ESM modulaire avec `esbuild` et limites documentées de `--bundle-only`)
- [ ] Inclure des tests de propriétés (`fast-check`) et un test de couverture (`npm run test:coverage` via `c8`).

### 2.3 Validation sur le PureScript Registry officiel et des applications réelles
- [ ] Créer `tools/test/run-library-tests.mjs` pour exécuter les suites de tests des paquets **officiels** du Registry (sans aucun fork `purjs-*`) en modulaire et en bundle : `prelude`, `effect`, `console`, `arrays`, `strings`, `strings-extra`, `foldable-traversable`, `integers`, `numbers`, `enums`, `record`, `refs`, `st`, `lazy`, `unfoldable`, `ordered-collections`, `partial`, `unsafe-coerce`, `nullable`, `aff`, `argonaut-core`, `simple-json`, `variant`, `node-*`.
- [ ] Valider la compilation et l'exécution de projets réels majeurs :
  - `purescript-language-cst-parser` et `purescript-tidy` ;
  - `b8x` (2 711 modules, 287 tests, cold + incrémental + bundle) ;
  - `typurs` en mode Node (parité octet-pour-octet des `.js` émis et des diagnostics face à `purs`) ;
  - Un test front-end / navigateur (bundling avec `esbuild` ou `--bundle-only`, vérification tree-shaking et exécution sans APIs Node).

---

## Phase 3 : Optimisation Runtime JIT (V8 & JSC) et Compilation

> **Méthode obligatoire :** avant chaque passe, mesurer la baseline `purjs` sur `polypurs`, inspecter le JS émis et profiler V8 (`node --cpu-prof`, `--trace-opt`, `--trace-deopt`, `--trace-ic`) + Bun (JSC). Valider que chaque passe est générale, préserve la sémantique multi-types et ne fait régresser ni V8 ni JSC.

### 3.1 Baseline empirique v0
- [ ] Mesurer le MVP v0 (`mu` + fork PBO + codegen JS socle) sur les 151 benchmarks de `polypurs` et comparer ligne à ligne contre :
  - `purs` officiel (`340.71 ms` total sur 151 benchs) ;
  - Arista `purs-backend-es` (`166.18 ms` sur 106 benchs, `0.66x`) ;
  - JS FFI FP (`86.89 ms`) et JS FFI impératif (`62.86 ms`, `0.25x` total / `0.092x` `G/JS`) ;
  - `phpurs` (`234.32 ms` sur 151 benchs).
- [ ] Classer les goulots par famille structurelle (et non par nom de benchmark) dans `audit/`.

### 3.2 Passes TAST (générales, mutualisées avec PBO autant que possible)
- [ ] `Simplify` : réductions algébriques `NeutralExpr`, `PartialHof`, `CaseOfCase`, `Trichotomy` (excluant `Number`), `RecordBuilder` compile-time, `OrdDeforest` (y compris comparaisons lexicographiques), `DataElim`, `Lazy` (fusion `defer`/`force`), `Effects` (`modifyImpl`, déforestation `StateT`/`ReaderT`/`ExceptT` sur `Effect`/`Identity`), `ChurchBranch`.
- [ ] `StaticSpec` : spécialisation récursive des workers appelés avec dictionnaires/records ou closures statiquement connus (impact majeur sur V8 : passage d'Inline Caches mégamorphiques à monomorphiques).
- [ ] `GenericDeforest` : déforestation complète de `Data.Generic.Rep` (`genericEq`, `genericCompare`, `genericShow`).
- [ ] `LetRecLift` : unwrapping, eta-expansion, hoisting de méthodes de dictionnaires et propriétés constantes, lifting des `LetRec` locaux non-échappants (évite les allocations de closures par appel).
- [ ] `ListFusion` : déforestation de pipelines sur listes chaînées locales, cribles de progressions bornés, folds sur `Data.Array.rangeImpl`.
- [ ] `StateFusion`, `CountedEndoFusion`, `ThunkFusion`, `PartialBindings`, `CallbackSpecialization` : avec preuves strictes, gardes d'overflow/négatifs et replis garantis.
- [ ] `EnumRegions` : preuve de régions ADT privées fermées permettant des représentations légères (constructeurs vides -> `null`, tags entiers Smi, layouts monomorphiques sans exposer de représentation privée à l'extérieur).

### 3.3 Intrinsics FFI JS contractuels (SHA-256 vérifié, zéro `purjs-*`)
- [ ] `Effect.Ref` et `Control.Monad.ST.Ref` : accès direct `{ value }` / lecture / écriture / `modifyImpl` sans closures ni allocations intermédiaires.
- [ ] `Data.Array` et `Data.Foldable` : spécialisation contractuelle de `map`, `filter`, `foldlArray`, `foldrArray`, `mapMaybe`, `zip`, `unzip`, `rangeImpl`, `concatArray`, `snoc`, `sortBy`, `nub` en boucles `for (let i = 0, len = xs.length; i < len; i++)` monomorphiques (éliminer les spreads `[...a]` d'Arista qui pénalisent V8 et risquent un `RangeError` sur gros tableaux).
- [ ] `Data.Array.ST` : `new`, `peek`, `poke`, `push`, `pushAll`, `freeze`, `thaw`, `splice` en opérations natives + hoisting de longueur.
- [ ] `Record` et `Foreign.Object` : éviter le spread `{ ...r, k: v }` lorsque la shape du record est connue par le TAST ; émettre un littéral objet de shape fixe `{ k0: r.k0, ..., k: v }` (garantit une seule Hidden Class stable dans V8 et supprime la régression `2.10x` d'Arista sur `record/set-*`).
- [ ] `Data.String.CodeUnits`, `Data.String.CodePoints`, `Data.String.Regex` : accès direct `charCodeAt`, parcours par curseur d'offset (`StringCursor`), curseur regex sticky `/.../y` (`RegexCursor`) au lieu de `slice` en boucle.

### 3.4 Passes JsAst dédiées JIT (V8 TurboFan & JSC FTL)
- [ ] `EffectDirect` : compagnons directs sans thunk `() => ...` pour les chaînes `Effect`/`ST` intra-modules et entre modules `purjs`, plus inlining de feuilles compactes (wrappers thunk préservés aux frontières publiques/FFI).
- [ ] `TcoRecordOpt` : scalarisation des accumulateurs records/tuples dans les boucles `while (true)` (zéro allocation d'objet dans les boucles TCO).
- [ ] `SmiInt32` : exploitation du typage `Int` de `mu` pour émettre les opérations entières 32 bits (`| 0`, `Math.imul`) de façon cohérente afin de garder les variables dans la représentation Smi/Int32 de V8 sans transitions HeapNumber.
- [ ] `ShapeStabilize` : ordre canonique des clés d'objets, classes/constructeurs ou littéraux à shape unique par constructeur ADT, tags entiers Smi (`0, 1, 2...`) en interne, préservation des `PACKED_SMI_ELEMENTS` / `PACKED_DOUBLE_ELEMENTS` (éviter les tableaux `HOLEY`).
- [ ] `OrdSpec` : spécialisation des comparateurs `Ord` polymorphes pour types primitifs et paires.
- [ ] `HoistCafs` : hoisting paresseux des sous-expressions pures fermées (CAFs et slots LICM) hors des fonctions et boucles chaudes.
- [ ] `PropPromote` : hoisting des champs de records/ADTs en lecture seule invariants de boucle.
- [ ] `BranchClean` : élimination de code mort, `switch` sur tags entiers Smi, raffinement de tag sensible au chemin, CSE léger, suppression des temporaires TCO inutiles.
- [ ] `TailInline` : inlining de feuilles calibré empiriquement sur les budgets TurboFan (ne jamais dégrader l'inlining V8 par bloat de bytecode).
- [ ] `ScalarInduction` : formes fermées gardées pour boucles arithmétiques `Int` pures à pas constant.
- [ ] `StringCursor` & `RegexCursor` : curseurs entiers ASCII / sticky regex sur boucles TCO de chaînes.
- [ ] Cible de performance runtime : battre nettement `purs` officiel et Arista `purs-backend-es`, et viser la zone du JS impératif écrit à la main (`<= 0.35x` de `purs` en total et `<= 0.15x` en moyenne géométrique `G/JS` sur les 151 benchs, 151/151 `Stable`).

### 3.5 Optimisation des temps de compilation
- [ ] Profiler `purjs-native` sur `b8x` (2 711 modules) avec `--profile-build` et `--profile-purmeta`.
- [ ] Activer le parallélisme natif (workers sur PBO + codegen + printing) avec déterminisme topologique strict.
- [ ] Cible de performance compilation sur `b8x` :
  - Cold : `<= 5.5 s` en Release, `<= 3.5 s` en `--dev` (vs `25.92 s` pour `purs`, `2.72 s` pour `iris` non optimisé) ;
  - Incrémental 1 fichier (literal, export, shared utility) : `~0.20 s` en `--dev` et `<= 1.5 s` en Release sur utilitaire partagé (vs `20.02 s` pour `purs` et `2.35 s` pour `iris`).

---

## Phase 4 : Intégration complète dans `polypurs` (`htdocs/polypurs-purjs`)

- [ ] Créer `bin/purjs/` sur le modèle de `bin/php/` :
  - `bin/purjs/driver.py` (isolation des builds, `--stable`, `--wip-included`, `--dev`, `--bundle`, `--build-only`, `--run-only`, `--test`, `--x`)
  - `bin/purjs/run`
  - `bin/purjs/diagnostics.py` (`ArrayIndexing`, `JsonDecoding`, `JsonTypedAst`)
  - `bin/purjs/campaign.py` (campagne 3 processus indépendants, 100 % d'oracles, médianes)
  - `bin/purjs/compile_bench.py` (campagne cold multi-projets : hôte JS vs hôte natif Go/Rust Release & `--dev`, vérification d'identité octet-pour-octet)
- [ ] Ajouter les tests de validation générés (`test/native/purjs/generated.py`) et les scripts README (`bin/benchmark/purjs_readme.py`, `bin/benchmark/test_purjs_readme.py`).
- [ ] Intégrer `purjs` **et `purescript-iris` (JS)** (`htdocs/purescript-iris`, mis à jour via `git pull` si nécessaire) dans **toutes les sections pertinentes** de `polypurs/README.md` et `bin/gen-readme-charts.mjs` (avec calcul automatique des couleurs de barres sur 5 tranches) afin de comparer à armes égales `purs` officiel vs `iris` vs `Arista` (`purs-backend-es`) vs `purjs` :
  1. **Core stresstest (`#### JavaScript`) :** colonnes `purjs` (V8 JIT, 151/151 benchs, progression `WIP` -> `Stable`) et `iris` (JS), colonnes ratios `/C` et `/JS`, régénération `core-javascript*.svg`.
  2. **Extended (`srx/`) :** colonnes `purjs` et `iris` (JS) (`FileOps`, `STArray`, `StringOps`, `AffOperations`, `Parallelism`), régénération `extended*.svg`.
  3. **Application runtime (`CST`, `tidy`, `b8x`, `gopurs`, `phpurs`) :** mesurer `purjs` et `iris` (JS) en face de `purs` JS (et Go/Rust) sur de vraies apps, avec régénération des SVGs correspondants.
  4. **Compilation times (`Focus on b8x`, 2 711 modules) :** colonnes `purjs (Release)` et `purjs (--dev)` en face de `purs`, `iris`, `mu`, régénération `compile-b8x*.svg`.
  5. **Compilation times (`#### ... to JS`) :** nouvelle section dédiée comparant `purs`, `iris`, `purjs` JS host et `purjs` Native Go/Rust (Release & `--dev`) sur un panel représentatif de ~20 projets PureScript (paquets Registry + `AppStable` + `b8x`), avec SVGs `compile-js*.svg`.
- [ ] Créer aussi le driver `bin/iris/` (ou intégrer le runner JS de `purescript-iris`) dans `polypurs-purjs` avec validation 100 % des oracles et campagnes 3 processus indépendants archivées dans `docs/benchmark-results/`.
- [ ] Archiver les campagnes brutes validées sur Apple M4 Pro dans `docs/benchmark-results/YYYY-MM-DD-purjs-*.json`.

---

## Phase 5 : CI/CD, garde-fous qualité, Nix et pipeline de release (parité `phpurs`)

### 5.1 Outillage `tools/` et scripts `package.json`
- [ ] `tools/build/` : `bundle.mjs`, `build-native.sh` (Rust/`purust`), `build-native-go.sh` (Go/`gopurs`), `fetch-native-deps.mjs`, `clean.mjs`.
- [ ] `tools/check/` :
  - `check-conventions.mjs`, `conventions-rules.mjs`, `conventions-baseline.json` (frontières de couches, taille modules/fonctions, imports propres, parité FFI hôtes, 0 dette)
  - `check-docs.mjs` (liens Markdown, ancres, cohérence linguistique)
  - `check-output-identity.mjs` (parité JS == Native sur les exemples en Release, `--dev`, `--bundle`)
  - `check-shell.sh` (`bash -n` + `shellcheck -x` sur `install.sh`, `bin/*`, `tools/*/*.sh`)
  - `check-commit-msg.mjs` (validation des titres de PR / commits)
  - `check-tast.mjs`
  - `check-toolchain.mjs` + `toolchain.json` (cohérence `toolchain.json`, `bootstrap-sources.json`, `flake.lock`)
- [ ] `tools/docs/` :
  - `docs-source-map.mjs` (`--check` et génération de `docs/compiler/source-map.md`)
  - `sync-docs.mjs` (synchronise et vérifie la version `package.json` dans `src/Main/Options.purs`, `flake.nix`, `install.sh`, `README.md`, `docs/quality.md`, `docs/publication-scope.md`)
  - `gen-readme-charts.mjs` (génération des SVGs Neon DSO dark dans `docs/assets/` avec la règle de coloration normalisée 5 tranches + `--check` en CI)
- [ ] `tools/test/` :
  - `run-passing.mjs`, `passing-fixtures.mjs`
  - `run-library-tests.mjs`, `spago-helper.mjs`
  - `release-smoke.mjs` (CLI, `install.sh --from-file`, `purjs init`, FFI, exemples)
  - `ci-benchmark-guard.mjs` + `bench-guard-config.mjs` (garde-fou 2 couches sur `polypurs` épinglé : Couche 1 déterministe 0 % bruit avec 148/148 oracles + sentinelles structurelles JS + invariants `--profile-build`, Couche 2 plafonds compil/runtime calibrés par boucle de référence JS pure sur le runner + `$GITHUB_STEP_SUMMARY`)
- [ ] Configurer tous les scripts `package.json` à parité `phpurs` (`build`, `build:native`, `build:native:go`, `check`, `check:conventions`, `check:source-map`, `docs:source-map`, `check:docs`, `sync:docs`, `check:shell`, `check:commit`, `check:toolchain`, `check:identity`, `format`, `format:check`, `test:golden`, `golden:update`, `test:codegen`, `test:coverage`, `test:smoke`, `test:passing`, `test:libraries`, `test:bench-guard`, `prepare`, `prepublishOnly`).

### 5.2 Workflows GitHub Actions (`.github/workflows/`)
- [ ] `.github/workflows/check.yml` (bloquant sur `main` et PR) :
  - Job `check` (matrice Node `22`, `24` + contrôle Bun) : `check:commit`, `check:toolchain`, `format:check`, `check:conventions`, `check:source-map`, `check:docs`, `check:shell`, `build`, `test:golden`, `test:codegen`, `test:smoke`, e2e exemples, `test:coverage` (non bloquant).
  - Job `native-build` (`ubuntu-24.04`) : build `bin/purjs-native` depuis `purust` épinglé, vérification parité JS == Native, smoke + e2e exemples, émission et upload de `purjs-native-linux-amd64` + son `SHA256SUMS` (vérifié dans les jobs aval), plus vérification `git status --porcelain --untracked-files=all` propre après tests.
  - Job `passing-fixtures` (4 shards parallèles) : vérification checksum du binaire candidat, 319+ fixtures en Release (modulaire + bundle) et `--dev` modulaire (Node + passe Bun), plus vérification arbre git propre.
  - Job `library-tests` : suites de tests des paquets Registry officiels en modulaire + bundle.
  - Job `benchmark-guard` : garde-fou 2 couches sur `polypurs` épinglé (148/148 oracles + sentinelles + plafonds calibrés, avec A/B same-runner contre le dernier artifact `main` en best-effort si rapide).
  - Job `nix` : `nix flake check`, `nix build .#default`, `nix develop`.
  - *(Post-`v1.0.0` / `v1.1` : durcissement supply-chain façon `gopurs` : SBOM + inventaire de dépendances signé, comparaison multi-builders des tarballs npm, tests `linux-arm64` sur PR et tests unitaires dédiés aux scripts CI).*
- [ ] `.github/workflows/release.yml` (tags `vX.Y.Z` / `-rc.N` + `workflow_dispatch`) :
  - Matrice Tier-1 : `linux-amd64` (`ubuntu-24.04`), `linux-arm64` (`ubuntu-24.04-arm`), `darwin-arm64` (`macos-15`).
  - Build binaire natif + `SHA256SUMS` + smoke + e2e + parité JS == Native (`linux-amd64`, `darwin-arm64`).
  - Pack tarball npm (`purjs-X.Y.Z.tgz` + `npm-SHA256SUMS` sur `linux-amd64`).
  - Attestations `actions/attest-build-provenance@v2` sur tous les binaires, checksums et tarball npm.
  - Création d'une **draft** GitHub Release (`publish-draft`).
- [ ] `.github/workflows/publish.yml` (`workflow_dispatch` sur tag revu) :
  - Vérification des attestations (`gh attestation verify`) et `sha256sum -c`.
  - Publication npm via **OIDC Trusted Publishing** (`npm publish --provenance --access public`, Node 24 / npm 11+, canaux `latest` et `next`).
  - Re-téléchargement depuis le registre npm, comparaison octet-pour-octet avec le tarball candidat, smoke test `bin/purjs.js --version`.
  - Promotion de la GitHub Release de draft à publiée.

### 5.3 Installation multi-canaux
- [ ] `install.sh` : installation autonome dans `~/.local/bin` ou `PURJS_INSTALL_DIR`, épinglage `PURJS_VERSION`, vérification SHA-256 automatique, flag `--from-file` pour tests smoke, compatible macOS arm64 / Linux amd64 / Linux arm64.
- [ ] `flake.nix`, `flake.lock`, `shell.nix` : `nix run`, `nix build`, `nix develop`, `nix flake check`.
- [ ] Configuration Trusted Publisher npmjs.com pour le package `purjs` (avant la première publication npm).

---

## Phase 6 : Exemples, Documentation complète, Assets et README miroir `phpurs`

### 6.1 Exemples exécutables (`examples/`)
- [ ] `examples/README.md`
- [ ] `examples/hello-world/` : projet zéro-dépendance exécutable sur Node, Bun et Deno.
- [ ] `examples/hello-ffi/` : interopérabilité FFI JS standard (`.js` ESM à côté du `.purs`, fonctions pures, `Effect`, `Aff` / `Promise`).
- [ ] `examples/npm-ffi/` : intégration directe d'un package npm standard sans glue inutile.
- [ ] `examples/task-list-api/` : application e2e complète (API HTTP JSON + persistance SQLite via `node:sqlite`, arrêt propre `SIGTERM`, `test.mjs` exécuté en modulaire, `--bundle-only` et `--dev` en CI).
- [ ] `examples/browser-demo/` (léger) : vérification de la compatibilité navigateur (ESM / `--bundle-only`, taille de bundle, tree-shaking).

### 6.2 Documentation complète (`docs/`, parité `phpurs/docs/index.md`)
- [ ] Guides utilisateurs :
  - `docs/index.md`
  - `docs/quickstart.md`
  - `docs/cli.md`
  - `docs/migration.md` (migrer depuis `purs` + `spago` ou `purs-backend-es` en quelques secondes)
  - `docs/deployment.md` (Node.js, Bun, Deno, Browser / esbuild / Vite, Edge Workers, source maps)
  - `docs/nix.md`
  - `docs/limitations.md`
  - `docs/troubleshooting.md`
- [ ] FFI & Runtime JS :
  - `docs/ffi-contract.md` (ABI JS officielle préservée, `runtime.js`, contrats intrinsics SHA-256)
  - `docs/ffi-boundaries.md` (primitives hôte JS / Rust / Go du compilateur)
- [ ] Architecture & Internals :
  - `docs/architecture.md`
  - `docs/compiler.md`
  - `docs/compiler/pipeline.md`
  - `docs/compiler/passes.md` (cartes de contrat complètes : preuves, réécritures, budgets, replis, tests pour toutes les passes TAST et JsAst)
  - `docs/compiler/lowering.md`
  - `docs/compiler/printing.md` (ESM, `/*#__PURE__*/`, source maps, bundling)
  - `docs/compiler/emission.md`
  - `docs/compiler/diagnostics.md`
  - `docs/compiler/source-map.md` (auto-généré par `docs-source-map.mjs`)
- [ ] Cache, Profiling & Diagnostics :
  - `docs/cache.md`
  - `docs/build-profile.md`
  - `docs/purmeta-profile.md`
  - `docs/purmeta-storage.md`
  - `docs/optimizer-diagnostics.md`
- [ ] Gouvernance, Qualité & Releases :
  - `docs/development.md`
  - `docs/conventions.md`
  - `tools/README.md`
  - `docs/decisions/README.md` + ADRs (`0001-passes-are-pure.md`, `0002-purs-ffi-abi-boundary.md`, `0003-runtime-abi-is-versioned.md`, `0004-budgets-are-safety-valves.md`, `0005-docs-language-and-structure.md`, `0006-cache-key-includes-preceding-modules.md`, `0007-sha256-ffi-intrinsic-contracts.md`)
  - `docs/quality.md` (tableaux des gates CI + baselines `polypurs` runtime, `b8x` et cold compilation)
  - `docs/publication-scope.md` (politique SemVer `1.x`, surfaces stables vs expérimentales, plateformes Tier-1, runtimes JS supportés)
  - `docs/benchmark-protocol.md` (protocole M4 Pro + garde-fou CI 2 couches)
  - `docs/release.md` (checklist pré-release, GitHub Release, OIDC npm, politique de rollback)
  - `tests/codegen/README.md`, `tests/golden/README.md`, `tests/runner/README.md`, `audit/README.md`

### 6.3 Assets visuels et `README.md` (structure miroir exacte de `phpurs`)
- [ ] Créer les assets de marque :
  - `assets/purjs-logo-badge.png`, `assets/purjs-logo-black.png`, `assets/purjs-logo-white.png`
  - `docs/assets/purjs-funnel.png` (schéma pipeline single-binary : PureScript -> `purjs` -> ESM / bundle optimisé, zéro GHC, zéro `purs`)
- [ ] Générer les SVGs Neon DSO dark via `tools/docs/gen-readme-charts.mjs` (couleurs calculées automatiquement sur 5 tranches, cache-busting `?v=<hash>` synchronisé) :
  - `docs/assets/bench-runtime.svg` et `docs/assets/bench-runtime-ratio-js.svg` (`purjs` vs `purs-backend-es` vs `iris` vs JS FFI imp. vs `purs` JS)
  - `docs/assets/bench-b8x.svg` et `docs/assets/bench-b8x-ratio-js.svg` (`mu`, `purjs --dev`, `purjs`, `iris`, `purs`)
  - `docs/assets/bench-b8x-inc.svg` et `docs/assets/bench-b8x-inc-ratio-js.svg` (incrémental 3 scénarios sur 2 711 modules)
  - `docs/assets/bench-compile.svg` et `docs/assets/bench-compile-ratio-js.svg` (N projets cold : natif vs hôte JS)
- [ ] Rédiger `README.md` en suivant exactement la structure de `phpurs` :
  1. En-tête centré (badge logo, `🟨 purjs`, promesse vitesse runtime + compilation depuis un binaire unique, `Zero GHC · Zero purs · 100% PureScript Registry & npm compatible`) + paragraphe d'intro + encart issues + image `purjs-funnel.png`
  2. `Try it and delete it (no global install)` (snippet `/tmp/purjs-try`, `install.sh`, `purjs init hello`, `../purjs --main Main`, `node output/Main/index.js`, nettoyage)
  3. `Quick start` (install global, `purjs init`, projet Spago existant Release / `--dev --watch` / `--bundle-only`, `<details>` épinglage version / `npm` / Nix / téléchargement manuel géré par `sync-docs.mjs`)
  4. `Performance` :
     - `Runtime` (2 SVGs + liens table `polypurs#javascript` et `extended-results`)
     - `Compilation` (4 SVGs `b8x` cold + incrémental + liens `polypurs` `b8x` et `... to JS`)
  5. `100% PureScript Registry & npm compatible` (explique pourquoi il n'y a aucun `purjs-*` à installer : `spago.yaml` standard inchangé + intrinsics contractuels SHA-256 automatiques)
  6. `Why purjs?` (vitesse V8/JSC proche du JS impératif, compilation incrémentale sub-seconde, zéro portage FFI, navigateur + Node/Bun/Deno, ESM tree-shakeable + source maps, production-ready)
  7. `Standard JS & npm FFI` (exemple concret `.purs` + `.js` ESM standard montrant la compatibilité 100 % drop-in)
  8. `Guides` (tableau de navigation complet vers `docs/*`)
  9. `Editor and LSP` (`purescript-language-server` / `iris`, snippet `.vscode/settings.json` avec `"purescript.buildCommand": "purjs --dev --json-errors --main Main"`)
  10. `Development` (`./bin/setup`, `npm ci`, `npm run build:native`, `npm run check`)
  11. `Credits and license`

---

## Phase 7 : Passage en Public et Release `v1.0.0`

### 7.1 Critères de passage Private -> Public (jalon « wahou »)
- [ ] Binaire natif autonome fonctionnel (`purjs-native`) avec `install.sh` vérifié.
- [ ] **100 % des fixtures `tests/passing/`** vertes + suites du Registry officiel vertes + `b8x` vert.
- [ ] Campagne officielle `polypurs` archivée (3 processus, 151/151 oracles exacts) montrant un gain net et reproductible face à `purs` officiel et Arista `purs-backend-es` (en runtime ET en temps de compilation sur `b8x`).
- [ ] `README.md` complet avec tous les SVGs générés et `npm run check` 100 % vert en CI.
- [ ] Basculer le dépôt `0x000000000000000000001/purjs` en **Public**.

### 7.2 Release `v1.0.0`
- [ ] Synchroniser version `1.0.0` (`package.json`, `sync-docs.mjs`, `CHANGELOG.md`, `check:toolchain`).
- [ ] Vérifier CI 100 % verte sur `main` (`check`, `native-build`, `passing-fixtures 1..4`, `library-tests`, `benchmark-guard`, `nix`).
- [ ] Bootstrap npm + OIDC Trusted Publishing pour `purjs` (nom vérifié libre sur npm) : publier une pré-version `1.0.0-rc.1` en local (`npm publish --access public --tag next`) juste avant le passage Public pour créer la page `/access`, configurer le Trusted Publisher GitHub Actions (`publish.yml`), puis laisser `publish.yml` publier `purjs@1.0.0` en OIDC avec `--provenance`.
- [ ] Créer et pousser le tag annoté `v1.0.0`, vérifier les 3 builds Tier-1 (`linux-amd64`, `linux-arm64`, `darwin-arm64`) + attestations + draft GitHub Release.
- [ ] Exécuter `.github/workflows/publish.yml`, vérifier la propagation npm octet-pour-octet et tester `install.sh` en conditions réelles.
