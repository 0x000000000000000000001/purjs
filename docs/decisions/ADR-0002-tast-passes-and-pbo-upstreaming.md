# ADR-0002: TAST Passes and Future PBO Upstreaming

## Status

Accepted

## Context

`purjs` shares its `mu` frontend and TAST fork of `purescript-backend-optimizer` (PBO) with sibling AOT/JIT PureScript backends (`gopurs`, `purust`, `phpurs`). During `purjs` `v1.0.0` development, several general, semantics-preserving TAST-level optimization passes were authored in `src/Purjs/TastPass/` (such as thunk fusion, counted endomorphism fusion, cross-module static specialization, and TAST simplification) alongside `phpurs`'s `Phpurs.TastPass.*` passes.

Keeping target-agnostic TAST passes duplicated across individual backends accelerates initial prototyping, but creates long-term maintenance drift and prevents other backends from sharing improvements automatically.

## Decision

1. For `v1.0.0`, `src/Purjs/TastPass/` remains self-contained within `purjs` (strictly isolated from `CodeGen`, `JsPass`, `Printer`, `Frontend`, and `Build` via `npm run check:conventions`) so `purjs` can stabilize and ship cleanly without destabilizing sibling backends.
2. As a planned post-`1.0.0` milestone, target-agnostic TAST passes shared between `purjs`, `phpurs`, `gopurs`, and `purust` will be consolidated and upstreamed into the shared `purescript-backend-optimizer` TAST fork, leaving only JS-specific passes in `src/Purjs/JsPass/` and `src/Purjs/CodeGen/`.

## Consequences

- `purjs` `v1.0.0` ships with zero risk of regressions to `gopurs`, `phpurs`, or `purust`.
- Clean layer separation in `src/Purjs/TastPass/` guarantees that moving target-agnostic passes upstream into PBO later requires minimal refactoring.

