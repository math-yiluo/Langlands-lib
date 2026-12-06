# Testing geometric connectedness on finite separable extensions

Module `StacksFrontier.RingTheory.GeometricallyConnected.Criteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.isGeometricallyConnected_iff_forall_finite_separable`: let `k` be a field and `R` a `k`-algebra. Then `R` is geometrically connected over `k` (`Algebra.IsGeometricallyConnected`: `Spec (K ⊗[k] R)` connected for every field extension `K/k`) if and only if `Spec (K ⊗[k] R)` is connected for every finite separable extension `K/k` in the universe of `k`. It restates `Stacks.GeometricallyConnectedCriterion.solution`.

The forward direction is immediate. For the converse, an idempotent of `k^sep ⊗[k] R` comes from `K ⊗[k] R` for a finite separable subextension `K`, so it is `0` or `1` and `Spec (k^sep ⊗[k] R)` is connected. For an arbitrary `K`, embed `k^sep` into an algebraic closure `K̄` of `K`; the injections `K ⊗[k] R → K̄ ⊗[k] R ≅ K̄ ⊗[k^sep] (k^sep ⊗[k] R)` carry idempotents to idempotents, and connectedness over the separably closed `k^sep` survives base change to `K̄`. Connectedness includes nonemptiness, which gives `R ≠ 0`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [037S](https://stacks.math.columbia.edu/tag/037S) | `isGeometricallyConnected_iff_forall_finite_separable` | Geometric connectedness of a `k`-algebra need only be tested on the finite separable extensions of `k`. Condition (1) of the lemma is `Algebra.IsGeometricallyConnected` (Stacks 037T), which is that condition verbatim; `Spec` is `PrimeSpectrum` and `connected` is `ConnectedSpace`, which includes nonemptiness as the source's notion does. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 8.4.5 | `isGeometricallyConnected_iff_forall_finite_separable` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyConnected/Criteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
