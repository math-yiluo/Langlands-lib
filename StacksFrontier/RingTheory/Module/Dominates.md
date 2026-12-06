# Domination of module maps tested on finitely presented modules

Module `StacksFrontier.RingTheory.Module.Dominates`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `LinearMap.Dominates`: for a commutative semiring `R : Type u` and linear maps `f : M → N`, `g : M → M'`, `g.Dominates f` means `ker (f.rTensor Q) ≤ ker (g.rTensor Q)`, that is `Ker(f ⊗ id_Q) ⊆ Ker(g ⊗ id_Q)` in `M ⊗[R] Q`, for every `R`-module `Q : Type u`. The test modules lie in the universe of the ring.
- `LinearMap.dominates_iff_forall_finitePresentation` (Stacks 059C), the same as `Stacks.Modules.Domination.solution`: over a commutative ring `R` with `Small.{v} R` and `M : Type v`, `g.Dominates f` holds if and only if the containment holds for every finitely presented `R`-module `Q : Type v`.
- `LinearMap.Dominates.ker_rTensor_le`: over a commutative ring, domination gives the containment for test modules in any universe, with no smallness hypothesis.

The proof is the colimit argument made elementwise. An element of `M ⊗ Q` killed by `f ⊗ id_Q` already comes from a finitely generated submodule of `Q` where it is killed; lifting along a surjection `Rⁿ → Q₁` and dividing `Rⁿ` by the finitely many relations witnessing the vanishing gives a finitely presented `Q'` mapping to `Q` and an element of `M ⊗ Q'` killed by `f ⊗ id`. The containment at `Q'` then pushes forward to `Q`. `Shrink` moves finitely presented test modules between the universes of `R` and `M`; this is where `Small.{v} R` is used.

The last module docstring of the file announces a pushout of the span `M' ← M → N` and the equivalence of domination with universal injectivity of `M' → N'`; none of this is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059B](https://stacks.math.columbia.edu/tag/059B) | `LinearMap.Dominates` | Domination is spelled out as containment of the kernels of the two maps tensored with the identity of the test module. |
| [059C](https://stacks.math.columbia.edu/tag/059C) | `LinearMap.dominates_iff_forall_finitePresentation` | Domination is the project's `LinearMap.Dominates`; the containment of kernels is the containment of the kernels of the maps tensored with the identity of the test module. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/Dominates.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 11 are kept. The 10 left out are not needed by the results for which the extract is made: `dominates_iff_pushoutInl_universallyInjective`, `dominates_of_pushoutInl_universallyInjective`, `moduleMapPushout`, `pushoutInl`, `pushoutInl_universallyInjective_of_dominates`, `pushoutInr`, `pushoutRel`, `pushout_comm`, `rTensor_prod_ext`, `rTensor_pushoutRel_exact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 5 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
