# Finiteness of coherent cohomology on Proj

Module `StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒜` be an ℕ-graded ring with `𝒪(1)` invertible on `Proj 𝒜`, `R` a Noetherian ring and `f : Proj 𝒜 ⟶ Spec R` proper. `forall_moduleFinite_cohomology_of_twists` proves `H^q(Proj 𝒜, 𝒢)` finite over `R` for every coherent `𝒢` and all `q`. It assumes the identification of every integer tensor power of `𝒪(1)` with the corresponding twist, the negative-twist quotient property, coherence of every twist, and finiteness of every twist cohomology group. The quotient property yields epimorphisms from finite sums of twists onto coherent modules, allowing cohomological dévissage. The scalar action is via the pullback of global functions along `f`.

`isProper_projToSpecCoeff` proves the polynomial coefficient morphism `Proj R[T₀, …, Tₙ] ⟶ Spec R` proper, by identifying it with the proper projective-space model. For `n = m + 1`, `forall_moduleFinite_cohomology_projectiveSpace` applies the criterion using degree-one generation, ampleness and finite twist cohomology. `forall_isCoherent_rightDerived_projectiveSpace` uses this finiteness over the affine base to obtain coherence of `R^q f_* 𝒢`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 2.2.2 | `forall_moduleFinite_cohomology_projectiveSpace` | clause (i), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjCoherentCohomologyFinite/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
