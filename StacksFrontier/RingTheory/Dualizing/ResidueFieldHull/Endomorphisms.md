# Endomorphisms of the residue-field injective hull

Module `StacksFrontier.RingTheory.Dualizing.ResidueFieldHull.Endomorphisms`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a Noetherian local ring with maximal ideal `𝔪`, and `i : R/𝔪 → E` an injective hull of the residue field (`Module.IsInjectiveHull i`). Write `E[𝔪^(n+1)]` for `maximalIdealPowTorsion R E n`.

The main result is `Dualizing.endAlgEquivAdicCompletion` (Tag 08Z6), an `R`-algebra isomorphism `End_R(E) ≃ₐ[R] R^∧` with the `𝔪`-adic completion.

## Construction

- Every `R`-endomorphism `f` preserves each `E[𝔪^(n+1)]` (`Dualizing.endomorphism_preserves_maximalIdealPowTorsion`), and these layers exhaust `E` (`Dualizing.exists_maximalIdealPowTorsion_mem`).
- `E[𝔪^(n+1)]` is an injective hull of the residue field over the Artinian local ring `Q = R/𝔪^(n+1)`, so `Q → End_Q(E[𝔪^(n+1)])` is bijective (`Dualizing.scalarAction_maximalIdealPowTorsion_bijective`). Hence `f` acts on that layer as multiplication by a unique scalar `Dualizing.endomorphismCoefficient R E i hi n f` (`Dualizing.endomorphismCoefficient_spec`, `Dualizing.endomorphismCoefficient_unique`).
- The coefficients are compatible under reduction (`Dualizing.endomorphismCoefficient_compatible`) and give `Dualizing.endomorphismToCompletion f ∈ R^∧`; they respect `1`, `0`, sums, products and scalars of `R`, giving the algebra map `Dualizing.endomorphismToCompletionAlgHom`.
- Conversely `Dualizing.completionToEnd y` lets `y ∈ R^∧` act on an element of `E[𝔪^(n+1)]` through its component in `R/𝔪^(n+1)`; the result does not depend on `n` (`Dualizing.completionScalarAction_eq`).
- The two maps are mutually inverse (`Dualizing.completionToEnd_endomorphismToCompletion`, `Dualizing.endomorphismToCompletion_completionToEnd`), so the algebra map is bijective.

The file also has the auxiliary identifications of the residue field of `R/𝔪^(n+1)` with that of `R` used above.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08Z6](https://stacks.math.columbia.edu/tag/08Z6) | `endAlgEquivAdicCompletion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/ResidueFieldHull/Endomorphisms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
