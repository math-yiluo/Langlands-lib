# Filtrations with integral ideal-pushforward factors

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.IdealFiltration.FiltrationData`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme; the support of a module is the set of points with nonzero stalk.

Supports:

- `supp_ssubset_of_genericPoint_notMem`: a coherent module supported in a set T with generic point ξ, but not at ξ, is supported in a proper subset of T.
- `notMem_supp_cokernel_of_stalk_surjective`: if f is surjective on the stalk at x, then x is not in the support of `cokernel f`. `notMem_supp_cokernel_of_isIso_restrict`: the same at every point of an open over which f restricts to an isomorphism.
- `isGenericPoint_range_of_isClosedImmersion`: a closed immersion sends the generic point of its source to a generic point of its range.

`IntegralFiltrationData F` (the filtration of Tag 01YF, as data) consists of a `length` n, a monotone chain `step : Fin (n + 1) → Subobject F` from ⊥ (`start`) to ⊤ (`finish`) with coherent terms (`coherent`), such that each successive quotient is isomorphic to `i_* I` for a closed immersion `i : Z ⟶ X` with Z integral and a nonzero coherent ideal I of `𝒪_Z` (`factor`). `IntegralFiltrationData.isCoherent`: a module carrying such data is coherent.

Constructions:

- `integralFiltrationData_of_single_factor`: length one, for a coherent module isomorphic to such an `i_* I`; `integralFiltrationData_of_isZero`: length zero, for a zero module.
- On a Noetherian scheme: `integralFiltrationData_of_iso` transports along an isomorphism. `integralFiltrationData_of_shortExact` concatenates filtrations of `X₁` and `X₃` of a short exact sequence with coherent `X₂` and `X₃` when the second has positive length: the image of the first chain, then the preimage of the second. `integralFiltrationData_of_shortExact_any` drops the length condition (if it is zero, `X₃ = 0` and `X₁ ≅ X₂`). Special cases: `integralFiltrationData_of_mono_cokernel` for a monomorphism and its cokernel, and `integralFiltrationData_of_biprod` for a biproduct.
- `integralFiltrationData_of_repeated_factor`: on a Noetherian scheme, `i_*` of a coproduct of n copies of a nonzero coherent ideal I is filtered with every quotient `i_* I`.

`integralFiltrationData_of_generic_annihilation` (inductive step of Tag 01YF): let X be Noetherian, `i : Z ⟶ X` a closed immersion with Z integral and generic point ξ, and T the range of i. Suppose every coherent module supported in a proper subset of T has a filtration. Then so does every coherent F supported in T whose stalk at `i ξ` is killed by the maximal ideal. Proof: Tag 01YE gives a monomorphism φ from `i_*` of a finite coproduct of copies of one coherent ideal that is an isomorphism near `i ξ`; `cokernel φ` is supported in a proper subset of T, and the filtrations of the source and the cokernel are concatenated.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/IdealFiltration/FiltrationData.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
