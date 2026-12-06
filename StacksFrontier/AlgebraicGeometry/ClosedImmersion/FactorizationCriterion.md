# Factoring through a closed subspace: the vanishing criterion, in part

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersion.FactorizationCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a locally ringed space, `j : J ⟶ 𝒪_X` a monomorphism of sheaves of modules and `D : ClosedSubspaceData X J j` a realization of the closed subspace it cuts out, with inclusion `i`. The criterion says that `f : Y ⟶ X` factors through `D` exactly when the canonical map `f^* J ⟶ 𝒪_Y` vanishes. The file proves the "only if" direction and the first pieces of the converse.

## Main definitions and results

- `pullbackIdealMap f J j`: the map `f^* J ⟶ 𝒪_Y`, the pullback of `j` followed by the canonical map `f^* 𝒪_X ⟶ 𝒪_Y`.
- `pullbackIdealMap_eq_zero_iff`: it vanishes exactly when `j` followed by `𝒪_X ⟶ f_* 𝒪_Y` vanishes (transposition across `f^* ⊣ f_*`).
- `pullbackIdealMap_eq_zero_of_factorsThrough`: if `f = g ≫ i`, then `pullbackIdealMap f J j = 0`.
- `range_base_subset_quotientSupport`: if the map vanishes, the image of `f` lies in the support of `𝒪_X / J`; `exists_base_factorization_of_pullbackIdealMap_eq_zero` then factors the underlying continuous map of `f` through `D`.
- `quotientStructureSheafMap`: under the vanishing, the map `i_* 𝒪_D ⟶ f_* 𝒪_Y` of sheaves of `𝒪_X`-modules obtained by descending `𝒪_X ⟶ f_* 𝒪_Y` through the cokernel of `j`; `unitToPushforwardObjUnit_comp_quotientStructureSheafMap` says it is compatible with the two structure-sheaf maps.
- Helpers: a map that dies in `i_* 𝒪_Z` dies in `(g ≫ i)_* 𝒪_Y`, checked section by section; `j` dies in `i_* 𝒪_D`; a continuous map with image inside the image of an embedding factors through it.

## Proof

The transposition uses that `f_*` is additive, which the file establishes inline. The support statement is the only use of locality: a section of `J` goes to `0` in `𝒪_Y`, so its germ maps to `0` under the stalk map, and since `0` is not a unit in a local ring, the germ was not a unit.

## Watch for

- The full criterion is not stated. The "if" direction is missing: `quotientStructureSheafMap` is only a map of sheaves of modules, and turning it into a morphism of sheaves of rings `𝒪_D ⟶ b_* 𝒪_Y`, and then into a morphism of locally ringed spaces (local on stalks), is not done here. The uniqueness of factorizations is proved in another file.
- `ClosedSubspaceData` and `quotientSupport` are the library's own notions, from another file; `j` is assumed mono wherever `D` appears.
- One universe `u` throughout.

## References

Tag 01HP (the "only if" half is proved). The file also names Tag 01HQ: the inverse-image ideal is the image of `pullbackIdealMap`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersion/FactorizationCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
