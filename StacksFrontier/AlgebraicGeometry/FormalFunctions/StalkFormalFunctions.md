# The completion comparison at a stalk

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.StalkFormalFunctions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes f : X ⟶ Y and y ∈ Y, let M = (f_*𝒪_X)_y as a module over 𝒪_{Y,y} (`pushforwardStalkModule`) and let X_n be the base change of f to Spec(𝒪_{Y,y}/𝔪_y^n). The file states the degree-zero, structure-sheaf case of the theorem on formal functions at a stalk (Tag 02OD) and reduces Tag 0G7X to it. No hypothesis is put on f.

## Main definitions and results

- `infinitesimalFunctions` is Γ(X_n, 𝒪) as an 𝒪_{Y,y}-module through `infinitesimalBaseRingHom`, which kills 𝔪_y^n; `infinitesimalFunctionsMap` gives the transition maps.
- `infinitesimalStalkRestrict` is the 𝒪_{Y,y}-linear map M ⟶ Γ(X_n, 𝒪) sending the germ at y of a function on f⁻¹U to its restriction to X_n, built for every f because X_n lies over every open neighbourhood of y. It is compatible with the transitions, and `pow_smul_top_le_ker` shows that 𝔪_y^n M lies in the kernel of any linear map M ⟶ Γ(X_n, 𝒪). From these, `stalkCompletionComparison` and `canonicalStalkComparison` build the map from the 𝔪_y-adic completion of M to the inverse limit of the Γ(X_n, 𝒪).
- `IsFormalFunctionsStalk f y` says that there are compatible 𝒪_{Y,y}-linear maps M ⟶ Γ(X_n, 𝒪), agreeing with restriction on germs, whose assembled comparison is bijective; `isFormalFunctionsStalk_of_bijective` gives it from bijectivity of the canonical comparison.
- `isFormalFunctionsStalk_of_uniformBounds` proves `IsFormalFunctionsStalk f y` when, for some c, the kernel of the restriction to X_n lies in 𝔪_y^(n−c) M for n ≥ c and, for k ≥ n + c, the image of Γ(X_k, 𝒪) ⟶ Γ(X_n, 𝒪) equals the image of M. These two bounds (the clauses of Tag 02OB at the stalk) are hypotheses; the proof applies a commutative-algebra comparison of the completion with the inverse limit, with `pow_smul_top_le_ker` as its third input.
- `exists_section_appLE_fiber_eq_of_isFormalFunctionsStalk` and `extendsOverNeighbourhood_of_isFormalFunctionsStalk`: granted `IsFormalFunctionsStalk f y`, every idempotent of Γ(X_y, 𝒪) on the fibre is the restriction of a function on f⁻¹U for some open neighbourhood U of y. The idempotent lifts to a tower on the X_n compatible with the successor transitions, which lies in the inverse limit (`exists_towerLimit_of_succ`), hence comes from the completed stalk; its component at n = 1 already comes from an element of M (`exists_apply_eq_proj`), which is a germ.

## Watch for

The comparison is 𝒪_{Y,y}-linear; linearity over the completion of 𝒪_{Y,y} is not stated. The combination of the last two results into a statement from the two uniform bounds, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/StalkFormalFunctions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 48 declarations of the source file 47 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.FormalFunctions.extendsOverNeighbourhood_of_uniformBounds`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
