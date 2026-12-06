# The affine algebra dictionary for a geometric stage

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.AlgebraDictionary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a one-step dévissage `D : OneStepDevissage f F s`, whose four schemes `X`, `Z`, `Y`, `S` are affine, the file packages the rings of functions as one stage of an algebraic complete dévissage (`Module.DevissageStageData`, Stacks 05HX) over a prime `r` of `Γ(S, ⊤)`. Names below are in the namespaces `AlgebraicGeometry.OneStepDevissage` and `AlgebraicGeometry.DevissageStage`, except the one written in full.

## Main definitions and results

- `algebraSmooth`, `algebraSource`, `algebraClosed`: the `Γ(S, ⊤)`-algebra structures on `Γ(Y, ⊤)`, `Γ(X, ⊤)` and `Γ(Z, ⊤)` induced on functions by `g`, `f` and `f ≫ i`. `closedAlgHom` and `finiteAlgHom` are `i` and `π` on functions as algebra maps; `closedAlgHom_toRingHom` and `finiteAlgHom_toRingHom` give their ring maps.
- `toDevissageStage`: given `r`, a rank `n`, a linear map `alpha : (Fin n →₀ Γ(Y, ⊤)) →ₗ[Γ(Y, ⊤)] Γ(G, ⊤)` and the bijectivity of `alpha` after base change to the residue field of the extended prime `rΓ(Y, ⊤)`, the stage with `A = Γ(Z, ⊤)`, `B = Γ(Y, ⊤)`, `M = Γ(G, ⊤)` and left map `finiteAlgHom` (`toDevissageStage_A`, `toDevissageStage_B`, `toDevissageStage_M`, `toDevissageStage_toLeft`). Its other conditions are the comparisons of one-step dévissages with their rings of functions.
- `pushforwardSectionsEquiv`: the identity between the two spellings of the module structure on the global sections of a direct image.
- `sectionsAlpha`: for a stage of a complete dévissage, the map on global sections of its free map, as such a linear map; `freeModule`, `sectionsAlphaSourceEquiv` and `sectionsAlpha_apply` identify its source with the sections of the free sheaf.
- `AlgebraicGeometry.asIdeal_isoSpec_hom_fiberι_eq_map`: for `g : Y ⟶ S` of affine schemes that is smooth with geometrically irreducible fibres on functions, and `r` the prime of `s`, a generic point of the fibre over `s` corresponds to `rΓ(Y, ⊤)`.
- `fiber_bijective_sectionsAlpha`: for `S` affine and `r` the prime of `s`, the generic-fibre isomorphism of a stage makes `sectionsAlpha` bijective after base change to that residue field, the hypothesis `toDevissageStage` asks for. The proof combines the previous result with the criterion that an isomorphism after pullback to the residue field gives bijectivity after base change of global sections.
- `surjective_sectionsAlpha_of_isZero`: a zero sheaf cokernel makes `sectionsAlpha` surjective.
- `cokerSectionsEquiv`: the quotient of `Γ(G, ⊤)` by the range of `sectionsAlpha` is the module of global sections of the sheaf cokernel `coker`; `map_range_sectionsLinearMap` matches the two ranges.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/AlgebraDictionary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
