# A closed immersion is determined by its ideal sheaf

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafUniqueness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion g : B ⟶ X of locally ringed spaces and a morphism f : A ⟶ X, `existsUnique_factorization` gives a unique factorization of f through g if the composite of the ideal sheaf of g (the kernel of 𝒪_X ⟶ g_*𝒪_B) with 𝒪_X ⟶ f_*𝒪_A vanishes. The proof identifies B with the closed subspace of its ideal sheaf, applies the factorization criterion there, and uses monicity for uniqueness. Only this sufficient direction is stated, although the module docstring says "exactly when".

`existsUnique_iso_of_idealSheaf_iso` applies this in both directions to closed immersions with isomorphic ideal sheaves compatibly embedded in 𝒪_X. The two lifts are inverse by monicity. The compatibility is with the inclusions, not just an abstract isomorphism of the ideals as modules.

## References

Tag 01HO and Tag 01HP, in the form for an arbitrary closed immersion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersion/IdealSheafUniqueness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.ClosedImmersion.idealSheafCompIso`, `Stacks.ClosedImmersion.idealSheafCompIso_hom_kernel_ι`, `Stacks.ClosedImmersion.idealSheafCongr`, `Stacks.ClosedImmersion.idealSheafCongr_hom_kernel_ι`, `Stacks.ClosedImmersion.idealSheafShHomCompIso`, `Stacks.ClosedImmersion.idealSheafShHomCompIso_hom_kernel_ι`, `Stacks.ClosedImmersion.isIso_toShHom_of_isIso`, `Stacks.ClosedImmersion.structureSheafPushforwardComp`, `Stacks.ClosedImmersion.unitToPushforwardObjUnit_compose`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
