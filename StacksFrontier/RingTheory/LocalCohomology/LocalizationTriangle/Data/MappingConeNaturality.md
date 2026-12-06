# Naturality of the cycles calculation for a mapping cone

Module `StacksFrontier.RingTheory.LocalCohomology.LocalizationTriangle.Data.MappingConeNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ₁ : K₁ ⟶ L₁` and `φ₂ : K₂ ⟶ L₂` be maps of `ℤ`-indexed cochain complexes in an abelian category, both invertible in degree `n`, and `φ₁ ≫ b = a ≫ φ₂` a commutative square. `coneCyclesProj_naturality`: the induced map of mapping cones is compatible with the corrected projections `coneCyclesProj` of cone cycles onto degree-`n+1` cycles of the sources, the right-hand map being induced by `a`. The proof uses that the cone map covers `a` on the first projection and `b` on the second (`map_comp_fst_v`, `map_comp_snd_v`) and the square read as `b ≫ (φ₂.f n)⁻¹ = (φ₁.f n)⁻¹ ≫ a`.

When `L₁` and `L₂` vanish in degree `n-1`, `homologyCyclesProj_naturality` gives the same on degree-`n` cohomology; if they also vanish in degree `n+1`, `homologyIsoCycles_hom_naturality` says that the isomorphism `H^n(mappingCone φ) ≅ Z^{n+1}(K)` is natural in the square. `coneCyclesProj_comp_cyclesMap_inr_comp_iCycles` computes the projection on a cycle of `L` placed in the cone by the canonical inclusion: it is `d ((φ.f n)⁻¹ l)`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/LocalizationTriangle/Data/MappingConeNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.MappingCone.homologyπ_homologyMap_inr_comp_homologyCyclesProj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
