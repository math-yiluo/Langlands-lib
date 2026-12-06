# Computing cohomology of a cone as cycles

Module `StacksFrontier.RingTheory.LocalCohomology.MappingConeH0.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : K ⟶ L` be a map of `ℤ`-indexed cochain complexes in an abelian category that is invertible in degree `n`. `coneCyclesProj` maps degree-`n` cycles of the mapping cone to degree-`n+1` cycles of `K`: the first projection, corrected by `d ∘ (φ.f n)⁻¹ ∘ snd`. If `L` vanishes in degree `n+1`, `coneCyclesLift` includes the cycles of `K` into the cone cycles; `coneCyclesProj` is a retraction of it (`coneCyclesLift_comp_coneCyclesProj`), and the other composite is the identity up to a boundary given by `coneCyclesCorrection` (`coneCyclesProj_comp_coneCyclesLift`). If `L` vanishes in degree `n-1`, the retraction kills boundaries (`toCycles_comp_coneCyclesProj`) and descends to `homologyCyclesProj` on cohomology. If `L` vanishes in degrees `n-1` and `n+1`, `homologyIsoCycles` identifies the cone's degree-`n` cohomology with the degree-`n+1` cycles of `K`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/MappingConeH0/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
