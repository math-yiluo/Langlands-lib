# Shifting the target of a Hom complex

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomDuality.HomShift.CochainShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For cochain complexes `M`, `K` in an `R`-linear preadditive category, shifting the target of the Hom complex is shifting the Hom complex. In the namespace `StacksDraft.DerivedHom.HomShift`:

- `homComplexTargetShiftIso`: `Hom^•(M, K)[a] ≅ Hom^•(M, K[a])`. In degree `n` it is `Cochain.rightShift`, sending a cochain `M ⟶ K` of degree `n + a` to one `M ⟶ K[a]` of degree `n`; the differentials agree because the differential of `K[a]` carries the sign `(-1)^a`, which `Cochain.δ_rightShift` produces. The source is not shifted, so no Koszul sign depending on `n` appears.
- `homComplexInto`: over a commutative ring `R`, the Hom complex into a fixed complex `K` of `R`-modules as a contravariant functor of the source.
- `homComplexTargetShiftIso_naturality`: the identification commutes with precomposition by a chain map `M' ⟶ M`, which acts only on the source.
- `homComplexIntoShiftIso`: the identification as an isomorphism of functors `homComplexInto R K ⋙ shift a ≅ homComplexInto R (K[a])`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomDuality/HomShift/CochainShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.DerivedHom.HomShift.homComplexTargetShiftIso_hom_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
