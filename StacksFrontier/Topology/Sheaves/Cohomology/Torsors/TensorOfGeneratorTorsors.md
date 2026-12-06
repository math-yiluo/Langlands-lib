# Linearity of the comparison map into the tensor product sheaf

Module `StacksFrontier.Topology.Sheaves.Cohomology.Torsors.TensorOfGeneratorTorsors`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space (one universe), L and N sheaves of 𝒪_X-modules and U ⊆ X open. The map `toTensorSheafSection X L N (op U)` of `Stacks.SheafOfModules.TensorStalkRingedSpace` sends an element of L(U) ⊗_{𝒪_X(U)} N(U) to its image in the sections over U of the tensor product sheaf L ⊗ N, through the unit of sheafification of the presheaf tensor product.

For r ∈ 𝒪_X(U), s ∈ L(U) and t ∈ N(U), `toTensorSheafSection_smul_left` says that (r s) ⊗ t is sent to r times the image of s ⊗ t, and `toTensorSheafSection_smul_right` says the same for s ⊗ (r t). Both follow from the 𝒪_X(U)-linearity of the sheafification unit at U.

The module docstring announces the trivializing section s ⊗ t of L ⊗ N for trivializing sections s of L and t of N, and the resulting pairing of generator torsors; the file holds none of this.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Torsors/TensorOfGeneratorTorsors.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 2 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
