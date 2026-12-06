# From the kernel on global sections to local generators

Module `StacksFrontier.AlgebraicGeometry.Descent.LocalOnTarget.RegularImmersionFpqc`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact morphism to an affine scheme, `ker_le_primeIdealOf_of_mem_closure_range` says that the prime for any point of the closure of its image contains the kernel of the map on global sections. This follows by identifying the support of the kernel ideal sheaf with that closure.

Suppose a condition `Seq` on finite families in rings is preserved by flat maps. If the global section kernel is locally spanned at each prime containing it by a family satisfying `Seq`, `kerGeneratedBy_of_isLocallySpannedBy` gives the corresponding `KerGeneratedBy Seq` condition over affine neighborhoods. For each point of the closure, the ring hypothesis chooses a principal localization at an element outside the corresponding prime. The kernel on the resulting basic open is the extension of the global kernel, and the localization is isomorphic to the affine section ring there. The lemma `seq_of_ringEquiv` transports the predicate through this isomorphism using flatness. This is only the ring-to-geometric direction of the affine criterion. The module docstring announces the converse and the fpqc locality of Tag 0694; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/LocalOnTarget/RegularImmersionFpqc.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 4 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
