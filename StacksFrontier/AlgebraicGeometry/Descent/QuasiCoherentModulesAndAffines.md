# Cartesian sheaves of modules on ringed sites

Module `StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherentModulesAndAffines`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`RingedSite.chaotic` retains the underlying category and structure-ring presheaf of a ringed site but replaces its topology by the bottom Grothendieck topology, in which only the maximal sieves cover. For a continuous functor between sites, `affineRingedSite` equips the source with the structure-ring sheaf obtained by precomposition from the target.

For a sheaf of modules F on a ringed site X, `isQuasicoherentOnSite_of_canonicalMap_isIso` assumes that for every arrow U → V the base-change map `F(V) ⊗_{𝒪_X(V)} 𝒪_X(U) → F(U)` is an isomorphism. It applies the cartesian characterization for the bottom topology, then transfers quasi-coherence to the original topology. The sheaf condition for that original topology is an input; no converse is asserted.

The module docstring announces the small and big affine sites of a scheme, their instances of this result and a restriction result along dense subsites; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherentModulesAndAffines.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 3 are kept. The 30 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
