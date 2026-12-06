# Evaluation of a biproduct of functors

Module `StacksFrontier.AlgebraicGeometry.MayerVietorisHgroup.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For functors with values in an abelian category, `evalBiprodIso` is the isomorphism saying that evaluating a binary biproduct of functors at an object gives the biproduct of their values, since evaluation preserves biproducts. Under this isomorphism, `evalBiprodIso_hom_lift` shows that evaluating a map into the biproduct gives the lift of the evaluated maps, and `evalBiprodIso_inv_desc` that evaluating a map out gives the descent of the evaluated maps. The Mayer–Vietoris long exact sequence for the right-derived sheaf cohomology over a cover by two opens, with its maps identified as restriction maps, which the module docstring describes, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MayerVietorisHgroup/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 40 declarations of the source file 3 are kept. The 37 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
