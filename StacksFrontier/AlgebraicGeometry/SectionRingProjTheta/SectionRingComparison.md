# Comparing two tensor-power families in natural degree

Module `StacksFrontier.AlgebraicGeometry.SectionRingProjTheta.SectionRingComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with a terminal object and a sheaf of commutative rings `𝒪`, and the stipulated weak sheafification and local-bijection compatibility for abelian groups, let L be invertible. For `n ∈ ℕ`, `Stacks.SectionRingProjTheta.powIso` identifies the iterated power `Stacks.TensorPowers.natTensorPow` of L with `Stacks.SheafOfModules.TensorPower.tensorPower` at the integer n. It composes the identification at a natural exponent with the comparison between the two iteration families. This is a degreewise isomorphism of modules, not a graded ring isomorphism. The module docstring also announces the comparison of the two section rings built from it; that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingProjTheta/SectionRingComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 1 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
