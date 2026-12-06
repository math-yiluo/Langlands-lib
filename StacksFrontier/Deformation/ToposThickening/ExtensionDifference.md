# Descending a module through a locally surjective ring map

Module `StacksFrontier.Deformation.ToposThickening.ExtensionDifference`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally surjective map α : R → S of sheaves of rings on a site, suppose the sectionwise kernel of α acts trivially on a sheaf of R-modules M. Then `descendModule` constructs a sheaf of S-modules N together with an isomorphism from its restriction of scalars along α to M, whose underlying map is the identity. The presheaf of rings `quotientKerPresheaf α`, sectionwise R/ker α, maps to S by `quotientKerInclusion α`, which is sectionwise injective (`quotientKerInclusion_injective`) and locally surjective (`quotientKerInclusion_locallySurjective`). The action of R on M factors through this quotient sectionwise, and N is the sheafification along that inclusion.

The module docstring also announces the difference extension of two extensions over a first order thickening, its splitting criterion and further descent results; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Deformation/ToposThickening/ExtensionDifference.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 5 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
