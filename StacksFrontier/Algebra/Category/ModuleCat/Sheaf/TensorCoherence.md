# Local surjectivity after restriction to a slice site

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorCoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let J be a topology on C and φ a morphism of presheaves valued in a concrete category. For U in C, `Stacks.TensorCoherence.overWhisker` restricts φ to the slice over U by precomposition with the opposite of the forgetful functor. `Stacks.TensorCoherence.isLocallySurjective_overWhisker'` says that local surjectivity for J implies local surjectivity of the restriction for the slice topology. The image sieve of a section on the slice corresponds to its image sieve on C, and the slice topology makes the latter covering condition sufficient.

The module docstring discusses tensor products and coherence (Tag 01CE); this file establishes only the local-surjectivity step.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorCoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 2 are kept. The 22 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
