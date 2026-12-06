# The strict sheaf tensor structure on a ringed space

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackGradedAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `Z : RingedSpace.{u,u}`, `Stacks.PullbackGradedAlgebra.monoidalCategory` gives the monoidal structure on sheaves of `𝒪_Z`-modules with sections in universe `u`. It is the strict sheaf tensor structure of Stacks Tag 01CA, specialized to the site of opens and stated over `Stacks.RingedSpace.structureRingSheaf Z`. The module docstring describes monoidality of pullback and pullback of graded algebras, neither of which is constructed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackGradedAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 1 are kept. The 32 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
