# Terminality from existence of Cartier factorizations

Module `StacksFrontier.AlgebraicGeometry.Blowup.TerminalRelativeProj`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal sheaf data I on a scheme S, consider the schemes over S on which the inverse image of I is an effective Cartier divisor (`CartierOver I`), with morphisms over S. `Stacks.Blowup.exists_nonempty_isTerminal_relativeProj` takes the relative Proj B ⟶ S of a situation s and assumes three things: that B is an object of that category, that B ⟶ S is an isomorphism over the complement of the support of I, and that every object of the category admits a morphism to B over S. It concludes that B is a terminal object. The proof applies `Stacks.Blowup.exists_nonempty_isTerminal`, supplying separatedness of B ⟶ S (`Stacks.RelativeProj.Situation.isSeparated_relativeProjToBase`, from an imported file) and the scheme-theoretic density of the complement of an effective Cartier divisor (Tag 07ZU).

`exists_nonempty_isTerminal_blowUp` specializes to the blowup `AlgebraicGeometry.blowUp I`, the relative Proj of the Rees algebra, where the first assumption holds because the exceptional ideal is an effective Cartier divisor. It still takes as hypotheses that the blowup is an isomorphism off the centre (Tag 02OS part (1)) and the existence of the morphisms to the blowup, so it is not tagged 0806.

The module docstring also announces the separatedness of the structure morphism of a relative Proj gluing datum (Tag 01O2); that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/TerminalRelativeProj.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.RelativeProj.Data.isSeparated_preimage`, `Stacks.RelativeProj.Data.isSeparated_toBase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
