# Degree zero of the sheaf symmetric algebra

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.PieceZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The degree-zero symmetric power of a module is free of rank one on the unit. On sections, the identification of the zeroth sectionwise symmetric power with the free presheaf of rank one carries the generator `1` to the unit of the symmetric algebra, and its inverse carries the unit back to `1` (`symPowZeroIso_hom_one`, `symPowZeroIso_inv_one`, for presheaves of modules over any category). Sheafification carries the free presheaf on one generator to the corresponding free sheaf. This gives `pieceZeroIso`, the isomorphism between the degree-zero piece of the sheaf symmetric algebra and the structure sheaf, and `pieceZeroIso_hom_one` states that it carries the unit of the symmetric algebra to `1` on each open. The module docstring also lists a lemma on the unit of the sectionwise symmetric algebra that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/PieceZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SymGraded.siteOne_eval_eq_symPowOneSection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
