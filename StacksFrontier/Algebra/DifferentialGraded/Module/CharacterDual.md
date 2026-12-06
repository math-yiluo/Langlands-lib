# The graded character dual of a left DG module

Module `StacksFrontier.Algebra.DifferentialGraded.Module.CharacterDual`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a left DG module M over a DG algebra A over a commutative ring R, `DifferentialGraded.LeftModule.dual` constructs a right DG A-module using additive characters M → ℚ/ℤ. Its piece of degree n consists of characters supported on M⁻ⁿ (`dualPiece`). The carrier `dualSub` consists of sums of homogeneous characters, not the whole character module; the pieces `dualPiece M n` are independent by `dualPiece_iSupIndep`, which gives the grading.

The right action is given by (λ·a)(x)=λ(a·x). The differential precomposes with the differential of M after applying the parity sign of the input degree. On a homogeneous character of degree n this contributes −(−1)ⁿ, because the relevant inputs have degree −n−1. The construction verifies preservation of the graded carrier, the square-zero identity and the signed Leibniz rule (`dualD0_charSMul`).

## Maps and degree pieces

- `dualPieceRestrict` restricts a character to M⁻ⁿ and `extendChar` extends a character of M⁻ⁿ by zero in the other degrees. The latter produces a homogeneous character.
- `dualMap` sends a homomorphism of left DG modules to the contravariant homomorphism on their right duals by precomposition. The dual of a surjective map is injective (`dualMap_injective`); the dual of an injective map is surjective (`dualMap_surjective`). For the latter, a homogeneous character extends along the injection by extension of characters into ℚ/ℤ on its supporting degree, then extension by zero. Finite sums of homogeneous characters give the general case.
- `DifferentialGradedModule.dualRegularModule` applies the construction to the regular left module `DifferentialGraded.LeftModule.regular A`.

The module docstring also announces the identification of the degree-n piece with the character module of M⁻ⁿ and the identity and composition laws for `dualMap`; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/CharacterDual.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 72 declarations of the source file 66 are kept. The 6 left out are not needed by the results for which the extract is made: `DifferentialGraded.LeftModule.dualChar_surjective`, `DifferentialGraded.LeftModule.dualMap_comp`, `DifferentialGraded.LeftModule.dualMap_id`, `DifferentialGraded.LeftModule.dualPieceEquiv`, `DifferentialGraded.LeftModule.dualPieceRestrict_injective`, `DifferentialGraded.LeftModule.dualPieceRestrict_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
