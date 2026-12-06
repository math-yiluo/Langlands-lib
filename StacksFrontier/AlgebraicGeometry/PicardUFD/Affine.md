# Local generators give scheme-local freeness of fixed rank

Module `StacksFrontier.AlgebraicGeometry.PicardUFD.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isFiniteLocallyFreeOfRank_of_sheafOfModules` takes a module sheaf F on a scheme X and finite local freeness of rank r in the sheaf-of-modules sense. It proves finite local freeness of the same rank in the scheme-module sense, namely that around each point F restricts to a free module sheaf of rank r.

The proof chooses a local generator chart covering the point. Its generator map is an isomorphism in the corresponding slice site. The equivalence with module sheaves on the open subscheme transports that free presentation, and the indexing set is identified with Fin r. The module docstring announces that every invertible sheaf on `Spec R` is trivial when `CommRing.Pic R` is trivial, for instance for `R` a unique factorization domain; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PicardUFD/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.PicardUFD.invertible_of_isFiniteLocallyFreeOfRank_one`, `Stacks.PicardUFD.isTrivial_of_isInvertible_spec`, `Stacks.PicardUFD.isTrivial_of_isInvertible_spec_of_ufd`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
