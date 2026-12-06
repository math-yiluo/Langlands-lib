# Stalks of an algebra sheaf and its underlying module

Module `StacksFrontier.AlgebraicGeometry.AlgebraPullbackQcoh.UnitStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of commutative `𝒪_X`-algebras `A` on a scheme `X` and `t ∈ X`, `algebraStalkLinearEquiv` identifies the commutative-ring stalk `A_t`, viewed as an `𝒪_{X,t}`-module via the stalk of the structure morphism, with the stalk of the underlying module sheaf. It sends the germ of a section to the germ of the same section, as does the inverse in the opposite direction.

View `A` as the structure sheaf of a ringed space (`algebraRingedSpace`) to compare its commutative-ring and ring stalks. The forgetful functor from rings to abelian groups preserves the filtered colimit defining a stalk, giving `unitAbStalkIso` for the unit module of a presheaf of rings. Composing these comparisons gives `algebraStalkAddEquiv`; checking on common-neighborhood representatives shows that it carries multiplication by the image of a structure-sheaf germ to scalar action on the module germ (`algebraStalkAddEquiv_smul`). The linear equivalence therefore uses the scalar action of the structure-sheaf stalk, not just an additive identification.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AlgebraPullbackQcoh/UnitStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
