# Changing presentations of a sheaf of graded algebras

Module `StacksFrontier.AlgebraicGeometry.RelativeVeryAmpleTwist.CanonicalSymHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For sheaf-level graded algebra data A on a scheme S, `Stacks.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.asGradedAlgebra` uses the same pieces, multiplication and unit as a `SheafOfModules.GradedAlgebra`. The construction reads each sectionwise law on the opposite category of opens and does not include quasi-coherence, commutativity or vanishing in negative degrees as fields.

`Stacks.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.ofUnitalHom` similarly reads a unital homomorphism between the underlying algebras as a morphism of the original sheaf-level data, with exactly the same homogeneous components (`ofUnitalHom_app`).

The module docstring also announces the canonical map Sym(𝒜_1) ⟶ 𝒜, its identity on the degree-one piece and its uniqueness; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeVeryAmpleTwist/CanonicalSymHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 3 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
