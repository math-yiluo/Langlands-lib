# Derived Hom from right-orthogonal resolutions

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG algebras A and B over a commutative ring, all in one universe, and a DG (A,B)-bimodule N with left action L, `DifferentialGradedModule.homToDerivedCategory` composes internal Hom out of N on K(B) with localization to D(A). `DerivedHomData` records a functor D(B) → D(A), its comparison from this composite, everywhere right derivability, and the left Kan extension property of the comparison.

`DerivedHomData.ofResolutions` constructs these data from the hypothesis that every DG B-module M admits a quasi-isomorphism M → I with [I] right orthogonal to acyclics in K(B). It uses the orthogonal-resolution criterion, then takes the total right derived functor with its unit. The resolutions are a hypothesis (Tags 09KU and 09KS provide them); they are not constructed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
