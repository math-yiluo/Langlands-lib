# Universal catenarity for schemes

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.UniversallyCatenary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally Noetherian scheme S (a typeclass assumption), `AlgebraicGeometry.Scheme.IsUniversallyCatenary S` requires every scheme X in the same universe with a morphism to S locally of finite type to be a catenary space, `IrreducibleClosedsCodim.IsCatenarySpace X`: for irreducible closed subsets Y ⊆ Y′ the codimension of Y in Y′ is finite and every maximal chain of irreducible closed subsets from Y to Y′ has that length. The file only defines the property; the characterization and inheritance results announced in its module docstring are not in it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02J8](https://stacks.math.columbia.edu/tag/02J8) | `IsUniversallyCatenary` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/UniversallyCatenary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.IsUniversallyCatenary.isCatenarySpace`, `AlgebraicGeometry.Scheme.isUniversallyCatenary_iff`, `AlgebraicGeometry.Scheme.isUniversallyCatenary_of_locallyOfFiniteType`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
