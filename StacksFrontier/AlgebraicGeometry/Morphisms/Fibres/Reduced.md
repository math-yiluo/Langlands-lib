# Base change of the geometrically reduced fibre locus

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.Reduced`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any Cartesian square of schemes over a base map g, `geometricallyReduced_fiber_set_eq_preimage_of_isPullback` identifies the locus of geometrically reduced fibres of the new morphism with the inverse image under g of the original locus (Tag 0576). The proof identifies the new fibre with the extension of the old fibre along the residue-field map; geometric reducedness is invariant under this extension.

`isReduced_fiber_of_geometricallyReduced_fiberToSpecResidueField` also gives ordinary reducedness of a geometrically reduced fibre by taking the identity base change. The spreading of (geometric) reducedness from the generic fibre to an open of the target, which the module docstring announces, is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0576](https://stacks.math.columbia.edu/tag/0576) | `geometricallyReduced_fiber_set_eq_preimage_of_isPullback` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/Reduced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 2 are kept. The 28 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
