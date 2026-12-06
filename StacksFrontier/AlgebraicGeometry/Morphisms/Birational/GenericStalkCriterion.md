# Birationality over a base and isomorphic nonempty opens

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericStalkCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`birationalOver_iff_exists_nonempty_open_iso`: for irreducible schemes X and Y over S, `Scheme.BirationalOver sX sY` holds iff there are nonempty opens U of X and V of Y and an isomorphism U ≅ V over S. A birational equivalence already supplies dense opens, hence nonempty ones; conversely every nonempty open of an irreducible space is dense. No reducedness or finiteness hypothesis is needed.

The file also defines `genericPointContext`, the one-component `GenericPointMapContext` of an irreducible source, and proves lemmas (`transport_comp_inv`, `transport_comp_of_inv`) for transporting stalk maps along an equality of points.

The module docstring also announces a criterion by generic local rings, under finite presentation; the file does not hold it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/GenericStalkCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.birationalOver_iff_generic_stalk_iso`, `AlgebraicGeometry.genericPoint_opens_val`, `AlgebraicGeometry.irreducibleSpace_opens`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
