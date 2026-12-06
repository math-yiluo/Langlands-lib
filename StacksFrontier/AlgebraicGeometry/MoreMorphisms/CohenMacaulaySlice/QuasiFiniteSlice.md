# Cutting a Cohen–Macaulay fibre to a single point given a regular-slice theorem

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.QuasiFiniteSlice`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism locally of finite presentation which is Cohen–Macaulay at x, with the given locally Noetherian fibre hypothesis, assume x is closed in its fibre. `Stacks.AlgebraicGeometry.exists_regularImmersion_flat_locallyQuasiFinite_singleton_fiber`: given the relative regular-slice statement `RelativeRegularSliceStatement` (a proposition, the statement of Tag 06LI, taken as a hypothesis), there is a regular immersion through x whose composite to the base is flat, locally of finite presentation and locally quasi-finite, and whose fibre over the image of x has exactly one point as a set. This is Stacks Tag 0570, conditional on Tag 06LI.

The proof lifts a regular sequence of maximal length from the fibre local ring and uses the given statement to realize it by a regular slice near x. Its fibre local ring has dimension zero and, x being closed in its fibre, the residue field extension is finite, so the fibre dimension is zero, giving quasi-finiteness at the chosen point. Shrinking to the quasi-finite locus and isolating the point in the fibre gives the stated singleton, not necessarily a reduced fibre.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/QuasiFiniteSlice.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
