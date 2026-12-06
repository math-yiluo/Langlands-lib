# Nonvanishing opens of invertible sheaves

Module `StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A global section of an invertible module on a scheme is nonvanishing at a point when its germ survives in the fibre over the residue field. The file proves that this condition cuts out an open and uses it to express ampleness.

In `Stacks.NonvanishingOpen`, a sectionwise trivialization over `V` gives `triv`, the map from sections of the module to functions on each subopen of `V`. The definition `basis` is the section corresponding to 1 on `V`, and `trivTop` is the function corresponding to the restriction of a global section. The lemma `notMem_maximalSmul_germ_basis` shows that at every point of `V` the basis germ lies outside the maximal ideal times the stalk. The lemma `nonvanishingLocus_inter` identifies the locus on `V` with the basic open of the trivializing function.

For a module satisfying the library’s `Stacks.Ample.IsInvertibleModule`, `isOpen_nonvanishingLocus` proves openness and `nonvanishingOpen` bundles the locus as an open subset. For an invertible `L`, `isAmple_iff_nonvanishingOpen` expresses the library’s ampleness condition as quasi-compactness together with an affine nonvanishing open about every point, coming from a global section of a positive tensor power of `L`.

The basis lemma uses induction on sums of maximal-ideal multiples. The auxiliary predicate `TrivGermMem` records representatives whose functions have germ in the maximal ideal. A representative with the same germ as the basis section would agree with it on a smaller neighbourhood, forcing the germ of 1 into the maximal ideal. Thus a section is nonvanishing precisely where its trivializing function is a unit. Applying this on a cover of sectionwise trivializations proves openness.

The cover uses clause 2 of Tag 0B8M. The openness result is the scheme case of the openness clause of Tag 01CY, which also concerns trivialization over the full nonvanishing locus and an inverse section there. The ampleness equivalence is the bundled-open form of Tag 01PS.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NonvanishingOpen/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
