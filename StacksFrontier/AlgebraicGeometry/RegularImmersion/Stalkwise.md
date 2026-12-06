# Regularity of sections tested on stalks

Module `StacksFrontier.AlgebraicGeometry.RegularImmersion.Stalkwise`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A finite sequence of sections on an open of a ringed space is regular in the sheaf sense exactly when its germs satisfy successive non-zero-divisor tests throughout that open.

`precedingFamily` takes the terms strictly before the selected index. For global sections, `mono_regularSequenceMultiplication_iff_germ` says that multiplication by one term on the quotient sheaf by its predecessors is monic exactly when its germ acts injectively modulo their germs at every point. The equivalence `isRegularSequenceOn_iff_germ` applies this to an arbitrary open U and expresses the test in the ambient stalks. The proof represents finite expressions in the germs on smaller neighbourhoods and uses local surjectivity of the quotient projection.

The theorem `isRegularSequenceOn_of_isWeaklyRegular` gives the sufficient direction on affine opens of schemes by localizing a weakly regular sequence from the section ring.

The sheaf sequence test is the weak condition of successive injectivity and adds no properness condition on the full generated ideal. The module docstring also announces that an ideal sheaf generated near each point of its support by a family with regular germs is regular; that result is not in the file. References include part (1) of Tag 063D, Tag 063C and Tag 0639.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RegularImmersion/Stalkwise.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularIdealSheaf_of_forall_germ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
