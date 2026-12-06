# Two implications with the regular slice supplied

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.FromRegularSlice`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definition `Statement057K` expresses the finite-over-smooth description with geometrically integral fibres as a proposition. The theorem `statement057K_of_statement055W` deduces it from the connected-open spreading statement. The theorem `statement055W_of_statement057I` proves the latter from the connected-component spread-out input, supplying the regular quasi-finite slice statement 0570 from its separate proof. These implications leave their displayed inputs in place. The module docstring also lists versions conditional on Tags 055P and 055R, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/FromRegularSlice.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_elementaryEtaleNeighborhood_open_geometricallyConnected_of_statement057I`, `AlgebraicGeometry.statement055W_of_statement055P_statement055R`, `AlgebraicGeometry.statement057J_of_statement055P_statement055R`, `AlgebraicGeometry.statement057K_of_statement055P_statement055R`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
