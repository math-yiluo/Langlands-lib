# Rational double point data at a singular point of the blowup

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.SingularPointSituation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a rational double point situation, the blowup of the maximal ideal is a modification (`RationalDoublePointSituation.isModification_blowUpToBase`). Its closed points are not generic, since their local rings have dimension two (`ne_genericPoint_of_isClosed`). The local rings at those points define rational singularities by the result for modifications (`definesRationalSingularity_stalk_blowUp`).

If three specified elements generate the initial maximal ideal and q is a singular closed point of the blowup, `singularPointSituation` constructs a new rational double point situation whose ring is, by definition, the stalk at q (`singularPointSituation_A`). It applies the bound of three on the number of generators of the stalk maximal ideal and the existing constructor from that bound and rationality. This does not prove that the initial maximal ideal has the three specified generators.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/SingularPointSituation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
