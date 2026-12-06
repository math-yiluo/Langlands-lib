# Base change of standard projective chart rings

Module `StacksFrontier.AlgebraicGeometry.ProjBaseChange.Chart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The standard affine chart rings of the Proj of a polynomial ring commute with change of coefficients. The file proves this as a pushout in commutative rings.

`isPushout_mvPolynomial_map` takes a homomorphism R₀ → R between commutative rings in the same universe and a variable type Y in `Type`. It shows that R[Y], with its coefficient inclusion and coefficient-change map, is the pushout of R and R₀[Y] over R₀. The proof identifies the tensor product of R and R₀[Y] over R₀ with R[Y].

`isPushout_chartBaseChange` transports this square through `chartEquiv` for the degree-zero localizations at Tᵢ, with i in `Fin (n + 1)`. The chart variables are the ratios Tⱼ/Tᵢ for j ≠ i.

Stacks Project, Tag 01M3 and Tag 01NF.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjBaseChange/Chart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
