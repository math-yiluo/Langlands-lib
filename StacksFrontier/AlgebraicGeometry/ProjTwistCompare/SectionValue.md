# Values of pulled-back structure-sheaf sections on Proj

Module `StacksFrontier.AlgebraicGeometry.ProjTwistCompare.SectionValue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded map ψ between ℕ-graded commutative rings A and B in the same universe, this file computes the map on structure-sheaf sections of the induced morphism from U(ψ) in Proj(B) to Proj(A).

The definitions `basePoint` and `ambientPoint` give the image and ambient projective-spectrum points associated to y in U(ψ). The map `fibreHom` is the comparison between their homogeneous prime localizations, using the contraction equality. The lemma `localRingHom_mapId` shows that comparison commutes with the maps from localization away from g into localization at the primes, given that the source prime is the contraction of the target prime and the respective powers of g and ψ(g) avoid those primes.

The theorem `val_app_basicOpen` gives the pointwise formula for sections coming from the degree-zero localization on D₊(g), for g homogeneous of positive degree. For any open U, section r on U and point y mapping into U, `val_app` says the value of the pulled-back r at y is `fibreHom` of the value of r at the image of y.

On a standard open the proof evaluates the comparison square of degree-zero localizations on representative fractions. The basis of positive-degree standard opens and compatibility with restriction give the formula on arbitrary opens.

The statements of Tag 01MY part (2) treated here concern pointwise values of structure-sheaf sections.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistCompare/SectionValue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTwistCompare.awayToSection_val_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
