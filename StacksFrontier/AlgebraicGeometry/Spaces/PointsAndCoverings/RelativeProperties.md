# The underlying-scheme functor on the big fppf site preserves pullbacks

Module `StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.RelativeProperties`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the big fppf site over a scheme S, `AlgebraicGeometry.Space.preservesLimitsOfShape_walkingCospan_toScheme` states that the functor `BigFppfOver.toScheme` sending an object to its underlying scheme preserves limits of cospans, hence fibre products. The result follows by composing the pullback-preserving functors in its definition.

The module docstring also announces stability under base change of inverse images of morphism properties and stability of surjectivity under composition, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/RelativeProperties.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.surjective_isStableUnderComposition`, `CategoryTheory.MorphismProperty.inverseImage_isStableUnderBaseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
