# Underlying homeomorphisms of schemes

Module `StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Affine.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The instance `topologically_isHomeomorph_respectsIso` records that being a homeomorphism on underlying spaces is invariant under scheme isomorphisms. `universalHomeomorphism_of_isIso` proves that every scheme isomorphism is a universal homeomorphism, since its pullbacks are isomorphisms. `universalHomeomorphism_isHomeomorph` shows that a universal homeomorphism is a homeomorphism on the underlying spaces by taking base change along the identity. This conclusion is topological, not a claim that the morphism is an isomorphism. The module docstring also announces universal closedness, universal injectivity, purely inseparable residue field extensions and integrality; the file does not hold these results.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/UniversalHomeomorphism/Affine/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.topologicallyIsHomeomorph_isZariskiLocalAtTarget`, `AlgebraicGeometry.universalHomeomorphism_algebra_isIntegral`, `AlgebraicGeometry.universalHomeomorphism_residueFieldMap_isPurelyInseparable`, `AlgebraicGeometry.universalHomeomorphism_universallyClosed`, `AlgebraicGeometry.universalHomeomorphism_universallyInjective`, `AlgebraicGeometry.universalHomeomorphism_universally_topologically`, `AlgebraicGeometry.universallyTopologicallyIsHomeomorph_isZariskiLocalAtTarget`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
