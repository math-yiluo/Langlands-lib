# An admissible blowup dominating a local surface modification

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Vanishing.DominatingBlowup`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a birational locally finite-type morphism of integral schemes with locally Noetherian target, `preimage_genericPoint` identifies the inverse image of the target generic point with the source generic point, using the dimension formula. `subsingleton_fiber_genericPoint` and `topologicalKrullDimAt_fiber_genericPoint_eq_zero` give the resulting singleton and dimension conclusions for the generic fiber; `fiberHomeomorphOfEq` transports fibers along equality of base points.

For `VanishingSituation`, `isIso_morphismRestrict_puncturedSpectrumOpen` proves the modification is an isomorphism over the punctured spectrum. There the base stalks have dimension at most one; the generic fiber calculation and the fiber dimension estimate (Tag 0B2I) make every fiber over that open zero-dimensional. Properness makes the restriction finite, and the normal target makes a finite birational map invertible. `exists_isAdmissibleBlowup_dominating` then gives a blowup admissible for the punctured spectrum with a map to `X` over the base, assuming the Cartier-boundary reduction and strict-transform open-immersion inputs. Those inputs are not discharged by this theorem itself.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Vanishing/DominatingBlowup.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
