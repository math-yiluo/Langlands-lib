# Étaleness away from a derivative and near a fibre

Module `StacksFrontier.AlgebraicGeometry.Morphisms.GeometricComponents`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a monic polynomial f over R, `etale_localizationAway_mk_derivative` shows that the localization of R[x]/(f) away from the image of f′ is étale over R; it is the standard étale algebra of the pair (f, f′). Hence `isEtaleAt_of_derivative_notMem`: R[x]/(f) is étale over R at every prime not containing the image of f′.

`exists_notMem_etale_localizationAway`: for a module-finite, finitely presented algebra étale at all primes over a fixed base prime p, one can invert a single base element outside that prime so the localized algebra is étale over the base. The non-étale locus is closed, and its image is closed since the algebra is integral over the base. A basic open avoiding that image gives the element. These are supporting étale assertions, not a geometric-component theorem.

The finite free refinement of Tag 00UD and the étaleness over a whole fibre that the module docstring announces are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 18.4.2 | `etale_localizationAway_mk_derivative` | (i), special case, (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/GeometricComponents.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.GeometricComponents.exists_finite_free_isEtaleAt_liesOver_residueFieldRingEquiv`, `Stacks.GeometricComponents.exists_notMem_etale_localizationAway_adjoinRoot`, `Stacks.GeometricComponents.isEtaleAt_of_liesOver`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
