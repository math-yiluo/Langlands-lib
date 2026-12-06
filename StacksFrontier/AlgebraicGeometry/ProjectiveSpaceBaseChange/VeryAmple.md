# Base change of projective immersions and very ample sheaves

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.VeryAmple`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A morphism to projective space over S that lies over S pulls back along S′ → S to a morphism to projective space over S′. The theorem `isPullback_liftOver_baseChange` identifies the resulting square of maps into projective space as cartesian. Immersions are stable under base change, so `hasImmersionTwistOver_baseChange` transports an immersion and its identification of a module with the pullback of the hyperplane sheaf. This assertion works over arbitrary bases.

When S and S′ are affine and X → S is locally of finite type and quasi-compact, `isRelativelyVeryAmple_baseChange` shows that the pullback of a relatively very ample invertible sheaf is relatively very ample. It first constructs a projective immersion for the original sheaf, then applies the preceding transport and turns the transported immersion back into relative very ampleness. The module docstring also lists the same statement at the chosen categorical pullback; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.4.10 | `isRelativelyVeryAmple_baseChange` | (iii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceBaseChange/VeryAmple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isRelativelyVeryAmple_baseChange_fst`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
