# A finite dual basis from a retract of a finite free sheaf of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DualBasisRetract`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings on a site `(C,J)` whose underlying ring presheaf is a sheaf, and let `F` be a sheaf of `O`-modules. On the slice at an object `U`, suppose there is a retract `F|_U → free(I) → F|_U` with composite the identity. The sections `Stacks.SheafOfModules.FiniteDualBasis.retractSections` are the images of the free generators under the retraction. The dual coordinates `retractCoords` are obtained by composing the inclusion into the free sheaf with its coordinate projections, then viewing these morphisms on the slice as dual sections over `U`.

If `I` is finite with decidable equality, `span_of_retract` states that on each object `V → U` of the slice a section `x` is `∑ⱼ λⱼ(x) • eⱼ|_V`, with coefficients in `O(V)`. Indeed, `retract_r_eq_freeToOver` identifies the retraction with the map determined by the sections `eⱼ`; evaluating it on the coordinates of the image of `x` under the inclusion gives the sum, and the retract identity identifies it with `x`. `ofRetract` packages the sections, dual coordinates and identity as a finite dual basis.

Only the direction from a retract to a dual basis is proved. The construction uses weak sheafification of abelian groups on the slice and the identification of its weak equivalences with locally bijective morphisms. Ring and module sections and the index type use universe `max u v`, for object and morphism universes `u,v` of `C`.

References: Stacks Project, Tags 0FNV and 03EM.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 11.8 | `retractCoords` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DualBasisRetract.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
