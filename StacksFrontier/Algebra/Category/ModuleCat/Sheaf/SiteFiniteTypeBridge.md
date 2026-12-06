# Categorical finite type implies sectionwise finite type for sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SiteFiniteTypeBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `R` on a site `(C, J)`, Mathlib's `SheafOfModules.IsFiniteType` is categorical: on the members of a covering family, finitely many global sections give an epimorphism from a free sheaf of modules. The library's `PresheafOfModules.IsFiniteType` asks instead that every section be locally a linear combination of finitely many fixed sections. The file proves that the first condition implies the second.

## Main results

- `Stacks.SheafOfModules.exists_eval_comb`: for `π` out of the free sheaf of modules on a finite type `I`, the image under `π` of any section over `X` is an `R(X)`-linear combination of the values over `X` of the global sections that `π` corresponds to.
- `exists_generators_of_generatingSections`: if `N` has a finite family of generating global sections, then over any object `U` there is a finite family of sections generating `N` in the sense of `PresheafOfModules.Generates`; the proof takes the values over `U` of the given sections.
- `isFiniteType_presheaf_of_generatingSections`: such an `N` has an underlying presheaf of modules of finite type.
- `presheaf_isFiniteType_of_isFiniteType`: `SheafOfModules.IsFiniteType M` implies `PresheafOfModules.IsFiniteType J M.val`.

## Proofs

A section of a finite free sheaf is the sum of its components along the summand projections, which gives `exists_eval_comb`. An epimorphism of sheaves of modules is locally surjective on sections, so every section is locally in the image of the free sheaf, hence locally a combination of the generators. The last result applies this on the members of the covering family and uses the library's statement that sectionwise finite type can be checked on slice sites.

## Watch for

- Only one direction is proved: sectionwise finite type is not shown to imply the categorical one.
- Sheaves of modules are taken in the ring universe `w`. `exists_eval_comb` assumes `HasWeakSheafify` and `WEqualsLocallyBijective` for abelian groups; the two results on generating sections also assume `HasSheafify`; the last result assumes all three on every slice site `J.over X` instead.

## References

Tags 03DL and 01BY. Places in EGA and SGA 6, marked as partial, are given in the table of references below.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.1.1 | `exists_generators_of_generatingSections` | partial |
| EGA | 0 5.2.1 | `presheaf_isFiniteType_of_isFiniteType` | partial |
| SGA | 6 I 1.3 | `presheaf_isFiniteType_of_isFiniteType` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteFiniteTypeBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.unitElt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
