# Finite type for quotients and extensions of sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

Let R be a sheaf of rings on a site (C,J). With colimit preservation of the restriction functors and with sheafification of abelian presheaves on each slice inverting precisely the locally bijective maps, `Stacks.SheafOfModules.isFiniteType_of_epi` shows that a quotient of a finite-type module sheaf is of finite type. The construction `localGeneratorsDataOfEpi` uses the same cover and takes the images of the generator families, since restriction preserves epimorphisms (the local instance `preservesEpimorphisms_overFunctor`). The finite-type hypothesis on the source is explicit.

For a morphism W ⟶ V, `restrictFreeHom` restricts maps from a free sheaf into `M.over V` to maps into `M.over W`, using the comparison of restricted free sheaves; `epi_restrictFreeHom` preserves their epimorphy. The restriction setup has binary products and pullbacks and uses sheafification of abelian presheaves on the site and slices, with the local-bijectivity characterization. Under that setup, `isLeftAdjoint_overFunctor` gives the adjointness of restriction to a slice, and `isColimitCokernelCoforkOver` restricts cokernels, using additivity and colimit preservation.

On a topological space, `IsFiniteTypeAt` means that some neighbourhood carries finitely many generating sections, and `isFiniteTypeAt_of_isFiniteType` and `isFiniteType_of_forall_isFiniteTypeAt` give the pointwise criterion. In a short exact sequence of module sheaves on the space, finite type of the ends implies finite type of the middle (`isFiniteType_middle_of_shortExact`).

At each point, put the two finite generating families on a common neighbourhood; `exists_lifts_of_epi` shrinks it further to lift the finitely many quotient generators simultaneously. These lifts together with the generators of the subobject give generators of the middle by `epi_freeSumHom`, which uses the cokernel property. Sections over an open are read as global sections of the restriction through `evalOver` and `mkOver`; the generators are assembled with `freeSumHom`, `generatingSectionsOfEpi` and `localGeneratorsDataOfPointwise`.

## Watch for

- The extension theorem is for the site of opens of a space `T : Type u`, with rings and modules in the same universe `u`, whereas the quotient theorem is for a site with the stated assumptions.
- The module docstring also announces the image statement of Tag 01B7 and an "if and only if" form of the pointwise criterion; they are not in this file, which proves the two directions separately.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01B7](https://stacks.math.columbia.edu/tag/01B7) | `isFiniteType_middle_of_shortExact` | finite_type_extension |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 3.3 | `isFiniteType_middle_of_shortExact` | c) finite type |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FiniteTypeExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 37 declarations of the source file 35 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.isFiniteType_iff_forall_isFiniteTypeAt`, `Stacks.SheafOfModules.isFiniteType_image`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
