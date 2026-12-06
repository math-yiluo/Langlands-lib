# Direct image and restriction of presheaves and sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : C ⥤ D` be a functor and `R` a presheaf of rings on `D`. For a presheaf of `f.op ⋙ R`-modules `N`, `PresheafOfModules.directImageObj` at `x ∈ Dᵒᵖ` consists of families `s_j ∈ N(y_j)` indexed by arrows `x → fᵒᵖ(y_j)`, compatible with arrows of the structured-arrow category. Each scalar in `R(x)` acts on the `j`-component through the structural ring map, and restriction reindexes the families by precomposing the structural arrows. Morphisms act componentwise in `PresheafOfModules.directImage`.

`PresheafOfModules.isPointwiseRightKanExtension_directImageCounit` proves that the underlying abelian presheaf is the pointwise right Kan extension, using the universal property of compatible families. `PresheafOfModules.pushforward₀DirectImageAdjunction` makes restriction (Mathlib’s `pushforward₀`) left adjoint to this direct image. The unit gives the family of restrictions of a section and the counit evaluates a family at the identity index. The triangle identities follow from the identity restriction and compatibility of the family. The same adjunction with restriction written as `pushforward` along an identity coefficient map is `PresheafOfModules.pushforwardDirectImageAdjunction`.

If the sites have topologies `J,K` and `f` is continuous and cocontinuous, `SheafOfModules.directImage` carries sheaves of modules over the restricted coefficient sheaf to sheaves of modules over the coefficient sheaf on `D`. The sheaf condition follows from the pointwise Kan extension along a cocontinuous functor. Restricting the presheaf adjunction gives `SheafOfModules.pushforwardDirectImageAdjunction`.

## Watch for

Here the functor called `pushforward₀` acts by precomposition and is the inverse image, not the direct image. The presheaf construction needs no topology. The modules on both sides are in universe `max uC vD w`, with `uC` the object universe of `C` and `vD` the morphism universe of `D`. The module docstring also describes global sections over a terminal object, an isomorphism with the right Kan extension, the reindexing comparison, direct images along composites, a sheaf-level `pushforward₀` and variants along an equality of structure sheaves; none of these is in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 Vbis 2.4.0 | `SheafOfModules.pushforwardDirectImageAdjunction` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 60 declarations of the source file 20 are kept. The 40 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
