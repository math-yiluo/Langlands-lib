# Universal graded algebras and graded pushforward

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a ring sheaf R on a site, `SheafOfModules.GradedAlgebra.UnitalHom` consists of module-sheaf morphisms in each degree preserving multiplication of homogeneous sections and the degree-zero unit. Its identity and composition act degreewise, and `UnitalHom.ext` tests equality in every degree.

Fix an R-module sheaf M and a property `P B κ` of a graded algebra B with `κ : M ⟶ B.piece 1`. `IsUniversal P A ι` means `P A ι` and that for each `(B, κ)` satisfying P there is a unique `g : UnitalHom A B` with `ι ≫ g.app 1 = κ`. `IsUniversal.desc` chooses that map; `desc_extends` and `desc_unique` state that it extends `κ` and is the only such map, and `eq_id` that an endomorphism fixing `ι` is the identity. For two universal pairs the two comparison maps are mutually inverse (`IsUniversal.descIsIso`): each composite fixes its generator, hence is the identity by uniqueness. `IsUniversal.pieceIso` packages the resulting isomorphism in each degree, with the product and unit compatibilities given by `pieceIso_mul` and `pieceIso_one`.

For a continuous functor `G : C ⥤ D` of sites and a morphism `φ` from S to the pushforward of R along G, `pushforward` takes the module pushforward in each degree, using the original multiplication and unit evaluated at `G.op.obj U`. In the specialization to a morphism `f : X ⟶ Y` of ringed spaces (`pushforwardRingedSpace`), `pushforwardGenerator` transposes a generator `κ : (modulePullback f).obj F ⟶ B.piece 1` to `F ⟶ (pushforwardRingedSpace f B).piece 1`. The section formula `pushforwardGenerator_val_app` uses the adjunction unit followed by the given generator; `homEquiv_symm_val_app_unit` gives the corresponding formula for the reverse transpose on unit images. The universal property is abstract in P. The square-zero condition, the exterior algebra as its instance, and the pullback comparison from the pullback of `A.piece n` to `B.piece n` with the results on it, all listed in the module docstring, are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FQW](https://stacks.math.columbia.edu/tag/0FQW) | `UnitalHom` | unital homomorphisms of sheaves of graded algebras |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorAlgebraPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 57 declarations of the source file 31 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
