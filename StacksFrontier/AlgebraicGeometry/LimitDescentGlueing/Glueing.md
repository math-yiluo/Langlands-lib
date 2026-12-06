# Descending a morphism of finite presentation to a stage

Module `StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.Glueing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Here `FinitePresentation` bundles local finite presentation, quasi-compactness and quasi-separatedness of a morphism. `FinitePresentation.of_isPullback` carries it along base change, and `finitePresentation_of_compactSpace` obtains it from local finite presentation for a quasi-compact quasi-separated source over a quasi-separated target. `exists_isPullback_transport` moves a cartesian square exhibiting X ⟶ c.pt as the base change of a model over a stage to any later stage; `exists_isPullback_transport_open` also moves a quasi-compact open of the model that cuts out a given open of X, assuming affine transitions. `isoOfImageEq`, `isCompact_preimage_ι`, `image_preimage_ι` and `finitePresentation_ι_comp` are small facts on opens of open subschemes.

Let S be the vertex of a limit cone over a cofiltered diagram of quasi-compact quasi-separated schemes with affine transitions. The predicate `LimitDescent.HasModel` says that a morphism X ⟶ S is the base change, along a cone leg, of a morphism of finite presentation over that stage; `HasModel.of_iso` makes it invariant under isomorphism over S. For an index category in the scheme universe, `LimitDescent.exists_isPullback_of_finitePresentation` proves that every X ⟶ S of finite presentation has a model.

The proof takes a finite cover of X by quasi-compact opens whose restrictions have affine models, and inducts over finite sets of members, gluing two quasi-compact pieces at a time. Their intersection is quasi-compact, so it descends to a quasi-compact open in each model; after passing to a common later stage, the two descents of the intersection are identified by an isomorphism compatible with both presentations. The two models are glued as a pushout along that isomorphism, the open-cover criterion identifies the base change of the glued model with X, and local finite presentation is checked on the two pieces. The glued model is quasi-separated because the overlap is quasi-compact. An empty scheme has the empty open of a stage as model.

`LimitDescent.exists_isPullback_of_finitePresentation_of_essentiallySmall` allows an essentially small index category in other universes by passing to a small model, and `LimitDescent.exists_model_of_finitePresentation_of_essentiallySmall` restates it as an isomorphism in the over-category with `Over.pullback`. `LimitDescent.hasFinitePresentationModels` proves the predicate `HasFinitePresentationModels`. The isomorphism used to glue overlaps is a proof ingredient; the conclusions concern objects, not morphisms between models. The variants for a locally small, initially small index and for a directed inverse system, announced in the module docstring, are not in this file.

The file presents the essentially small version as the essential-surjectivity half of Stacks Project Tag 0EY1; the identification of the two descents of an intersection is the imported form of Tag 081E, and the file also cites Tag 01Z4.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ZM](https://stacks.math.columbia.edu/tag/01ZM) | `exists_model_of_finitePresentation_of_essentiallySmall` | part (1) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.4.3 | `FinitePresentation.of_isPullback` | (iii), special case |
| EGA | IV 1.6.2 | `FinitePresentation.of_isPullback` |  |
| SGA | 1 VIII 3.6 | `FinitePresentation.of_isPullback` |  |
| EGA | IV 8.1.1 | `exists_isPullback_of_finitePresentation` | more general |
| SGA | 3 VIB 10.0 | `exists_isPullback_of_finitePresentation` | more general |
| EGA | IV 8.8.3 | `exists_isPullback_of_finitePresentation_of_essentiallySmall` | essential surjectivity |
| SGA | 3 VIB 10.0 | `exists_model_of_finitePresentation_of_essentiallySmall` | (ii) |
| SGA | 4 VII 5.2 | `exists_model_of_finitePresentation_of_essentiallySmall` | (b) |
| SGA | 4 VII 5.3 | `exists_model_of_finitePresentation_of_essentiallySmall` | essential surjectivity |
| EGA | IV 8.1.1 | `exists_model_of_finitePresentation_of_essentiallySmall` | more general |
| EGA | IV 8.8.3 | `exists_model_of_finitePresentation_of_essentiallySmall` | essential surjectivity |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitDescentGlueing/Glueing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 23 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.LimitDescent.exists_isPullback_of_finitePresentation_of_initiallySmall`, `AlgebraicGeometry.LimitDescent.exists_model_of_finitePresentation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 11 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 7 others belong to declarations left out.
