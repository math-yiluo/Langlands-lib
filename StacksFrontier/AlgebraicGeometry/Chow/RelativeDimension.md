# Relative dimension as a dimension function

Module `StacksFrontier.AlgebraicGeometry.Chow.RelativeDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be a locally Noetherian scheme that is universally catenary (an explicit hypothesis `hS : Scheme.IsUniversallyCatenary S`), δ a dimension function on S and f : X ⟶ S locally of finite type. The library's `relativeDimension δ f` sends x to δ(f x) + trdeg_{κ(f x)} κ(x), the transcendence degree read through `Cardinal.toNat`. `relativeDimension_isDimensionFunction` (Stacks 02JW) states that some dimension function on X takes the value `relativeDimension δ f x` at every x; it is an existence statement.

The two conditions of a dimension function are checked along a specialization x ⤳ y. `relativeDimension_drop_of_specialization` shows that the drop `relativeDimension δ f x - relativeDimension δ f y` is a natural number n equal to the Krull dimension of the local ring at y of the reduced closed subscheme T = closure {x}, cut out by its vanishing ideal and integral by `pointClosureSubscheme_isIntegral`. To prove it, f restricts to a dominant morphism g : T ⟶ U, where U is the reduced closure of f x, again locally Noetherian and universally catenary. The relative dimension does not change: precomposing with a closed immersion keeps the residue fields (a private lemma), and `relativeDimension_postcomp_closedImmersion` identifies the relative dimension over S of a morphism into a closed subscheme with its relative dimension over that subscheme for `pullbackDimensionFunctionClosed`, the pullback of a dimension function along a closed embedding of spaces. Then `relativeDimension_drop_eq_localDimension` applies: for a dominant morphism locally of finite type between integral schemes over a locally Noetherian universally catenary base, the drop from the generic point to x is a natural number n equal to dim 𝒪_{X,x}. Its proof compares the dimension formula of Stacks 02JU (`localDimension_add_trdeg_eq`, from another file) at x and at the generic point, where local rings have dimension zero (`ringKrullDim_genericPoint_eq_zero`), and identifies dim 𝒪_{S,f x} with δ at the generic point of S minus δ(f x).

On an integral scheme the local ring at a point other than the generic point has positive dimension, and at an immediate specialization of the generic point it has dimension one (`ringKrullDim_eq_one_of_immediate_generic`); `immediate_pullback_closedEmbedding` carries an immediate specialization x ⤳ y into T. These give the two conditions.

The file also proves that the underlying space of a scheme is sober (`scheme_stacksSober`) and that on a quasi-sober T0 space the coheight of the closure of a point among the irreducible closed subsets equals the coheight of the point in the specialization order (`coheight_closureSingleton_eq_coheight_point`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02JW](https://stacks.math.columbia.edu/tag/02JW) | `relativeDimension_isDimensionFunction` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 4.2.1 | `scheme_stacksSober` | partial |
| SGA | 6 X 1.5 | `relativeDimension_drop_eq_localDimension` | special case |
| SGA | 6 X 1.5 | `relativeDimension_isDimensionFunction` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/RelativeDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
