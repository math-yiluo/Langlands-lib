# Flatness of modules on a ringed space is stalkwise

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlat.FlatModuleSheavesAndStalks.FlatIffTorOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space, with one universe for the space, the rings and the modules. The main result, `OXModule.flat_iff_flat_stalk`, says that an O_X-module F is `Flat` (the functor G ↦ G ⊗_{O_X} F preserves monomorphisms) if and only if it is `FlatStalkwise` (every stalk Fₓ is a flat O_{X,x}-module).

## The skyscraper realization of an injection

For a point x and an O_{X,x}-module N, `skyscraperPOM x N` is the skyscraper presheaf of O_X-modules with value N, restricted along the germ maps, on opens containing x, and 0 elsewhere. `skyscraperMapHomApp` and `skyscraperPOMMap` make it functorial in N: a linear map g : N' → N induces g on opens containing x and 0 on the others. `skyscraperPOMMap_presheaf_app_eq` records this on sections, and `skyscraperPOMMap_presheaf_app_injective` shows that every component is injective when g is. `sheafify_skyscraperPOM_stalk_iso_germ` computes on germs the isomorphism identifying the stalk at x of the sheafified skyscraper with N.

`exists_stalk_realized_mono`: for an injective O_{X,x}-linear g : N' → N there are O_X-modules M, M', a monomorphism φ : M → M' and isomorphisms α : Mₓ ≅ N', β : M'ₓ ≅ N with β ∘ φₓ = g ∘ α. The witnesses are the sheafified skyscrapers and the sheafification of `skyscraperPOMMap x g`; φ is a monomorphism because its stalk maps are injective.

## The proof

`flat_stalk_of_flat` proves the forward direction: an injection g of O_{X,x}-modules is realized as φₓ, the morphism φ ⊗ F is again a monomorphism, so it is injective on stalks (`stalkMapAdd_injective_of_mono`), and `rTensor_stalkLinearMap_injective_of_tensorBy_stalk_injective` turns this into injectivity of g ⊗ Fₓ. For the converse, monomorphisms of O_X-modules are detected on stalks (`mono_of_stalkMapAdd_injective`) and tensoring with a stalkwise flat F preserves stalkwise injectivity (`tensorBy_stalk_injective_of_flat`).

## Watch for

Flatness here is preservation of monomorphisms by G ↦ G ⊗ F. The module docstring also announces the Tor₁ criterion of Tag 08BQ and a pushforward isomorphism for skyscraper modules; neither is in the file.

The equivalence is Tag 05NE; the table lists the places in SGA 4 and SGA 6.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 1.6 | `flat_stalk_of_flat` | assertion 1 |
| SGA | 4 V 1.6.2 | `flat_stalk_of_flat` | special case |
| SGA | 4 V 1.7.1 | `flat_stalk_of_flat` | special case |
| SGA | 6 I 5.6.2 | `flat_stalk_of_flat` | special case |
| SGA | 6 III 3.3 | `flat_stalk_of_flat` | (i)⇒(ii), special case |
| SGA | 4 V 1.6 | `flat_iff_flat_stalk` | special case |
| SGA | 6 I 5.6.2 | `flat_iff_flat_stalk` | special case |
| SGA | 6 III 3.3 | `flat_iff_flat_stalk` | (i)⇔(ii), special case |
| SGA | 6 III 5.2 | `flat_iff_flat_stalk` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlat/FlatModuleSheavesAndStalks/FlatIffTorOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 9 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 9 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
