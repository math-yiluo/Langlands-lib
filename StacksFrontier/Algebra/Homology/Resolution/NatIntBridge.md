# Natural and integer indexing for injective resolutions

Module `StacksFrontier.Algebra.Homology.Resolution.NatIntBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CochainComplex.toExtendRestrictionUpNat` maps an integer-indexed cochain complex with zero negative terms to the extension by zero of its restriction to the natural numbers. For a shape embedding preserving and reflecting the differential relation, `Functor.mapExtendIso` compares applying an additive functor with extending a complex; the file gives its components and naturality.

## Descent and adapted resolutions

For an augmentation `ε : single₀ Z ⟶ K` that is a quasi-isomorphism of natural-number-indexed cochain complexes, `mono_f_of_quasiIso_single₀` shows that every component of `ε` is monic. In degree zero this follows by comparing cycles with homology, and the source is zero in positive degrees. If the terms of `L` are injective, `CochainComplex.exists_desc_of_quasiIso` factors any `γ : single₀ Z ⟶ L` strictly through `ε`: extend to integer indexing, apply the K-injective factorization, and restrict back. The corresponding object-resolution result takes `L` to be the complex of an injective resolution of an object `Y`, with `γ` induced by a map `Z ⟶ Y`.

For an additive functor `F` between abelian categories, suppose every object embeds into an object satisfying `I`, and in every short exact sequence whose first two objects satisfy `I`, the quotient satisfies `I` and the image sequence is short exact. `RightAcyclicCriterion.prop_of_iso` transports `I` across isomorphisms; `map_quasiIso_nat` applies the integer-indexed criterion after extension by zero. It shows that `F` preserves a quasi-isomorphism between natural-number-indexed complexes with all terms satisfying `I`.

Given a comparison map from a resolution `K` of `X` to an injective resolution `J` of `X` commuting with the augmentations, and with the terms of both complexes satisfying `I`, `isIso_homologyMap_map_of_desc` makes the comparison an isomorphism on homology after applying `F`. `stacksIsoRightDerivedObjOfQuasiIso` packages the resulting identification of `RⁿF(X)` with `Hⁿ(F(K))`.

Finally, `exactAt_mapHomologicalComplex_cochainComplex` shows that applying an additive functor `G` to an injective resolution of an object whose higher right derived functors under `G` vanish gives an integer-indexed complex exact away from degree zero: negative terms vanish, and positive homology computes the higher right derived functors.

The module docstring also announces the passages between the two kinds of injective resolution, the round-trip isomorphisms, and the uniqueness of descents up to homotopy; none of these is in the file, so `toExtendRestrictionUpNat` is not shown here to be an isomorphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [013P](https://stacks.math.columbia.edu/tag/013P) | `exists_desc_of_quasiIso` | part (2), for `ℕ`-indexed complexes, with the source required only to be quasi-isomorphic to a complex concentrated in degree zero and the target only to have injective terms |
| [05T8](https://stacks.math.columbia.edu/tag/05T8) | `map_quasiIso_nat` | the quasi-isomorphism half, for `ℕ`-indexed complexes |
| [05T8](https://stacks.math.columbia.edu/tag/05T8) | `isIso_homologyMap_map_of_desc` | the computation of `Rⁿ F` by a resolution by `I`-objects, for `ℕ`-indexed resolutions |
| [05T8](https://stacks.math.columbia.edu/tag/05T8) | `stacksIsoRightDerivedObjOfQuasiIso` | the resulting identification of `Rⁿ F (X)` with `Hⁿ (F (K))` |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.1.4 | `exists_desc_of_quasiIso` | partial |
| SGA | 2 VIII 1.4 | `exists_desc_of_quasiIso` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Resolution/NatIntBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 13 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.InjectiveResolution.isoRightDerivedObjOfQuasiIso` is `CategoryTheory.InjectiveResolution.stacksIsoRightDerivedObjOfQuasiIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
