# Composition for the derived internal Hom on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedComposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rc be a sheaf of commutative rings on a space X in `TopCat.{u}`, with `HasSheafify` and `WEqualsLocallyBijective` for abelian sheaves on X, the sheaf tensor product additive in each variable and the total tensor complexes existing. For objects K, L, M of D(𝒪_X), `derivedSheafHomComposition K L M` is the composition morphism of Tag 0A8V

c_{K,L,M} : RSheafHom(L, M) ⊗^L_{𝒪_X} RSheafHom(K, L) ⟶ RSheafHom(K, M).

It is the ringed-site composition morphism for `ringedSite Rc`, the site of opens of X, taken with the canonical derived tensor product and the derived internal Hom `derivedInternalHom`; there it is built on the chosen K-injective representatives of K, L and M from the composition of internal Hom complexes, read in D(𝒪_X) through the canonical map from the derived tensor product to the total tensor product of complexes.

Writing RSheafHom(f, g) for `derivedSheafHomMap f g` and f ⊗ g for `derivedTensorMap f g`, the three statements, each read off from the ringed-site version, are:

- `derivedSheafHomComposition_natural_source`: for k : K' ⟶ K, c_{K,L,M} ≫ RSheafHom(k, 1_M) = (1 ⊗ RSheafHom(k, 1_L)) ≫ c_{K',L,M};
- `derivedSheafHomComposition_natural_target`: for m : M ⟶ M', c_{K,L,M} ≫ RSheafHom(1_K, m) = (RSheafHom(1_L, m) ⊗ 1) ≫ c_{K,L,M'};
- `derivedSheafHomComposition_dinatural_middle`: for l : L ⟶ L', (1 ⊗ RSheafHom(1_K, l)) ≫ c_{K,L',M} = (RSheafHom(l, 1_M) ⊗ 1) ≫ c_{K,L,M}, both maps going out of RSheafHom(L', M) ⊗^L RSheafHom(K, L).

The module docstring also lists a computation of c on K-injective and K-flat representatives, which is not in the file; the K-flat model named in the docstring of `derivedSheafHomComposition` belongs to that computation, not to the construction.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A8V](https://stacks.math.columbia.edu/tag/0A8V) | `derivedSheafHomComposition` | the canonical composition morphism |
| [0A8V](https://stacks.math.columbia.edu/tag/0A8V) | `derivedSheafHomComposition_natural_source` | functoriality in the source |
| [0A8V](https://stacks.math.columbia.edu/tag/0A8V) | `derivedSheafHomComposition_natural_target` | functoriality in the target |
| [0A8V](https://stacks.math.columbia.edu/tag/0A8V) | `derivedSheafHomComposition_dinatural_middle` | functoriality in the intermediate object |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedComposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.derivedSheafHomComposition_kFlatModel`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
