# Existence of injective hulls and essential extensions

Module `StacksFrontier.Algebra.Module.InjectiveHull.Basic.Existence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An injective hull is an essential monomorphism into an injective object (`Module.IsInjectiveHull`). Essentiality means every nonzero subobject of the target meets the source image nontrivially. For modules this says that every nonzero element of the target has a nonzero scalar multiple in the image.

For any ring, `Module.exists_isInjectiveHull` (Tag 08Y3) gives a hull in a module universe at least as large as the ring universe. First embed the module in an injective module, then choose a maximal essential extension inside it by Zorn's lemma (`exists_injective_essential_extension`, stated elementwise). A chain gives an essential extension by taking its union, since any given element belongs to one member of the chain. The maximal extension is injective by the internal criterion below.

- `injective_iff_eq_of_essential_extension` (Tag 08XS): a submodule of an injective module is injective exactly when it has no proper essential extension inside that ambient module.
- `injective_iff_isIso_essentialMono` (Tag 08XS): intrinsically, a module is injective exactly when every essential monomorphism out of it in its universe is an isomorphism. An essential monomorphism with injective source splits, and a split essential monomorphism is an isomorphism. In the converse, quotienting by a maximal submodule disjoint from the image makes an embedding essential; triviality of that essential extension provides the retraction needed in extending maps.

The file also proves, in an abelian category, that a map between extensions is monic if it restricts to a monomorphism on an essential subobject, in the commuting-square form `mono_of_isEssentialMono_of_comp_eq` (Tag 08Y4). The module docstring and section headings also announce the uniqueness of injective hulls, their splitting off from injective modules and the fraction-field and residue-field examples; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08Y2](https://stacks.math.columbia.edu/tag/08Y2) | `IsInjectiveHull` |  |
| [08Y4](https://stacks.math.columbia.edu/tag/08Y4) | `mono_of_isEssentialMono_of_comp_eq` | injective_extension |
| [08XS](https://stacks.math.columbia.edu/tag/08XS) | `injective_iff_eq_of_essential_extension` | characterization inside an injective module |
| [08Y3](https://stacks.math.columbia.edu/tag/08Y3) | `exists_isInjectiveHull` |  |
| [08XS](https://stacks.math.columbia.edu/tag/08XS) | `injective_iff_isIso_essentialMono` | intrinsic characterization |
| [08Y4](https://stacks.math.columbia.edu/tag/08Y4) | `CategoryTheory.Injective.factorThru` | extend_map |
| [08Y4](https://stacks.math.columbia.edu/tag/08Y4) | `CategoryTheory.Injective.comp_factorThru` | extend_map |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/InjectiveHull/Basic/Existence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 17 are kept. The 6 left out are not needed by the results for which the extract is made: `Module.exists_isInjectiveHull_residueField_of_quotient`, `Module.exists_iso_biprod_of_isInjectiveHull`, `Module.exists_iso_of_isInjectiveHull`, `Module.isInjectiveHull_fractionRing`, `Module.isIso_of_isInjectiveHull_of_extends_iso`, `Module.isIso_of_isInjectiveHull_of_isEssentialMono`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
