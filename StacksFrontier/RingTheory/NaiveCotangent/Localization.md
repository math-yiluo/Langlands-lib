# Naive cotangent complexes for a principal localization

Module `StacksFrontier.RingTheory.NaiveCotangent.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be a ring map, `P` a presentation of `S` over `R` (`Generators R S ι`) with kernel `I`, `g ∈ S`, and `T` a localization of `S` away from `g`. Adjoining one variable `x ↦ 1/g` gives the presentation `(localizationAway T g).comp P` of `T` over `R`, with kernel `J`. `Algebra.Generators.exists_cotangentComplex_comp_localizationAway_eq_prodMap` gives `T`-linear equivalences of its cotangent module `J/J²` with `T ⊗_S (I/I²) × (gx − 1)/(gx − 1)²` and of its cotangent space with the base change of the cotangent space of `P` times the cotangent space of `localizationAway T g`, which carry its differential to the product of the base-changed differential of `P` and the differential of `localizationAway T g`. They are compatible with the canonical maps from the base-changed terms and to the second factors. The second factor is free of rank one in each degree, on the class of `gx − 1` and on `dx`, with differential multiplication by the unit `g`. To make the differential diagonal, the splitting of the cotangent space by `dx` is corrected by a transvection `(a, b) ↦ (a + u b, b)`.

`Algebra.Generators.nonempty_cotangent_baseChange_prod_linearEquiv_of_isLocalizationAway`: for a presentation `P` of `S` on `n` variables and a presentation `Q` of `T` on `m` variables, with kernels `I` and `J`, there is a `T`-linear isomorphism `(T ⊗_S I/I²) × Tᵐ ≅ J/J² × Tⁿ`; only its existence is asserted. Since the second factor above has bijective differential, the base-changed complex of `P` is homotopy equivalent to that of the composite presentation, and so to that of `Q`, as any two presentations of `T` are homotopy equivalent through the maps of extensions between them. A version of Schanuel's lemma for two-term complexes, proved with a private structure `TwoTermHomotopyEquiv` of homotopy equivalences, gives `A₁ × B₀ ≅ B₁ × A₀` for homotopy equivalent complexes `A₁ → A₀` and `B₁ → B₀`; the cotangent spaces are free on the variables.

The module docstring and several section docstrings also announce the bijection on `H₁` for an arbitrary localization of the target, the whole of Tag 08JZ, the contractibility of the complex of a localization, the comparison under localization of the base and the complex of a polynomial algebra; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00S6](https://stacks.math.columbia.edu/tag/00S6) | `nonempty_cotangent_baseChange_prod_linearEquiv_of_isLocalizationAway` | The isomorphism is non-canonical: `Nonempty` of a linear equivalence is the whole statement. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 6.4 | `transvection` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/NaiveCotangent/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 92 declarations of the source file 63 are kept. The 29 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
