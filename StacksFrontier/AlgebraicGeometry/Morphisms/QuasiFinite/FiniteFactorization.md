# Finite factorization of a quasi-finite affine morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteFactorization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For affine schemes X, Y and `f : Y ⟶ X` locally of finite type and locally quasi-finite, `AlgebraicGeometry.exists_isOpenImmersion_isFinite_factorization` gives an affine Z, an open immersion `j : Y ⟶ Z` and a finite `π : Z ⟶ X` with `j ≫ π = f`. There is no separate quasi-compactness hypothesis.

For a ring map `φ : A ⟶ B`, `isOpenImmersion_SpecMap_of_forall_exists_awayMap_bijective` shows that `Spec.map φ` is an open immersion, assuming injectivity on spectra and, for each prime 𝔮 of B, an a ∈ A with φ(a) ∉ 𝔮 such that the induced map of localizations `A_a → B_{φ a}` is bijective. The spectra of the localized rings give the open charts. Its variant `isOpenImmersion_SpecMap_of_isOpenEmbedding_comap` uses an open embedding on spectra and the localization isomorphism for every basic open of the target contained in the image.

The factorization applies the finite-subalgebra form of Zariski's main theorem to the section-ring map; the subalgebra gives π and the open-embedding criterion gives j. The module docstring also lists a criterion from an open range without injectivity; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03GU](https://stacks.math.columbia.edu/tag/03GU) | `exists_isOpenImmersion_isFinite_factorization` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 18.12.13 | `exists_isOpenImmersion_isFinite_factorization` | affine case |
| EGA | IV 8.12.6 | `exists_isOpenImmersion_isFinite_factorization` | affine case |
| EGA | III 4.4.3 | `exists_isOpenImmersion_isFinite_factorization` | special case |
| SGA | 3 VIB 5.6.0 | `exists_isOpenImmersion_isFinite_factorization` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/FiniteFactorization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isIso_ofHom_awayMap`, `AlgebraicGeometry.isOpenImmersion_specMap_of_isOpen_range_comap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
