# A finite ambient algebra for affine Zariski’s Main Theorem

Module `StacksFrontier.RingTheory.ZariskisMainTheorem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be a quasi-finite `R`-algebra of finite type. `quasiFinite_exists_finite_subalgebra` finds an `R`-subalgebra `T` of `S`, contained in the integral closure of `R` in `S` and finite as an `R`-module, such that `Spec S → Spec T` is an open embedding and `T_g → S_g` is bijective for every `g ∈ T` whose basic open `D(g)` lies in the image of that map.

The construction starts from Mathlib's Zariski main property of quasi-finite algebras: `exists_awayMap_integralClosure_bijective` gives, around each prime of `S`, an element `g` of the integral closure `S'` with `S'_g → S_g` bijective, and `exists_finset_awayMap_integralClosure_bijective` chooses finitely many such elements whose basic opens cover `Spec S`. `exists_finite_subalgebra_awayMap_bijective` adjoins to them finitely many witnesses, one for each chosen element and algebra generator of `S`, obtaining a module-finite subalgebra of `S'` over which the localizations stay bijective. `isOpenEmbedding_comap_of_forall_exists_awayMap_bijective` turns the cover into the open embedding, and `awayMap_bijective_of_basicOpen_subset_range` extends bijectivity to every basic open inside the image, with `exists_pow_mul_eq_of_awayMap_surjective` and `LocalizedModule.map_surjective_of_forall_exists_smul_eq` as tools for surjectivity of localized maps.

The module docstrings also announce results on integrality after subtracting a polynomial and on conductors of finite maps from polynomial rings, and the open embedding and bijectivity statements for the whole integral closure; those results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00QB](https://stacks.math.columbia.edu/tag/00QB) | `quasiFinite_exists_finite_subalgebra` | (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 4.4.3 | `quasiFinite_exists_finite_subalgebra` | affine case, X=X' |
| EGA | IV 8.12.6 | `quasiFinite_exists_finite_subalgebra` | affine case |
| EGA | IV 18.12.13 | `quasiFinite_exists_finite_subalgebra` | affine case |
| EGA | III 4.4.6 | `quasiFinite_exists_finite_subalgebra` | special case |
| EGA | IV 8.12.9 | `quasiFinite_exists_finite_subalgebra` | Affine case |
| SGA | 1 VIII 6.4 | `quasiFinite_exists_finite_subalgebra` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/ZariskisMainTheorem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 10 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
