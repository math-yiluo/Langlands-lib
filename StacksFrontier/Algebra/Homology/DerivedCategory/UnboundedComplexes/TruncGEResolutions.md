# Compatible resolutions of the truncations `K.truncGE (-n)` of a complex

Module `StacksFrontier.Algebra.Homology.DerivedCategory.UnboundedComplexes.TruncGEResolutions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be an abelian category, `P` a class of objects of `A` and `K` an arbitrary cochain complex. The file proves Stacks 070F: the canonical truncations `K.truncGE (-n)` can be resolved by bounded below complexes with terms in `P`, compatibly with the canonical maps `K.truncGE (-(n+1)) ⟶ K.truncGE (-n)`. It is obtained by dualising the ladder for the truncations `truncLE n` proved in an imported file.

## Main result

`CochainComplex.exists_sequence_quasiIso_truncGE`. Assume `P` contains a zero object, is closed under binary biproducts, and every object of `A` has a monomorphism into an object in `P`. Then there are complexes `I n` (`n : ℕ`), quasi-isomorphisms `f n : K.truncGE (-n) ⟶ I n` and maps `g n : I (n+1) ⟶ I n` such that:

- each `f n` is degreewise a monomorphism;
- `I n` is strictly `≥ -n` and all its terms satisfy `P`;
- in each degree, `I (n+1)` is isomorphic to `I n ⊞ C` with `C` in `P`, the isomorphism carrying `g n` to the projection `biprod.fst`;
- the ladder commutes after precomposition with the canonical maps `K ⟶ K.truncGE (-n)`.

## Proof

The ladder for `truncLE n` is applied in `Aᵒᵖ` to the isomorphism closure of the opposite class, and transported back. The private lemma `exists_truncGE_iso` identifies the opposite of `truncLE n` of the opposite complex with `K.truncGE (-n)`, using only the universal properties of the canonical truncation maps. A last step replaces every term by an isomorphic object in `P` (`replaceTerms`). Helpers compare quasi-isomorphisms, monomorphisms and bounds across the duality.

## Watch for

- `P` is not assumed closed under isomorphisms, so the kernel of `g n` is given as an object `C` in `P` together with an isomorphism to a biproduct, not as a chosen kernel; closure under finite products is stated as closure under binary biproducts.
- Mathlib has no transition maps between the truncations, so commutativity of the ladder is stated through the maps out of `K`.
- The bound recorded is the sharp `IsStrictlyGE (-n)`, and the ladder starts at `n = 0`.
- All auxiliary declarations are private.

## References

Tag 070F; the docstring calls it the dual of Tag 06XX.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [070F](https://stacks.math.columbia.edu/tag/070F) | `exists_sequence_quasiIso_truncGE` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/UnboundedComplexes/TruncGEResolutions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 40 declarations of the source file 36 are kept. The 4 left out are not needed by the results for which the extract is made: `CochainComplex.doubleOpIso_hom_f`, `CochainComplex.replaceTermsIso_hom_f`, `CochainComplex.replaceTermsIso_inv_f`, `CochainComplex.unopCx_X`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
