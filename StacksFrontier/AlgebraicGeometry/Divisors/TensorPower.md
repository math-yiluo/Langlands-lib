# Integer tensor powers of an invertible module

Module `StacksFrontier.AlgebraicGeometry.Divisors.TensorPower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O : Cᵒᵖ ⥤ CommRingCat` be a presheaf of commutative rings on a site `(C, J)`, with a hypothesis `hO` that it is a sheaf; sheafification of abelian groups on `J` is assumed (`HasWeakSheafify`, `WEqualsLocallyBijective`), and rings and modules share one universe `w`. For an invertible sheaf of `O`-modules `L`, tensoring on the right by `L`, `F ↦ (F ⊗ L)^#`, is an autoequivalence; the file iterates it an integer number of times and defines `L⊗ⁿ`, for `n : ℤ`, as the image of the structure sheaf under the `n`th iterate.

## Main definitions and results

- `tensorRightFunctor_isEquivalence` (instance): right tensoring by an invertible `L` is an equivalence. `tensorLeftIsoTensorRight` identifies left and right tensoring by any module through the symmetry of the presheaf tensor product, which transfers the equivalence property from left tensoring.
- `tensorPowerEquivalence L n`: the `n`th power, in Mathlib's sense (`e ^ n`), of the right-tensor autoequivalence; `tensorPower L n` is `L⊗ⁿ`.
- `tensorPower_zero`: `L⊗⁰` is the structure sheaf, by definition. `tensorPowerOneIso`: `L⊗¹ ≅ L`. `tensorPowerSuccIso`: `L⊗ⁿ ⊗ L ≅ L⊗ⁿ⁺¹` for all `n : ℤ`. `tensorPowerReindex`: transport along `n = m`.
- `powNatSuccIso`, `powNatInverseSuccIso` and `powSuccIso`: for an autoequivalence `e` of any category, `e(eⁿ M) ≅ eⁿ⁺¹ M`, built by the case split by which Mathlib defines integer powers; in negative degree the step is the counit.
- `tensorProductBifunctor`: `(M, N) ↦ (M ⊗ N)^#`, tensor of underlying presheaves followed by sheafification, with `tensorProduct`, `tensorProductIso` (its action on a pair of isomorphisms), `tensorProductLeftUnitor`, `tensorProductRightUnitor`, `tensorProductAssociator` and `tensorProductBraiding`.

The unitors sheafify the presheaf unitors and apply the counit of sheafification; the braiding sheafifies the presheaf braiding. The associator compares each nested sheaf tensor product with the sheafified triple presheaf tensor product; that these comparisons are isomorphisms is a result of another file, cited as Tag 05NA.

## Watch for

- `IsInvertible` is the library's own predicate, phrased through tensoring on the left.
- Negative powers are images under the chosen quasi-inverse of the right-tensor equivalence, not a dual module defined by a formula.
- The multiplication `L⊗ⁿ ⊗ L⊗ᵐ ≅ L⊗ⁿ⁺ᵐ` is not in this file; `tensorPowerSuccIso` adds a single factor.
- The unitors, associator and braiding are isomorphisms only; no coherence identities between them are proved here.
- The module docstring also lists the converse criterion, that `L` is invertible when right tensoring by it is an equivalence (Tag 0409 (2)); the file does not contain it.

## References

Tag 01CU (`tensorPower`), Tag 01CS (the left-tensor convention of invertibility) and Tag 05NA (for the associator).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CU](https://stacks.math.columbia.edu/tag/01CU) | `tensorPower` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/TensorPower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 18 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Invertible.isInvertible_iff_tensorRightFunctor_isEquivalence`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
