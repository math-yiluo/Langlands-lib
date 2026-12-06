# The internal Hom complex and tensor adjunction

Module `StacksFrontier.Algebra.Homology.InternalHomComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a monoidal closed preadditive category whose tensor product is additive in each variable (`MonoidalPreadditive A`) and which has products indexed by ℤ. For cochain complexes K and L, `internalHomComplex K L`, written Hom•(K, L), has degree n term `∏_p (ihom (K.X p)).obj (L.X (p + n))`, the product over p ∈ ℤ of the internal Homs [Kᵖ, Lᵖ⁺ⁿ]. On the factor at p, the differential from degree n to n + 1 is postcomposition by d_L on the factor at p plus (−1)ⁿ⁺¹ times precomposition by d_K on the factor at p + 1 (`internalHomComplex_d_π`). In d ∘ d the two square terms vanish and the mixed terms cancel; the calculation is checked after every product projection.

Assume moreover a zero object and the hypotheses on graded objects under which Mathlib's monoidal structure on `CochainComplex A ℤ` (total complex of the degreewise tensor product) is defined. Then `stacksInternalHomEquiv` gives a bijection Hom(K ⊗ L, M) ≃ Hom(L, Hom•(K, M)), natural in L (`internalHomEquiv_naturality`). On the summand of bidegree (p, q), transposition uses the closed structure of A and the Koszul sign `(-1)^(p*q)` to match the two differentials (`uncurryComp_comm`, `curryComp_comm`); the two composites are verified against the product projections and the tensor coprojections. With the further hypothesis `GradedObject.HasTensor₄ObjExt`, `internalHomClosed K` and `internalHomAdjunction K` give a right adjoint `Hom•(K, -)` to tensoring on the left by K. These are definitions, not instances.

The module docstring also announces a closed structure on the whole category `CochainComplex A ℤ` as one declaration; the file provides only `internalHomClosed K` for each K.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.1.10 | `internalHomd` | more general |
| SGA | 4 XVII 1.1.10 | `internalHomComplex` | (ii) |
| SGA | 4 XVII 1.1.10 | `internalHomComplex_d_π` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/InternalHomComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 61 declarations of the source file 56 are kept. The 5 left out are not needed by the results for which the extract is made: `CategoryTheory.MonoidalClosed.curry_add`, `CategoryTheory.MonoidalClosed.curry_units_smul`, `CochainComplex.monoidalClosed`, `CochainComplex.ι_internalHomEquiv_symm`, `CochainComplex.ι_internalHomEquiv_symm_assoc`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.MonoidalClosed.uncurry_add` is `CategoryTheory.MonoidalClosed.stacks_uncurry_add` here; `CategoryTheory.MonoidalClosed.uncurry_units_smul` is `CategoryTheory.MonoidalClosed.stacks_uncurry_units_smul` here; `CochainComplex.internalHomEquiv` is `CochainComplex.stacksInternalHomEquiv` here; `CochainComplex.internalHomπ` is `CochainComplex.stacksInternalHomπ` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
