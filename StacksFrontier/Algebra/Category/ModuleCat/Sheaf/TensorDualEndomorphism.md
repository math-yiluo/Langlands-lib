# F ⊗ F^∨ ≅ 𝓗om(F, F) and the canonical coevaluation

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorDualEndomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be a sheaf of modules over a presheaf of commutative rings O on a site (C,J), such that the underlying ring presheaf is a sheaf. Put F^∨ = ℋom(F,O). The map `Stacks.SheafOfModules.tensorDualToEndomorphism` (all names below are in `Stacks.SheafOfModules`), induced by the presheaf-level map `endPresheaf`, goes from the sheafified tensor F ⊗ F^∨ to ℋom(F,F) and sends f ⊗ λ to the operator g ↦ λ(g)·f (`rankOneSection` and `tensorDualToEndomorphism_toTensorSheafSection`).

A `FiniteDualBasis F U I` is a finite family (eᵢ,λᵢ) over U satisfying Σᵢ λᵢ(g)eᵢ = g after restriction to every object over U. `bijective_endPresheaf_app_of_finiteDualBasis` uses a ↦ Σᵢ a(eᵢ) ⊗ λᵢ to invert the rank-one map on sections over U. When a family carrying such bases covers the final object, restriction of the bases gives local bijectivity (`isLocallyInjective_endPresheaf`, `isLocallySurjective_endPresheaf`), and sheafification makes the map an isomorphism (`isIso_tensorDualToEndomorphism`).

`coevaluation` is the inverse image of `identityEndomorphism` (`coevaluation_comp_tensorDualToEndomorphism`); by `coevaluation_app_one_eq_sum_of_dualBasis` it sends 1 to Σᵢ eᵢ ⊗ λᵢ over any U with a finite dual basis, since that sum represents the identity. Rings and modules are in universe max(u,v) for a site C : Type u with morphisms in v; the sheaf-level results assume `HasWeakSheafify` and `WEqualsLocallyBijective` for abelian groups in that universe. The cover hypothesis is explicit dual-basis data, not a locally direct-summand predicate; the duality triangle identities are not proved here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FNV](https://stacks.math.columbia.edu/tag/0FNV) | `tensorDualToEndomorphism_toTensorSheafSection` | the rank-one map `ℱ ⊗ ℱ^∨ ⟶ 𝓗om(ℱ,ℱ)` read on sections: a local pure tensor `f ⊗ λ` goes to the endomorphism `g ↦ λ(g) • f`. This pins the morphism down; the companion clause `isIso_tensorDualToEndomorphism` says it is an isomorphism |
| [0FNY](https://stacks.math.columbia.edu/tag/0FNY) | `tensorDualToEndomorphism_toTensorSheafSection` | the map `ℱ ⊗ 𝓗om(ℱ,𝒪) ⟶ 𝓗om(ℱ,ℱ)` read on sections, which pins it down |
| [0FNV](https://stacks.math.columbia.edu/tag/0FNV) | `isIso_tensorDualToEndomorphism` | the rank-one map `ℱ ⊗ ℱ^∨ ⟶ 𝓗om(ℱ,ℱ)` is an ISOMORPHISM when `ℱ` admits a finite dual basis on a covering family. A different assertion from the section formula that pins the map down, which is carried by `tensorDualToEndomorphism_toTensorSheafSection` |
| [0FNV](https://stacks.math.columbia.edu/tag/0FNV) | `coevaluation` | EXISTENCE of the canonical coevaluation `𝒪 ⟶ ℱ ⊗ ℱ^∨`, as a named morphism. Its value on local sections is a separate assertion, carried by `coevaluation_app_one_eq_sum_of_dualBasis` |
| [0FNV](https://stacks.math.columbia.edu/tag/0FNV) | `coevaluation_app_one_eq_sum_of_dualBasis` | the canonical coevaluation READ ON SECTIONS: over an object of the covering family it sends `1` to `∑ i, eᵢ ⊗ λᵢ` for a finite dual basis. This is what makes the coevaluation canonical rather than `some morphism exists` |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 IIIB 5.0 | `isIso_tensorDualToEndomorphism` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorDualEndomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 50 declarations of the source file 49 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.endEval_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
