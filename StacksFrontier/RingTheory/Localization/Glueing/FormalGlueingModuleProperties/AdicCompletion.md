# Finite module glueing for a principal adic completion

Module `StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingModuleProperties.AdicCompletion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R` and an ideal `I`, `FormalGlueing.adicCompletionFunctor` is `I`-adic completion as a functor from `R`-modules to modules over the completion `R^ = AdicCompletion I R`, and `FormalGlueing.finiteExtensionOfScalars` is `S ⊗_R –` on finitely generated modules. When `R` is Noetherian, `FormalGlueing.adicCompletionTensorEquiv` is the isomorphism `R^ ⊗_R M ≃ M^` for a finite `R`-module `M`, `FormalGlueing.finiteAdicCompletion` is completion on finitely generated modules, and `FormalGlueing.finiteAdicCompletionIsoExtensionOfScalars` is the natural isomorphism between completion and `R^ ⊗_R –` there. Its `hom` sends the image of `m` to `1 ⊗ m` and its `inv` sends `r ⊗ m` to `r • m` (the two `simp` lemmas).

`FormalGlueing.exists_adicCompletionGlueingEquivalence` (Stacks 05ET): let `R` be Noetherian, `f ∈ R` and `I = (f)`. There is a natural isomorphism between the two ways from finitely generated `R`-modules to finitely generated `R^_f`-modules (completion then localization, and localization then base change along `R_f → R^_f`), sending `s ⊗ m` to `s ⊗ (1 ⊗ m)`, such that the induced functor from finitely generated `R`-modules to the categorical pullback of finitely generated `R^`-modules and `R_f`-modules over `R^_f`-modules is an equivalence.

The proof applies `FormalGlueing.exists_canonicalModuleGlueingEquivalence` to the flat map `R → R^`, whose maps on quotients by `(f)` are bijective, and restricts the resulting equivalence to finitely generated modules: an `R`-module whose two base changes are finite is finite, because the glueing functor is faithful, so a finitely generated submodule whose base changes are both surjective is the whole module.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05ET](https://stacks.math.columbia.edu/tag/05ET) | `exists_adicCompletionGlueingEquivalence` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 7.3.3 | `finiteAdicCompletionIsoExtensionOfScalars` |  |
| EGA | 0 7.7.8 | `finiteAdicCompletionIsoExtensionOfScalars` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingModuleProperties/AdicCompletion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 18 are kept. The 1 left out are not needed by the results for which the extract is made: `FormalGlueing.extendScalars_eq_extendScalarsOfAlgebra`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
