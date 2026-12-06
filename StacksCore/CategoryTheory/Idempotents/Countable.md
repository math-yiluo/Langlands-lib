# Idempotent completeness from countable powers and copowers

Module `StacksCore.CategoryTheory.Idempotents.Countable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves that a preadditive category is idempotent complete (Karoubian) as soon as each object has a countable power and every split epimorphism has a kernel, and dually with countable copowers and cokernels of split monomorphisms. The tool is the Bökstedt–Neeman telescope of an idempotent.

## Main definitions and results

- `CategoryTheory.Idempotents.idempotentTelescope p`: for `p : Z ⟶ Z` and the countable power `∏ₙ Z`, the endomorphism `(aₙ)ₙ ↦ (p aₙ + (𝟙 − p) aₙ₊₁)ₙ`.
- `isSplitEpi_idempotentTelescope`: if `p ≫ p = p`, the telescope is a split epimorphism; the section is written down explicitly.
- `hasKernel_of_hasKernel_idempotentTelescope`: if `p` is idempotent and the telescope has a kernel, then `p` has a kernel, namely the kernel of the telescope read on component `0`.
- `isIdempotentComplete_of_hasCountableProducts`: if every object `Z` has a power `∏ₙ Z` indexed by `ℕ` and every split epimorphism has a kernel, then `C` is idempotent complete.
- `isIdempotentComplete_of_hasCountableCoproducts`: if every object has a copower indexed by `ℕ` and every split monomorphism has a cokernel, then `C` is idempotent complete.

Helper lemmas show that the kernel inclusion of the telescope vanishes on every component past `0`, is killed by `p` on each component, and is a monomorphism on component `0`.

## Proofs

The first theorem uses Mathlib's criterion that a preadditive category is idempotent complete when every idempotent has a kernel: the telescope of `p` is split epi, so it has a kernel by hypothesis, and that kernel gives a kernel of `p`. The second applies the first to `Cᵒᵖ`, where copowers become powers and split monomorphisms become split epimorphisms.

## Points to watch

- The hypotheses are weaker than in Tag 05QV: only the single countable power `∏ₙ Z` of each object (respectively copower) is assumed, not all countable products. The names keep the phrase "countable products". `HasCountableProducts C` supplies the hypothesis by instance search, as does `HasCoproducts` for the dual.
- The hypothesis on kernels is an explicit argument `h` quantified over all split epimorphisms (respectively split monomorphisms), not an instance.

## References

Tag 05QV, parts (1) and (2).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05QV](https://stacks.math.columbia.edu/tag/05QV) | `isIdempotentComplete_of_hasCountableProducts` | (1) |
| [05QV](https://stacks.math.columbia.edu/tag/05QV) | `isIdempotentComplete_of_hasCountableCoproducts` | (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Idempotents/Countable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
