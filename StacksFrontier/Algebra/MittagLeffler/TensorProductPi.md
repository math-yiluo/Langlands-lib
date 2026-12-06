# Mittag-Leffler modules and tensor products with direct products

Module `StacksFrontier.Algebra.MittagLeffler.TensorProductPi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R` and an `R`-module `M`, the file proves that `M` is Mittag-Leffler if and only if, for every family `(Q α)` of `R`-modules, the canonical map `M ⊗[R] (∀ α, Q α) → ∀ α, M ⊗[R] Q α` is injective.

## Main result

- `Module.mittagLeffler_iff_piRightHom_injective` (Tag 059M), proved as `Stacks.MittagLeffler.TensorProductPi.solution`. The left side reads: for every finitely presented `P` and every `f : P → M` there are a finitely presented `Q` and `g : P → Q` with `Ker(f ⊗ id_N) = Ker(g ⊗ id_N)` for every module `N`. The right side is injectivity of Mathlib's map `TensorProduct.piRightHom R R M Q` for every index type `A` and family `Q`. The only hypothesis is `Small.{v} R`, where `M : Type v`.

Private helpers record the naturality of the comparison map in its left factor, that every element of `M ⊗ N` comes from `P ⊗ N` for a finitely presented `P` mapping to `M` (the proof takes `P` finite free), and that every finitely presented module in `Type v` is isomorphic to a standard quotient `Shrink (Fin n → R) ⧸ span (range c)`.

## Proof

Both directions rest on Proposition 059K: the comparison map is bijective for a finitely presented module. Forward: a kernel element comes from `P ⊗ ∏ Q α` with `P` finite free; the map `g` given by the Mittag-Leffler condition, together with bijectivity for its finitely presented target, kills it. Converse: injectivity is applied to the family indexed by all standard presented modules together with an element of `Ker(f ⊗ id)`; these elements assemble into one element of `P ⊗ ∏ Q α` that dies in `M ⊗ ∏ Q α`, Lemma 059L gives a finitely presented `P'` through which `f` factors and which kills it, and domination follows from the criterion of Lemma 059C.

## Watch for

- "Mittag-Leffler" is not expressed using a separate predicate here, and is distinct from Mathlib's `CategoryTheory.Functor.IsMittagLeffler`, which concerns inverse systems. It is written out inline as condition (1) of Proposition 059E, the one condition intrinsic to `M`; its equivalence with the other conditions of 059E (Definition 059F) is not used here.
- All test data live in `Type v`, the universe of `M`: the modules `P`, `Q`, `N`, the index type `A` and the family. Hence `Small.{v} R`, automatic when `R : Type v`; larger families need a `ULift` copy of `M`.
- The statement concerns the specific map `piRightHom`, not the existence of some injection.

## References

Tag 059M. The comments also cite Tags 059C, 059D, 059E, 059F, 059I, 059J, 059K, 059L and 05CQ.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059M](https://stacks.math.columbia.edu/tag/059M) | `Module.mittagLeffler_iff_piRightHom_injective` | Mittag-Leffler is spelled out inline as condition (1) of 059E; test data in the universe of `M`, as in 059J and 059K, whence `Small.{v} R`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/MittagLeffler/TensorProductPi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
