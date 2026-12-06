# Faithfully flat descent of the Mittag-Leffler property

Module `StacksFrontier.Algebra.MittagLeffler.Descent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be a faithfully flat map of commutative rings and `M` an `R`-module. The file proves Tag 05A5: if the base change `S ⊗[R] M` is a Mittag-Leffler `S`-module, then `M` is a Mittag-Leffler `R`-module. Being Mittag-Leffler is written out as condition (1) of Tag 059E: every map `f : P → M` from a finitely presented module has a map `g : P → Q` into a finitely presented module with `Ker(f ⊗ id_T) = Ker(g ⊗ id_T)` for all `T`.

## Main results

- `Module.mittagLeffler_of_mittagLeffler_tensorProduct` (also `Stacks.MittagLeffler.FlatDescent.solution`): for `R : Type u` with `Small.{v} R`, `S : Type v` with `[Algebra R S] [Module.FaithfullyFlat R S]` and `M : Type v`, the condition for the `S`-module `S ⊗[R] M` implies the condition for `M`, all test modules being in `Type v`.
- `Stacks.MittagLeffler.FlatDescent.finitePresentation_sys` (public instance): every member `sys R M i` of the library's presenting system of `M` is finitely presented.

## Proof

The presenting system of `M` (finite sets of generators with finitely many relations, scalars moved into `Type v` by `Shrink`) is shown to have colimit `M`, and its base change to have colimit `S ⊗[R] M`; the latter uses flatness of `S` to see that an element dying in `S ⊗[R] M` dies at a later index. Applying the equivalence of conditions (1) and (2) of Tag 059E over `S` gives, for each index `i`, a transition map out of `i` that dominates the canonical map after base change. The comparison `N ⊗[R] T → (S ⊗[R] N) ⊗[S] (S ⊗[R] T)` is natural in `N`, and faithful flatness makes it injective, so the containment of kernels descends to `R` (`forall_ker_rTensor_le_of_baseChange`), and Tag 059E over `R` gives condition (1). The source instead descends universal injectivity of a pushout map, using Lemma 0AUM; neither is needed here.

## Watch for

- The Mittag-Leffler condition is written out inline on both sides; no predicate is used.
- `S` and `M` share the universe `Type v`, and `R` is assumed `v`-small.
- The base change is `S ⊗[R] M`, with `S` acting on the left factor; the source writes `M ⊗_R S`.
- Faithful flatness, not flatness alone, is assumed; the comments note that flatness does not suffice.
- The directed colimit of finitely presented modules (Tag 00HA) is obtained here, with named legs, by proving that `M` is the colimit of the system of `Stacks.MittagLeffler.PresentingSystem`, rather than taken from the library's existential form.

## References

Tags 05A5, 059E, 00HA and 0AUM; the comments also cite Tags 059F, 05A3, 05CN, 05CQ, 059Z and 059R. The table of references below gives a place in SGA 3.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05A5](https://stacks.math.columbia.edu/tag/05A5) | `Module.mittagLeffler_of_mittagLeffler_tensorProduct` | Mittag-Leffler is spelled out inline as condition (1) of 059E, as in 05A3, 05CN and   05CQ. The base change is written `S ⊗[R] M`, Mathlib's order, the source writing `M ⊗_R S`. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 11.8.2 | `Module.mittagLeffler_of_mittagLeffler_tensorProduct` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/MittagLeffler/Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
