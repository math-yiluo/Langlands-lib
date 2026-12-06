# A smooth algebra over a reduced base is reduced

Module `StacksFrontier.RingTheory.Smooth.Reduced`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.isReduced_of_smooth` (Stacks 033B): if `R → S` is a smooth ring map, given as an `Algebra R S` instance with `Algebra.Smooth R S`, and `R` is reduced, then `S` is reduced. No Noetherian hypothesis is imposed on `R`. The theorem is a restatement of `Stacks.Smooth.ReducedBase.solution`, which carries the proof.

The proof is the Stacks Project's. Over a perfect field `k`, every localization of a smooth `k`-algebra at a prime is a regular local ring, because its residue field is a separable extension of `k` (Lemma 00TV); a regular local ring is a domain, so a smooth algebra over a perfect field is reduced. Base change to the algebraic closure shows that a smooth algebra over any field is geometrically reduced. The fibres of a smooth map are therefore reduced, and over a Noetherian reduced base reducedness ascends along the flat map `R → S` (Lemma 0C21). In general Mathlib's `Algebra.Smooth.exists_subalgebra_fg` gives `S ≅ R ⊗_{R₀} S₀` with `R₀ ⊆ R` of finite type over `ℤ` and `S₀` smooth over `R₀`; for every finitely generated `R₀`-subalgebra `B ⊆ R`, which is Noetherian and reduced, `S₀ ⊗_{R₀} B` is reduced by the Noetherian case, and `IsReduced.tensorProduct_of_flat_of_forall_fg` passes to `R` by flatness of `S₀`. These intermediate steps are private lemmas of the namespace `Stacks.Smooth.ReducedBase`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [033B](https://stacks.math.columbia.edu/tag/033B) | `Algebra.isReduced_of_smooth` | The ring map is an `Algebra R S` instance and smoothness of it is Mathlib's `Algebra.Smooth R S` (equivalently `(algebraMap R S).Smooth`, by `RingHom.smooth_algebraMap`); reducedness is `IsReduced`. No Noetherian hypothesis, so this is not an instance of Mathlib's `AlgebraicGeometry.GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.15.1 | `isRegularLocalRing_of_smooth_of_perfectField` | special case |
| EGA | IV 17.15.9 | `isRegularLocalRing_of_smooth_of_perfectField` | b ⇒ a |
| SGA | 1 II 5.10 | `isRegularLocalRing_of_smooth_of_perfectField` | smooth implies regular |
| SGA | 1 II 3.1 | `Algebra.isReduced_of_smooth` | reduced, O_y ⇒ O_x |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Smooth/Reduced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
