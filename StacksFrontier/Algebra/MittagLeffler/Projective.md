# Flat, countably generated Mittag-Leffler modules are projective

Module `StacksFrontier.Algebra.MittagLeffler.Projective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `M` an `R`-module that is flat, countably generated and Mittag-Leffler. The file proves Tag 059X: `M` is projective.

## Main results

- `Module.Flat.projective_of_isMittagLeffler_of_countablyGenerated (R : Type u) [Small.{v} R] (M : Type v) [Module.Flat R M]`, with hypotheses `IsMittagLeffler.{u, v, v, v, v} R M` and `Module.CountablyGenerated R M`, concludes `Module.Projective R M`.
- `Stacks.MittagLeffler.FlatIsProjective.solution`: the same statement with the Mittag-Leffler condition written out as condition (1) of Tag 059E and countable generation as a countable spanning set.

The private part builds, for a directed system `F` of `R`-modules and a module `X`, the dual inverse system `Hom(F i, X)` (`dualTrans`, `dualMor`), translates the categorical Mittag-Leffler condition of Tag 059A into the elementwise one used for Tag 0598 (`isMittagLefflerSystem_dualTrans`), and shows that, when the members of `F` are finitely presented, dualizing a surjection onto a flat module gives a short exact sequence of inverse systems (`isExactSeq_dual`).

## Proof

Every module is the colimit of a directed system of finitely presented modules, built from the library's presenting system. By Tag 059E the Mittag-Leffler condition gives condition (3) for this system; Tag 059W, with countable generation, shrinks it to a countable directed subsystem, which is a Mittag-Leffler system by Tag 059E again. For the free cover `p : L → M`, `L = M →₀ Shrink.{v} R`, the sequences `0 → Hom(F i, Ker p) → Hom(F i, L) → Hom(F i, M) → 0` are exact, surjectivity coming from flatness (Mathlib's `Module.Flat.exists_factorization_of_finitePresentation`, Tag 058E). Tag 0598 lifts the family of colimit legs to a compatible family into the free module, which splits `p`. Lazard's theorem (Tag 058G), used by the source, is avoided.

## Watch for

- The Mittag-Leffler hypothesis is the library's own predicate `IsMittagLeffler`, with the universes of the finitely presented and test modules all fixed to that of `M`; countable generation is the library's `Module.CountablyGenerated` (the comments refer to Tag 0GVD for it).
- `Small.{v} R` is assumed; it holds when `R` and `M` share a universe.
- The proof rests on results of other files: the criteria of Tag 059E, the countable subsystem of Tag 059W and the exactness of limits of Tag 0598.

## References

Tag 059X; the comments also cite Tags 0598, 058E, 058G, 059A, 059C, 059E, 059F, 059M, 059R, 059W, 059Y, 059Z and 0GVD.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059X](https://stacks.math.columbia.edu/tag/059X) | `Module.Flat.projective_of_isMittagLeffler_of_countablyGenerated` | Mittag-Leffler is `IsMittagLeffler` (059F) and countable generation is `Module.CountablyGenerated` (from Tag 0GVD), both cited by name; the companion statements write them out inline, `isMittagLeffler_def_iff` identifying the two forms. Test data in the universe of `M`, whence `Small.{v} R`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/MittagLeffler/Projective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
