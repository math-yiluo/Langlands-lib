# Global dimension and regular rings

Module `StacksFrontier.RingTheory.RegularRing.GlobalDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file characterizes Noetherian rings of a prescribed finite global dimension in terms of regularity and Krull dimension. It also relates regularity of a Noetherian local ring to regularity of all its prime localizations.

For a commutative Noetherian ring R and a natural number n, `isRegularRing_tfae` gives four equivalent conditions as a `List.TFAE`.

1. The global dimension of R is n.
2. R is regular and its Krull dimension is n.
3. At each maximal ideal, the localization is regular local of dimension at most n, and the dimension equals n at some maximal ideal.
4. At each prime ideal, the localization is regular local of dimension at most n, and the dimension equals n at some prime ideal.

`IsLocalRing.isRegularRing_tfae` gives another equivalence for a commutative Noetherian local ring R. It equates `IsRegularLocalRing R`, finite global dimension, and `IsRegularRing R`, which says here that every prime localization is regular local.

The proofs use the regular local characterization of finite global dimension and the fact that global dimension can only decrease on localization. Bounds at all maximal localizations give a global bound, and the heights of primes compute the local Krull dimensions, with a maximal ideal attaining the dimension when it is finite.

Global dimension is the supremum of `projectiveDimension` over `ModuleCat.{u} R` in the universe of R, valued in `WithBot ℕ∞`. The first theorem fixes n, and its four conditions are all false for the zero ring, whose dimensions are bottom. A regular Noetherian ring can have infinite dimension. The second theorem uses locality and expresses finite global dimension as the supremum being below top.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00OE](https://stacks.math.columbia.edu/tag/00OE) | `isRegularRing_tfae` | Stated for a fixed `n : ℕ`: the source re-quantifies `n` existentially in items (3) and (4), but "with equality for at least one `𝔪`" pins it, and `exists_congr` on `n` recovers the source's reading. Global dimension is the supremum of the projective dimensions of all `R`-modules, Mathlib having no name for it; "regular" is `IsRegularRing` (Definition 00OD) and dimensions are `ringKrullDim`. See the module docstring. |
| [0AFS](https://stacks.math.columbia.edu/tag/0AFS) | `IsLocalRing.isRegularRing_tfae` | Both sentences of the source as one `List.TFAE`: (1) ↔ (2) is the equivalence of regularity with finiteness of the global dimension, and (1) → (3) is "`R_𝔭` is a regular local ring for all primes `𝔭`", spelled with Mathlib's `IsRegularRing` (Definition 00OD). Global dimension is the supremum of the projective dimensions of all `R`-modules, Mathlib having no name for it, and "finite" is `≠ ⊤`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 17.2.10 | `iSup_projectiveDimension_localization_le` | partial |
| EGA | III 6.5.5 | `iSup_projectiveDimension_le_natCast_iff_isRegularLocalRing` |  |
| EGA | III 6.5.5 | `iSup_projectiveDimension_le_natCast_iff_isRegularRing` | T = Spec R affine |
| EGA | 0 17.2.10 | `iSup_projectiveDimension_localization_le` | partial |
| EGA | 0 17.3.1 | `IsLocalRing.isRegularRing_tfae` | fin. coh. dim ⇔ regular |
| EGA | 0 17.3.1 | `IsLocalRing.isRegularRing_tfae` | fin. coh. dim ⇔ regular |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/RegularRing/GlobalDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
