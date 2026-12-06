# Mittag-Leffler inverse systems and surjectivity of limits

Module `StacksFrontier.Algebra.MittagLeffler.InverseSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DirInvSystem A` bundles transition maps `φ : A j → A i` for `i ≤ j` in a preorder `I`, with the identity and composition laws `φ_self` and `φ_comp`. Its `limit` is the set of compatible families. `IsMittagLeffler` says that for each `i` some `j ≥ i` has `range φₖᵢ = range φⱼᵢ` for all `k ≥ j`, and `Stable x` says that `x : A i` lies in every image `range φⱼᵢ`. Images shrink as `j` grows (`range_mono`); `stab` chooses a stabilizing index (`le_stab`, `stab_spec`). For directed `I` the stable subset is the image from a stabilizing index (`stable_eq_range`, `stable_eq_range_stab`), it is nonempty when every `A i` is (`stable_nonempty`), and the transition maps between stable subsets are surjective (`stable_surjective`).

## Existence of compatible families

`DirInvSystem.nonempty_limit_of_isMittagLeffler`: for `I` countable, nonempty and directed, a Mittag-Leffler system of nonempty sets has a compatible family. `exists_monotone_cofinal_nat` gives a monotone cofinal sequence `ℕ → I`; `nonempty_limit_of_monotone_cofinal` lifts successively along the surjective maps between stable subsets and uses cofinality to define the family on all of `I`. `exists_section_of_ML` states the result for unbundled transition maps.

## Inverse limits of abelian groups

`addInvLimit A φ` is the subgroup of compatible families in `∀ i, A i`, with projections `addInvLimit.proj` and, for a morphism of systems (`IsInverseSystemMorphism`), the induced map `addInvLimit.map` (`addInvLimit.map_coe`). `IsMittagLefflerSystem A φ` is the stabilization condition for the additive transition maps, and `IsExactSeq f g` says that `f` and `g` are morphisms of systems and every `0 → A i → B i → C i → 0` is exact. For three systems on the same countable, nonempty, directed `I`, with `InverseSystem` laws for the three transition maps as explicit hypotheses (only that of `B` is used), `invLimit_map_surjective` proves that the map on limits induced by `g` is surjective when `IsExactSeq f g` holds and `A` is Mittag-Leffler. `invLimit_map_surjective_aux` takes the hypotheses separately and needs no injectivity of the `f i`: only that `f` and `g` are morphisms, the `g i` are surjective and `range f_i = ker g_i`.

For `c` in the limit of `C`, the fibres `g_i⁻¹(c i)` are nonempty, and their images stabilize because two lifts differ by an element of the image of `A i` (`exists_fiber_lift_of_range_eq`). `exists_section_of_ML` then gives a compatible family of preimages (`mittagLeffler_section`).

The module docstrings also announce the condition for inverse systems of sets and of modules in the namespace `MittagLeffler`, and the injectivity and middle exactness on limits; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0597](https://stacks.math.columbia.edu/tag/0597) | `DirInvSystem.nonempty_limit_of_isMittagLeffler` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 8.1.9 | `DirInvSystem` | special case |
| EGA | 0 8.1.9 | `DirInvSystem.limit` | partial |
| EGA | 0 13.1.2 | `DirInvSystem.IsMittagLeffler` |  |
| EGA | 0 13.1.3 | `DirInvSystem.IsMittagLeffler` |  |
| EGA | III 4.1.7 | `DirInvSystem.IsMittagLeffler` |  |
| SGA | 4½ Rapport 4.11 | `DirInvSystem.IsMittagLeffler` |  |
| EGA | 0 13.1.3 | `Stable` |  |
| EGA | 0 13.1.2 | `stable_eq_range` | special case |
| EGA | 0 13.1.3 | `stable_eq_range` | partial |
| EGA | 0 13.1.2 | `stable_eq_range_stab` | special case |
| EGA | 0 13.1.3 | `stable_eq_range_stab` | under (ML) |
| EGA | 0 13.1.2 | `stable_surjective` | special case |
| EGA | 0 13.1.3 | `stable_surjective` | under (ML) |
| EGA | 0 13.4.2 | `stable_surjective` | partial |
| SGA | 4 I App.Lemma3 | `DirInvSystem.nonempty_limit_of_isMittagLeffler` | more general |
| EGA | 0 13.1.1 | `addInvLimit` |  |
| EGA | 0 13.1.1 | `addInvLimit.map` |  |
| EGA | 0 13.1.2 | `IsMittagLefflerSystem` |  |
| EGA | III 4.1.7 | `IsMittagLefflerSystem` |  |
| SGA | 4½ Rapport 4.11 | `IsMittagLefflerSystem` |  |
| SGA | 4 I App.Lemma3 | `exists_section_of_ML` | more general |
| EGA | 0 13.2.2 | `mittagLeffler_section` | partial |
| EGA | III 4.1.7.21 | `invLimit_map_surjective_aux` | partial |
| EGA | 0 13.2.2 | `invLimit_map_surjective` | partial |
| EGA | III 4.1.7.21 | `invLimit_map_surjective` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/MittagLeffler/InverseSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 39 are kept. The 10 left out are not needed by the results for which the extract is made: `DirInvSystem.Stable.map`, `MittagLeffler.IsMittagLefflerModule`, `MittagLeffler.IsMittagLefflerSet`, `MittagLeffler.isMittagLefflerModule_iff`, `addInvLimit.map_injective`, `addInvLimit.mem_iff`, `addInvLimit.range_map_eq_ker_map`, `cofinal_monotone_seq`, `invLimit_exact`, `section_of_surjective_invsystem`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 25 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 16 others belong to declarations left out.
