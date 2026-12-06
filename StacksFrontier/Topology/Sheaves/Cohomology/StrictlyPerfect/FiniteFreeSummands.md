# Strictly perfect complexes of modules on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfect.FiniteFreeSummands`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space in `RingedSpace.{u, v}`, with rings in universe u and the underlying space in universe v; sections of modules live in a third universe w, and the three are independent.

## Main definitions

- `structureSheafOfRings X` is 𝒪_X as a sheaf of (not necessarily commutative) rings. Its sheaf condition is checked after forgetting to types, using `ringForget_reflectsLimits`: the forgetful functor from rings to types reflects the limits that exist, for shapes of any size. This avoids the constraint v ≤ u. `groupForget_reflectsLimitsOfSize` and `groupForget_reflectsLimits` do the same for abelian groups.
- `OXMod X` is the category of 𝒪_X-modules with sections in universe w; it has finite and binary biproducts.
- `structureModule X` is 𝒪_X as a module over itself and `finiteFree X n` is 𝒪_X^{⊕n}, the n-fold biproduct; both have sections in universe u.
- `moduleULift` raises the section universe through `ULift`; it is additive and fully faithful (`moduleULiftFullyFaithful`).
- `IsDirectSummandOfFiniteFree E` holds when, for some n, E is a retract of 𝒪_X^{⊕n} after both are lifted to their common section universe.
- `IsStrictlyPerfect E`, for a ℤ-indexed complex E of 𝒪_X-modules: only finitely many terms are nonzero and every term is a direct summand of a finite free module.

## Main results

- `isDirectSummandOfFiniteFree_iff_retract`: when w = u, the condition is the plain existence of a retraction onto E from some 𝒪_X^{⊕n}.
- `isDirectSummandOfFiniteFree_of_iso` and `isDirectSummandOfFiniteFree_biprod`: the condition is invariant under isomorphism and stable under binary biproducts, the latter through `finiteFreeBiprodIso` : 𝒪_X^{⊕a} ⊞ 𝒪_X^{⊕b} ≅ 𝒪_X^{⊕(a+b)}.
- `isStrictlyPerfect_mappingCone` (Tag 08C5): for a morphism f : K → L of strictly perfect complexes (with `[HasHomotopyCofiber f]`), the mapping cone, with terms Lⁱ ⊞ Kⁱ⁺¹, is strictly perfect.

The table gives SGA 6 places for `finiteFree`, `IsDirectSummandOfFiniteFree` and `IsStrictlyPerfect`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08C5](https://stacks.math.columbia.edu/tag/08C5) | `isStrictlyPerfect_mappingCone` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 II 2.0 | `finiteFree` | partial |
| SGA | 6 X 6.1 | `finiteFree` | special case |
| SGA | 6 I 4.8 | `IsDirectSummandOfFiniteFree` | partial |
| SGA | 6 I 7.1.1 | `IsDirectSummandOfFiniteFree` |  |
| SGA | 6 I 2.1 | `IsStrictlyPerfect` | special case |
| SGA | 6 I 7.1.1 | `IsStrictlyPerfect` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfect/FiniteFreeSummands.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
