# Normality ascends along flat maps with normal fibres

Module `StacksFrontier.RingTheory.Flat.NormalFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file proves ascent of normality for a flat map of Noetherian rings whose fibre rings are normal. The proof uses Serre's conditions on the base and fibres.

For a flat map R → S of commutative Noetherian rings, `isNormalRing_of_flat_of_isNormalRing_fiber` proves that S is normal if R is normal and every fibre κ(p) ⊗ᵣ S is normal, with p running over the primes of R. The same statement appears as `Stacks.Flatness.NormalFibreAscent.solution`. In that namespace, `isNoetherianRing_fiber` obtains Noetherianity of each fibre from S, and `nonempty_ringEquiv_localization_fiber` identifies the fibre localized at a prime over q with the quotient of S localized at q by the extension of p.

Serre's criterion reduces the proof to ascent of (R₁) and (S₂). The former is the case k = 1 of the private `isRegularLocalRing_atPrime_of_flat_of_fiber`. Going down gives height additivity and bounds the base and fibre heights by the height of q. Regularity ascends from the regular localized base and regular closed fibre along the flat local map. The depth bound for (S₂) comes from `min_le_depth_atPrime_of_flat`.

The library's `IsNormalRing` means that each prime localization is an integrally closed domain. The hypothesis `hfibre` asks for normality of `Ideal.Fiber p S` over the given residue field κ(p), so only the original fibre rings are tested.

The ascent is Tag 0C22. Tag 00GV gives the normality predicate, Tag 031S gives Serre's criterion, and Tag 033A and Tag 0339 give the (R₁) and (S₂) ascent arguments.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C22](https://stacks.math.columbia.edu/tag/0C22) | `isNormalRing_of_flat_of_isNormalRing_fiber` | The ring map is an `Algebra R S` instance with `Module.Flat R S`, and the fibre ring `S ⊗_R κ(𝔭)` is Mathlib's `Ideal.Fiber 𝔭 S`, as in the companion statements 0C21 and 0339. Normality is the library's `IsNormalRing` (Definition 00GV), definitionally the `IsDomain` plus `IsIntegrallyClosed` condition on `Localization.AtPrime 𝔮` that tags 030C(1), 031S and 033G write out, and the fibre hypothesis is normality, not geometric normality. Mathlib has neither a normal-ring predicate nor this ascent. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 XI 3.11 | `isNormalRing_iff_isRegularLocalRing_and_min_two_le_depth` | more general |
| EGA | IV 6.5.4 | `Stacks.Flatness.NormalFibreAscent.solution` | (ii), special case |
| EGA | IV 6.5.4 | `isNormalRing_of_flat_of_isNormalRing_fiber` | (ii), affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/NormalFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
