# Lifting an étale algebra across a surjective base map

Module `StacksFrontier.RingTheory.Etale.Lifting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An étale algebra over the target of a surjective ring map can be obtained by reduction from an étale algebra over its source. This file proves existence by lifting a presentation with invertible Jacobian.

## Main results

- `etale_lift_along_surjection` takes a surjective structure map A′ → A, an étale A-algebra B and the compatible A′-algebra structure on B. It gives an étale A′-algebra C and a surjective A′-algebra map C → B whose kernel is IC, where I is the kernel of A′ → A.
- `etale_lift_presentation` lifts a submersive presentation of an R/I-algebra with finitely many generators and relations to a presentation over R with one extra generator and relation and with unit Jacobian. `etale_lift_construction` starts with relative dimension zero and gives a submersive presentation of relative dimension zero. Both identify the reduction of the presented algebra with the original algebra.
- `tensorQuotientAlgEquiv` gives the canonical R/I-algebra isomorphism from `(R/I) ⊗[R] S` to S/IS for any R-algebra S.

The construction uses the characterization of étale algebras as standard smooth of relative dimension zero. It lifts the relations coefficientwise and inverts the lifted Jacobian Δ by adding the equation tΔ = 1. After reduction Δ is already a unit, so localization recovers the original algebra; the two steps are `etale_lift_jacobian_isUnit` and `etale_lift_baseChange_iso`.

## Scope

The kernel I is arbitrary. A′, A and B may live in independent universes, and C is constructed in the universe of A′. In `etale_lift_presentation` and `etale_lift_construction` the finite index types of generators and relations lie in universe zero. The proof works over the literal quotient A′/I, then transports along its canonical isomorphism with A.

## References

Tag 04D1 and Tag 00U9. EGA IV 18.1.1 (special case).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04D1](https://stacks.math.columbia.edu/tag/04D1) | `etale_lift_along_surjection` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 18.1.1 | `etale_lift_presentation` | special case |
| EGA | IV 18.1.1 | `etale_lift_construction` | special case |
| EGA | IV 18.1.1 | `etale_lift_along_surjection` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Etale/Lifting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
