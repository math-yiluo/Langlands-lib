# Syntomic algebras

Module `StacksFrontier.RingTheory.Syntomic.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative `R`-algebra `S`, the class `Algebra.Syntomic R S` (Stacks 00SL) requires that `S` is flat over `R` (`Algebra.Syntomic.flat`), of finite presentation over `R` (`Algebra.Syntomic.finitePresentation`), and that every fibre `κ(p) ⊗_R S` at a prime `p` of `R` is a local complete intersection over `κ(p)` in the sense of `IsLocalCompleteIntersection`, Definition 00S9 (`Algebra.Syntomic.isLocalCompleteIntersection_fiber`). The first two fields are filled by instance search when a syntomic algebra is built and are registered as instances. The fibre is Mathlib's `Ideal.Fiber p S`, with the residue field as the left tensor factor so that its `κ(p)`-algebra structure is the canonical one. For a ring homomorphism `f : R →+* S` the notion is `Algebra.Syntomic R S` for `f.toAlgebra`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00SL](https://stacks.math.columbia.edu/tag/00SL) | `Algebra.Syntomic` | Stated for an `R`-algebra `S`, as Mathlib states `Algebra.Smooth`; for a ring map `f : R →+* S` it is `Algebra.Syntomic R S` at `f.toAlgebra`. The fibre ring is Mathlib's `Ideal.Fiber p S = κ(p) ⊗[R] S`, the source's `S ⊗_R κ(p)` with the factors exchanged so that the `κ(p)`-algebra structure is the one Mathlib puts on a tensor product. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 19.3.6 | `Algebra.Syntomic` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Syntomic/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
