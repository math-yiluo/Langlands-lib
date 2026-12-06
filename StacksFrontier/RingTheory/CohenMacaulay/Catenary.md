# Universal catenarity from a Cohen–Macaulay module

Module `StacksFrontier.RingTheory.CohenMacaulay.Catenary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ`: if R is a Noetherian commutative ring and M a finite R-module with `hM : Module.IsCohenMacaulay R M` and `hsupp : Module.support R M = Set.univ`, then `Ring.IsUniversallyCatenary R`, that is, every finite-type R-algebra (in the universe of R) is catenary. The argument first controls saturated chains of primes using the dimensions of the module at localizations. The local Cohen–Macaulay dimension relation and full support make the length of such a chain from 𝔭 to 𝔮 equal to height 𝔮 − height 𝔭, so it depends only on its endpoints (the private lemma `isCatenary_of_isCohenMacaulay`).

Polynomial base change preserves Cohen–Macaulayness and full support of the module. The resulting catenarity of each finite-variable polynomial algebra passes to its quotients, hence to all finite-type algebras. Taking the module to be the ring itself, where the support condition is automatic, gives the Cohen–Macaulay ring case.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00NM](https://stacks.math.columbia.edu/tag/00NM) | `Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ` | The source's `M` Cohen-Macaulay with `Supp(M) = Spec(R)` is `Module.IsCohenMacaulay R M` (Definition 0AAH) together with `Module.support R M = Set.univ`, the spelling of the companion Tag 0AAE; the Noetherian and finiteness hypotheses, which the source keeps inside Definitions 00N3 and 0AAH, are assumed explicitly; and the first sentence of the tag is the case `M = R`, where the support condition holds for every ring. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.5.12 | `isCatenary_of_isCohenMacaulay` | partial |
| EGA | 0 16.5.12 | `Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ` | local CM ring case |
| EGA | IV 6.3.7 | `Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ` | CM ring itself |
| EGA | IV 7.2.7 | `Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ` | universally catenary |
| SGA | 6 X 1.5 | `Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ` | Affine ambient case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CohenMacaulay/Catenary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
