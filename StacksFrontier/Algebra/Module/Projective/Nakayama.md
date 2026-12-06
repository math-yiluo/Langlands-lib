# Lifting isomorphisms of finite projective modules

Module `StacksFrontier.Algebra.Module.Projective.Nakayama`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be an ideal of a commutative ring R such that every 1 + x with x in I is a unit. `inducedQuot` sends a linear map to its map modulo I. By `jacobson_aux` the ideal lies in the Jacobson radical; `surj_aux` uses Nakayama to lift surjectivity when the target is finite. For finite projective modules P, P′, `lift_iso_of_quot_iso` upgrades a map inducing a bijection modulo I to a bijection. A projective lift splits the surjection, and its section is surjective by Nakayama since it reduces to the inverse. `quot_iso_lift` lifts a supplied quotient isomorphism to a map by projectivity and then applies this criterion.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BC6](https://stacks.math.columbia.edu/tag/0BC6) | `lift_iso_of_quot_iso` | (1) |
| [0BC6](https://stacks.math.columbia.edu/tag/0BC6) | `quot_iso_lift` | (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 7.1.14 | `surj_aux` | sufficiency |
| EGA | IV 2.5.8.8 | `surj_aux` | partial |
| SGA | 3 V 4.1.3 | `surj_aux` | more general |
| SGA | 3 VIIB 0.3.4 | `surj_aux` | Corollary (i) of 0.3.4 |
| SGA | 3 VIIB 0.3.7 | `surj_aux` | Nakayama step |
| SGA | 4 XIII 1.5 | `surj_aux` | special case |
| EGA | 0 19.1.10 | `lift_iso_of_quot_iso` | special case |
| SGA | 3 VIIB 0.3.4 | `lift_iso_of_quot_iso` | Corollary (ii) of 0.3.4 |
| SGA | 5 XV 3.Lemma3 | `quot_iso_lift` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/Projective/Nakayama.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 9 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
