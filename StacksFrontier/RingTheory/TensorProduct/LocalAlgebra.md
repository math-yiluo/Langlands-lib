# A locality criterion for tensor products of local algebras

Module `StacksFrontier.RingTheory.TensorProduct.LocalAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A`, `B` and `C` be commutative local rings, with `A → B` and `A → C` local homomorphisms and `C` integral over `A`. If either residue extension κ(C)/κ(A) or κ(B)/κ(A) is purely inseparable, `isLocalRing_tensorProduct_of_isIntegral` proves that `B ⊗_A C` is local and that both canonical maps `B → B ⊗_A C` and `C → B ⊗_A C` are local.

`tensorField_isPurelyInseparable_unique_prime`: for field extensions L/K and M/K with one of them purely inseparable, `L ⊗_K M` has a unique prime ideal. `existsUnique_isPrime_fibre` deduces that the fibre ring `(B ⊗_A C)∕m_B(B ⊗_A C)` has a unique prime: it is `κ(B) ⊗_{κ(A)} (C∕m_A C)`, and since `C∕m_A C` is local and integral over κ(A), passing to κ(C) is a surjection with nil kernel, which does not change the spectrum. `isLocalRing_of_integral_fibre_unique_prime`: if `B` is local, `D` is integral over `B` and `D∕m_B D` has a unique prime, then `D` is local, because every maximal ideal of `D` lies over `m_B`. Integrality of `B → B ⊗_A C` is base change of integrality; locality of `C → B ⊗_A C` uses that a power of each element of `m_C` lies in `m_A C`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [092Y](https://stacks.math.columbia.edu/tag/092Y) | `isLocalRing_tensorProduct_of_isIntegral` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 22.5.5 | `tensorField_isPurelyInseparable_unique_prime_aux` | locality of K⊗k k′ |
| EGA | 0 22.5.5 | `tensorField_isPurelyInseparable_unique_prime` | locality of K⊗k k′ |
| EGA | IV 4.3.2 | `tensorField_isPurelyInseparable_unique_prime` | special case |
| EGA | IV 4.3.7 | `tensorField_isPurelyInseparable_unique_prime` | Purely inseparable K |
| EGA | 0 22.5.2 | `isLocalRing_of_integral_fibre_unique_prime` | (iii) |
| SGA | 3 V 4.1.2 | `isLocalRing_of_integral_fibre_unique_prime` | locality of A[T]/(F) |
| EGA | 0 22.5.5 | `fibre_unique_prime_core` | locality of K⊗k k′ |
| EGA | 0 22.5.5 | `existsUnique_isPrime_fibre` | partial |
| EGA | 0 22.5.5 | `isLocalRing_tensorProduct_of_isIntegral` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/TensorProduct/LocalAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 9 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
