# Fibre supports of finite modules and their local dimension

Module `StacksFrontier.RingTheory.Support.Fiber`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative R-algebra S and an S-module M, `Module.fiberSupport` is the part of the support of M in Spec S lying over a fixed prime r of R. For a finite M this is the image of the support of its base change to the fibre ring κ(r) ⊗_R S (`Module.image_comap_support_fiber`). The general `Module.support_tensorProduct_eq_preimage_comap` gives the support of a tensor-product base change of a finite module as the inverse image of the original support.

The spectrum of the fibre ring embeds in Spec S, with image the primes over r (`PrimeSpectrum.isEmbedding_comap_algebraMap_fiber`, `PrimeSpectrum.range_comap_algebraMap_fiber`). Restricting that embedding gives `Module.fiberSupportHomeomorph`, which preserves the local dimension at a point (`Module.topologicalKrullDimAt_support_fiber`). The fibre support is quasi-sober because it is homeomorphic to the closed support of a finite module on the fibre spectrum. Isomorphic modules have the same fibre support.

## Integral extensions

For an integral R-algebra map B → A with M finite over both rings, `Module.topologicalKrullDimAt_fiberSupport_eq_of_isIntegral` compares the fibre supports at primes p and q lying over r, with p contracting to q. It requires p to be the unique prime of A over q, and both points to belong to their respective fibre supports. It then gives equality of their topological local Krull dimensions. Contraction is closed on the two fibre-support subspaces, surjects by lying over applied with the annihilator, and does not identify distinct comparable primes by incomparability. The singleton fibre condition permits the local dimension comparison.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 1.2.4 | `isEmbedding_comap_algebraMap_fiber` | φ, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Support/Fiber.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 21 are kept. The 1 left out are not needed by the results for which the extract is made: `Module.mem_fiberSupport_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
