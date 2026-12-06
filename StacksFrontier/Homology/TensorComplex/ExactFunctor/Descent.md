# Descent of tensor functors to the homotopy category

Module `StacksFrontier.Homology.TensorComplex.ExactFunctor.Descent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a preadditive monoidal category C with tensor additive in both variables, the file constructs functors that tensor with a fixed cochain complex G and totalize. The ambient setup includes a zero object, binary biproducts, and the totalization hypothesis `HasMapBifunctor` for every pair of integer-indexed cochain complexes.

- `TleftCochain G` sends F to Tot(G ⊗ F), and `TrightCochain G` sends F to Tot(F ⊗ G). Both are additive.
- `PreservesHomotopyRel` says that homotopic cochain maps have homotopic images. The theorems `TleftCochain_preservesHomotopyRel` and `TrightCochain_preservesHomotopyRel` establish it for the two tensor functors.
- `descendF` lifts any such homotopy-preserving functor to the homotopy category, and `descendF_comp_quotient` proves strict agreement with the cochain-level functor after composing with the quotient. The specializations are `Tleft` and `Tright`.
- `TleftCommShift` and `TrightCommShift` give coherent comparisons between tensoring a shifted input and shifting the total tensor product. They descend Mathlib's cochain-level shift comparisons through the quotient.

The homotopy is constructed on each summand of the total complex. In bidegree (p, q), tensoring a homotopy on the second factor uses the sign (−1)ᵖ, and tensoring one on the first factor uses sign +1. The generic descent takes homotopy preservation as an argument, supplied by the two proofs in the tensor cases.

The SGA references for tensoring and descent are SGA 4, XVII, 7.3.3, SGA 7, VII, 3.6, and SGA 4½, Etat_0, 1.3.3. The shift comparison is [Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 7.3.3 | `TleftCochain` | special case |
| SGA | 7 VII 3.6 | `TleftCochain` | more general |
| SGA | 4 XVII 7.3.3 | `TrightCochain` | special case |
| SGA | 4½ Etat_0 1.3.3 | `TleftCochain_preservesHomotopyRel` | P*(Z, special case |
| SGA | 4 XVII 7.3.3 | `Tright` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TensorComplex/ExactFunctor/Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
