# Cohomology after applying a left exact functor to acyclic terms

Module `StacksFrontier.Algebra.Homology.DerivedFunctorOfAnAcyclicComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let T be an additive left exact functor between abelian categories, with enough injectives in its source. If K is an ℕ-indexed cochain complex such that all terms and all cohomology objects are T-acyclic, then `isIso_homologyToMapHomology_of_acyclic` proves that Hⁿ(TK) ⟶ T(HⁿK) is an isomorphism for every n. Here T-acyclicity means vanishing of the positive right derived functors on the object, not vanishing of the cohomology of the complex.

The two short exact sequences `shortExact_cycles` and `shortExact_boundaries` present the next boundary as the cokernel of Zⁿ ⟶ Kⁿ and Hⁿ as the cokernel of Bⁿ ⟶ Zⁿ. In degree zero, cycles equal cohomology. Using the two sequences alternately propagates acyclicity to boundaries and cycles and shows that T preserves their needed short exactness.

The general criterion `isIso_homologyToMapHomology_of_isColimit` says the comparison is invertible if the image under T of the projection from cycles to cohomology is a cokernel of the image of the incoming map into cycles. Left exactness identifies T of the cycles with the cycles after applying T. In positive degrees the two short exact sequences give the cokernel condition; in degree zero there is no incoming differential. This proof does not require constructing a spectral sequence.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 1.3.2 | `shortExact_boundaries` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedFunctorOfAnAcyclicComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 18 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.RightDerivedCoEdge.homologyIsoMapHomologyOfAcyclic`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
