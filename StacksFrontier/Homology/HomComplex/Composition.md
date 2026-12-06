# Composition of Hom complexes

Module `StacksFrontier.Homology.HomComplex.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For integer-indexed cochain complexes `K`, `L`, `M` of modules over a commutative ring `R`, `compMor` is the morphism of complexes `Tot(Hom•(L, M) ⊗_R Hom•(K, L)) ⟶ Hom•(K, M)`, with `Hom•` the complex `HomComplexR`. On a pure tensor `β ⊗ γ` in the summand of degrees `(p, q)`, `compMor_tmul` computes it as the composite cochain `γ.comp β = β ∘ γ` of degree `p + q`. Its degree-`n` component `compFun` is assembled from the linear maps `cochainCompMap` on the summands of the total complex. The graded Leibniz rule for the Hom differential, with sign `(−1)ᵖ` on the term differentiating `γ`, gives `compFun_comm`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.1.10 | `compFun_comm` | (iii), special case |
| SGA | 4 XVII 1.1.10 | `compMor` | (iii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `composition_morphism_exists`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
