# Relative pseudo-coherence in a tower of algebras

Module `StacksFrontier.Homology.PseudoCoherent.Relative.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a compatible tower R → A → B of commutative rings with both steps finite type, suppose the regular A-module is relatively pseudo-coherent over R. `relativelyPseudoCoherent_iff_of_comp` then identifies relative m-pseudo-coherence over A and over R for any derived B-module, and identifies the full properties as well. The ring and module universes coincide.

Choose polynomial presentations over R for A and over A for B, and adjoin the variables of the second presentation to the first polynomial ring P. Flat scalar extension along P → P[y] makes A[y] pseudo-coherent over P[y]. Restriction of scalars along P[y] → A[y] preserves and reflects the cutoffs, and independence of presentation converts this to relative pseudo-coherence over the two bases. The full hypothesis on A is used even for a conclusion at one cutoff m. The file also defines `extendScalarsAlgebraMapObjIso`, the isomorphism of the extension of scalars of an R-module M along R → S with S ⊗[R] M.

Reference: Stacks Tag [067D](https://stacks.math.columbia.edu/tag/067D).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [067D](https://stacks.math.columbia.edu/tag/067D) | `relativelyPseudoCoherent_iff_of_comp` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.14 | `relativelyPseudoCoherent_iff_of_comp` | (ii), affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Relative/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
