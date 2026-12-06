# Additivity of codimension in catenary spaces

Module `StacksFrontier.Topology.Dimension.CatenaryAdditive`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For comparable irreducible closed sets `Y ⊆ Y′` of a topological space, `exists_chain_length_eq_topCodim` attains the supremum defining `topCodim` when it is finite. The lengths form a nonempty family in the extended naturals; `ENat.iSup_attained_of_ne_top` uses discreteness to give a maximum. A chain attaining the bound is saturated (`isMaximalChain_of_length_eq_topCodim`), since an intermediate irreducible closed set could otherwise be inserted and increase its length. This gives `exists_maximalChain_length_eq_topCodim`.

For `Y ⊆ Y′ ⊆ Y″`, `isMaximalChain_smash` concatenates saturated chains at their common endpoint, preserving saturation and adding lengths. In a catenary space the two finite codimensions are realized by such chains, and the concatenated chain realizes the codimension between the outer endpoints. Hence `topCodim_additive_of_catenary` gives `codim (Y, Y″) = codim (Y, Y′) + codim (Y′, Y″)`.

The module docstring announces that catenarity is equivalent to finiteness and additivity of codimension, and that covering pairs have codimension one; the file holds only the direction from catenarity to additivity.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 14.3.2 | `topCodim_additive_of_catenary` | Direction (a) ⇒ (b) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/CatenaryAdditive.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 8 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
