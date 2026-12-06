# Principal localization of a global complete intersection

Module `StacksFrontier.RingTheory.CompleteIntersection.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a `k`-algebra `S` over a field presented by `n` variables and `c` relations, `gci_localization_presentation` presents `S_g` by `n + 1` variables and `c + 1` relations, adding an inverse variable `T` and the relation `T·g' − 1` for a lift `g'` of `g`. For a finite-type such `S` with `S_g` nonzero, `gci_localization_dim_ge` gives `dim S_g ≥ n − c`, with truncated natural subtraction. The proof chooses, in the Jacobson polynomial ring, a maximal ideal containing the relations and avoiding `g'` (`jacobson_exists_maximal_avoiding`); its height is `n` (`mvpoly_maximal_height`), and Krull's height bound applied to the `c` relations gives the lower bound. The inclusion of the prime spectrum of `S_g` in that of `S` gives the matching upper bound when `dim S = n − c` (`gci_localization_dim`).

`isGlobalCompleteIntersection_localization`: if `S` is a global complete intersection over `k`, so is `S_g` (Stacks 00SA (1)); it combines the presentation and dimension results, the zero ring being a global complete intersection by definition. No finite-type hypothesis is needed, since a global complete intersection is of finite type (`IsGlobalCompleteIntersection.finiteType`). `gci_transport` and `lci_transport` transport the two predicates along `k`-algebra isomorphisms.

The module docstring also announces the corresponding result for local complete intersections and a covering criterion; neither is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.5.3 | `mvpoly_maximal_height` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CompleteIntersection/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `isLocalCompleteIntersection_localization`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
