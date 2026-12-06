# A zero term on later spectral-sequence pages

Module `StacksFrontier.Algebra.Homology.SpectralSequence.Boundedness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a spectral sequence `E` in an abelian category, with any index type and pages from `r₀` on, `SpectralSequence.isZero_page_of_le` says that a zero term at index i on page r ≥ r₀ stays zero at that same index on every page r′ ≥ r. The next page at i is isomorphic to the homology of the page-r short complex with middle term at i; that homology vanishes if the middle term is zero. Induction gives the assertion. The module docstring also announces the regularity and boundedness conditions of Tag 0BDU, their relations (Tag 0BDV), and an infinity page at every bidegree when each total degree has finitely many nonzero terms; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 11.1.6 | `CategoryTheory.SpectralSequence.isZero_page_of_le` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/SpectralSequence/Boundedness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 1 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
