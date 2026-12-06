# Restriction of functions under the open-subscheme section identification

Module `StacksFrontier.AlgebraicGeometry.RationalFunctions.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For opens U contained in V of a scheme, `homOfLE_appTop_topIso_inv` identifies restriction of functions on the ambient scheme from V to U with the induced map on global sections of the two open subschemes. The identifications use the isomorphisms between sections on the ambient open and global sections of the open subscheme. The proof reduces to the fact that two composites of restriction maps with the same source and target agree. The module docstring announces rational functions and their representation by sections on dense opens; those are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RationalFunctions/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 2 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
