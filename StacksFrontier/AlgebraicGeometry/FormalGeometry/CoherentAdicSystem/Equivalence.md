# The ideal of an affine scheme on global sections

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicSystem.Equivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For affine X and an ideal I of Γ(X,𝒪_X), `Stacks.Coherent.ofIdealTop_ideal_top` identifies the ideal of global sections of `Scheme.IdealSheafData.ofIdealTop I` with I. The construction takes the image under restriction from the whole scheme to the chosen affine open; at the whole scheme that restriction is the identity. The equivalence of coherent adic systems with finite modules over the completion, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/Equivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 1 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
