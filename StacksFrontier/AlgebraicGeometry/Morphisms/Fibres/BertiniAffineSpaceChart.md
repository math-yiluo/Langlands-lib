# Global functions on affine space over an affine scheme

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniAffineSpaceChart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine scheme `S` and a type `n` indexing the coordinates, `AlgebraicGeometry.AffineSpace.ΓIso` identifies the ring of global functions `Γ(𝔸(n; S), ⊤)` with the polynomial ring `MvPolynomial n Γ(S, ⊤)`. It sends the `i`-th coordinate function `coord S i` to the variable `X i` (`ΓIso_hom_coord`) and functions pulled back from `S` to constant polynomials (`appTop_comp_ΓIso_hom` and `ΓIso_hom_appTop`). The isomorphism is the composite of the map on global functions of `isoOfIsAffine n S`, which identifies `𝔸(n; S)` with the spectrum of the polynomial ring, and the identification of the global functions of a spectrum with its ring. The index type need not be finite.

The module docstring describes charts of a relative affine space over the affine opens of the base; the file contains none of the definitions and results it lists.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniAffineSpaceChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 4 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
