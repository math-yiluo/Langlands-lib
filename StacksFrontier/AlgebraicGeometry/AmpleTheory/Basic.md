# Bases of nonvanishing opens and ampleness

Module `StacksFrontier.AlgebraicGeometry.AmpleTheory.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module `L` on a scheme `X`, `Stacks.AmpleTheory.powNonvanishingOpen` is the nonvanishing open `X_s` of a global section `s` of `L^(⊗n)`; its underlying set is the nonvanishing locus of `s` (`coe_powNonvanishingOpen`). `IsBasisNonvanishing` asks for every neighbourhood to contain such an open through its point, with `n ≥ 1`. `IsBasisAffineNonvanishing` requires the open to be affine; `affineNonvanishingOpens` is the corresponding family, and `isBasis_affineNonvanishingOpens_iff` identifies the condition with the usual basis property.

`isAmple_iff_forall_affine_nonvanishingOpen` says that `L` is ample if and only if `X` is quasi-compact and every point lies in an affine `X_s` with `n ≥ 1`; `IsAmple.exists_affine_nonvanishingOpen` is the pointwise forward direction. In particular, an affine nonvanishing basis gives ampleness when `X` is quasi-compact (`isAmple_of_isBasisAffineNonvanishing`). To promote a nonvanishing basis to an affine one, `isBasisAffineNonvanishing_of_isBasisNonvanishing` assumes `IsAffineOfLeAffine`, that any such open inside an affine open is itself affine. The proof refines first to an affine neighbourhood and then chooses an `X_s` inside it.

The module docstring also announces the family of all nonvanishing opens, lemmas on affine opens on which an invertible module is trivial, the converse from ampleness to the basis conditions for modules with nowhere-vanishing global bases, and the case of the structure sheaf; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleTheory/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 11 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
