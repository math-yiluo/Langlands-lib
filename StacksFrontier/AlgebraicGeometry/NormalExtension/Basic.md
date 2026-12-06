# Extending rational functions regular in codimension one

Module `StacksFrontier.AlgebraicGeometry.NormalExtension.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian integrally closed domain `R` with fraction field `K`, `IsIntegrallyClosed.exists_algebraMap_eq_of_forall_mem_localization` says that an element of `K` lying in the localization `R_𝔭` at every height-one prime `𝔭` comes from `R` (item (2) of Tag 031T). The proof uses the description of `R` as the intersection of these localizations inside `K`.

On an integral locally Noetherian scheme `X`, `IsAffineOpen.exists_germ_eq_of_forall_coheight_eq_one` applies this to an affine open `U` containing the generic point, with integrally closed ring of sections: a rational function coming from every codimension-one stalk at points of `U` is the generic germ of a section on `U`. The stalks at points of `U` are the corresponding localizations of `Γ(X, U)`. At a codimension-one point whose stalk is assumed to be a discrete valuation ring, `exists_algebraMap_eq_of_zero_le_ord` gives such stalk membership for a nonzero rational function of nonnegative order, by the discrete valuation criterion.

The global extension theorem and the discrete valuation property of codimension-one stalks, announced in the module docstring, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NormalExtension/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_germ_top_eq_of_forall_coheight_eq_one`, `AlgebraicGeometry.exists_germ_top_eq_of_forall_zero_le_ord`, `AlgebraicGeometry.exists_isAffineOpen_mem`, `AlgebraicGeometry.genericPoint_mem_of_nonempty`, `AlgebraicGeometry.isDiscreteValuationRing_stalk`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
