# Clearing denominators of quasi-coherent sections

Module `StacksFrontier.AlgebraicGeometry.Modules.QcqsLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let M be quasi-coherent, `f ∈ Γ(U, 𝒪_X)`, and `D(f) ⊆ U` its basic open. If two sections of M over the quasi-compact open U agree on `D(f)`, `exists_pow_smul_eq_of_res_eq_of_isCompact` gives n such that their products by `f^n` already agree on U. The proof applies the affine case `exists_pow_smul_eq_of_res_eq_of_isAffineOpen`, which comes from the localization property of restriction from an affine open to a basic open, on each member of a finite affine cover, and takes one common exponent.

If U is also quasi-separated, `exists_eq_pow_smul_of_isCompact_of_isQuasiSeparated` says that every section x over `D(f)` extends to U after multiplication by a power of `f|_(D(f))`. First extend on each member of a finite affine cover by the affine case `exists_eq_pow_smul_of_isAffineOpen`, and make the exponents uniform. On each pairwise overlap of the cover the differences vanish over its intersection with `D(f)`, and the overlaps are quasi-compact, so a further common power annihilates all differences and the sections glue. Quasi-separatedness is used for this extension, not for eventual equality.

The identification of the sections over `D(f)` with the localization of `Γ(M, U)` away from f, which the module docstring announces as the main result, and the two vanishing statements it also lists are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/QcqsLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 8 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.QcqsLocalization.exists_pow_smul_eq_of_res_basicOpen_eq_of_isCompact`, `Stacks.AlgebraicGeometry.QcqsLocalization.exists_pow_smul_eq_zero_of_res_eq_zero_of_isCompact`, `Stacks.AlgebraicGeometry.QcqsLocalization.isLocalizedModule_restrictₗ_of_qcqs`, `Stacks.AlgebraicGeometry.QcqsLocalization.isUnit_algebraMap_moduleEnd`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
