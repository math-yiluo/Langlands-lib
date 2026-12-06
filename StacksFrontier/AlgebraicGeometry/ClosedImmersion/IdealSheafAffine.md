# The ideal sheaf of `Spec (R ⧸ I) ⟶ Spec R`

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal I of a commutative ring R and the closed immersion i : Spec(R/I) ⟶ Spec R, `exists_tilde_iso_kernel_quotUnitHom` identifies the sheaf I^~ associated to I with the kernel of the structure-sheaf map `quotUnitHom I` : 𝒪_{Spec R} ⟶ i_*𝒪_{Spec(R/I)}, as sheaves of 𝒪_{Spec R}-modules. The isomorphism commutes with the inclusions into 𝒪_{Spec R}.

`mono_tilde_map` (the ~ construction takes injective maps of modules to monomorphisms) follows from injectivity on basic opens, by localization, and the sheaf condition. The exact sequence I ⟶ R ⟶ R/I stays exact after applying ~ (`exact_map_kerShortComplex_mkQ`). The structure map kills the image of I^~ (`tilde_subtype_comp_quotUnitHom`), so it factors through a map (R/I)^~ ⟶ i_*𝒪_{Spec(R/I)}; this map is bijective on global sections and both sheaves are localizing in the sense of Mathlib, so it is an isomorphism. Exactness and injectivity of I^~ ⟶ R^~ then give the kernel.

The module docstring also lists the kernel statement for an arbitrary surjection of modules and its case R ⟶ R/I; neither is in the file.

## References

Tag 01IN (the affine case).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersion/IdealSheafAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 18 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.ClosedImmersion.IdealSheafAffine.exists_tilde_iso_kernel`, `Stacks.ClosedImmersion.IdealSheafAffine.exists_tilde_iso_kernel_mkQ`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
