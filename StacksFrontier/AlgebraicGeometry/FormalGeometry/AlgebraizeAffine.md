# Exactness of affine sections for a cokernel

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizeAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : M ⟶ N of quasi-coherent modules on a scheme X, `affine_sections_cokernel_exact` proves exactness of Γ(M,U) → Γ(N,U) → Γ(coker f,U) for each affine open U, the cokernel being taken in the category of 𝒪_X-modules. The proof factors f through its image. Evaluation at U preserves kernels, so a section of N that dies in the cokernel comes from a section of the image, viewed as the kernel of the cokernel projection; the epimorphism from M onto the image, which is quasi-coherent, is surjective on sections over an affine open (`surjective_app_of_epi_of_isAffineOpen`), so that section comes from M.

This is an ingredient for algebraization on affines; the affine algebraization result announced in the module docstring is not proved in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/AlgebraizeAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 67 declarations of the source file 2 are kept. The 65 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
