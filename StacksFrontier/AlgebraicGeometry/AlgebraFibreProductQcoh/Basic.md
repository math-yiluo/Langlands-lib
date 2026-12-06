# Fibre products of quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.AlgebraFibreProductQcoh.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X` and maps `f : M ⟶ P` and `g : N ⟶ P` between quasi-coherent modules on `X`, the instance `isQuasicoherent_fibreProductModules` gives quasi-coherence of their fibre product `M ×_P N`.

In the abelian category of modules the fibre product is the kernel of the map `(f, −g) : M ⊕ N ⟶ P`. The biproduct is quasi-coherent (Stacks Tag 01BF), a kernel of a morphism of quasi-coherent modules is quasi-coherent (`QcohLimits.isQuasicoherent_kernel`), and quasi-coherence is transported along the isomorphism of the kernel with the fibre product. The instance is about modules on an arbitrary scheme; the results on fibre products and direct images of algebra sheaves announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AlgebraFibreProductQcoh/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 1 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
