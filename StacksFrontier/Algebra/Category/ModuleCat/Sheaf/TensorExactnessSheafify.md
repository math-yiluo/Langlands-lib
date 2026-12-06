# Kernels of surjections onto finitely presented sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExactnessSheafify`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a site (C,J). In `Stacks.SheafOfModules.LocalKernel`, `kernel_isFiniteType_of_epi_from_finiteType` shows that an epimorphism θ : G ⟶ F from a finite-type sheaf of modules to a finitely presented one has finite-type kernel. The instance `kernel_isFiniteType_of_epi_from_finite_free` specializes this to finite free sources via the instance `isFiniteType_free`.

The constructions `presentationOver` and `generatingSectionsOver` restrict presentations and generating sections along arrows, preserving their finiteness. The proof intersects the covering sieves for the two sets of local data. On each member V of the intersection, `isFiniteType_kernel_over` applies the global presentation result on the slice and identifies the restricted kernel with the kernel of the restricted map. The conclusion follows by `isFiniteType_of_coversTop`: `bindLocalGeneratorsData` composes covering families, transporting generators from iterated slices to single slices without changing their index types.

The main instance assumes sheafification of abelian presheaves on the site and all slices and iterated slices, each inverting precisely the locally bijective maps. It assumes colimit preservation for restriction to a slice, to an iterated slice, and along an arrow of C. The finite-free specialization inherits these hypotheses; there is no binary-product or pullback hypothesis on C in the main instance.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01BP](https://stacks.math.columbia.edu/tag/01BP) | `kernel_isFiniteType_of_epi_from_finiteType` | part (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExactnessSheafify.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
