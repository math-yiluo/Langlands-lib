# Cokernels of finite-type maps into finitely presented sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationCokernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On the site of opens of a topological space with a sheaf of rings `R`, let `φ : G ⟶ F` be a map of sheaves of `R`-modules, with `G` of finite type and `F` of finite presentation. `Stacks.SheafOfModules.isFinitePresentation_cokernel` proves that `cokernel φ` is of finite presentation, and is also registered as an instance.

Restrict to opens where `F` has a finite presentation and refine to opens with finitely many generating sections of `G`. Combine the images of these sections with the generators of `F` to obtain an epimorphism from a finite free sheaf onto `F`; its kernel is of finite type. Project that kernel to the summand of the original generators of `F`. The cokernel of this projection is isomorphic to the restriction of `cokernel φ`, by a private abelian-category lemma (`cokernel_kernel_projection_iso`) and the generating epimorphism onto `G`. A cokernel of a map from a finite-type sheaf to a finite free sheaf is locally presented using generators of the source as relations, and finite presentation is glued along the covers.

No finite-presentation hypothesis on the source or commutativity hypothesis on `R` is required. The main statement is for opens of a space, not arbitrary sites, and the space, the ring sheaf and the modules live in a single universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0H96](https://stacks.math.columbia.edu/tag/0H96) | `isFinitePresentation_cokernel` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FinitePresentationCokernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
