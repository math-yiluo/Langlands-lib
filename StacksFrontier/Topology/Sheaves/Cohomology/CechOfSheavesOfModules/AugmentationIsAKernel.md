# Čech cohomology of a sheaf of modules in degree zero

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.AugmentationIsAKernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X, I a sheaf of R-modules and (U_i)_{i∈ι} a family of opens with union an open V (`hU`), where `UnivLE.{uI, uM}` holds. The file proves that 0 → Γ(V, I) → Č⁰ → Č¹ is an exact sequence of R(V)-modules: the sheaf condition for the cover, which the module docstring places as the degree-zero clause of Tag 01EP, citing also Tag 01FG.

Sections over V are taken where the Čech complex takes them: in `sectionsPresheaf V I` at the terminal object `Over.mk (𝟙 V)` of the slice. `secV` and its inverse `secVInv`, both the identity, read them as sections of `abSections I` over V (`secV_injective`, `secV_secVInv`).

## The augmentation

`cechAugmentation` is the R(V)-linear map from these sections to the degree-zero term of the Čech complex, given on each factor by restriction. By `cechAugmentation_comp_π`, `rawcomp_cechAugmentation` and `mcomp_cechAugmentation`, the image of a section t has at a tuple x of length one the component t restricted to `inter U x`. `md_cechAugmentation`, `cechAugmentation_comp_d`: its composite with the first differential is zero.

- `injective_cechAugmentation`: a section over V is determined by its restrictions to the U_i, so the augmentation is injective; hence the instance `mono_cechAugmentation`.
- `exists_cechAugmentation_eq` (EGA III 1.2.4, partial): every degree-zero cochain s with md s = 0 is the augmentation of a section over V. Its components on the U_i agree on overlaps and are glued.
- `augmentedShortComplex` is Γ(V, I) → Č⁰ → Č¹, and `exact_augmentedShortComplex` proves it exact.

The proofs apply `Basis.eq_of_res_eq` and `Basis.exists_res_eq_of_compatible` to `abSheaf I`. `eq_const_of_fin_one`, `inter_single`, `le_covered` and `inter_le_covered'` handle tuples of length one.

The module docstring also announces the augmentation as a kernel of the first differential and the resulting identification of degree-zero Čech cohomology with Γ(V, I); these are not in this file.

## Naturality and change of scalars

- `cech_map_comp_π`: for a family W and a morphism φ : P ⟶ Q of presheaves with values in a preadditive category with products, the induced map on the degree-n Čech term is, at the factor of x, φ at `inter W x`.
- `sectionsTerminalFunctor V` sends I to its sections at the terminal object of the slice; `sectionsPresheafMap` is `sectionsPresheafFunctor V` on morphisms.
- `cechAugmentationNatTrans` is the augmentation as a natural transformation from `sectionsTerminalFunctor V` to the degree-zero term of `cechComplexFunctorOfCover V U hU`; its docstring names this as what Tag 0133 needs.
- `over_map_terminal_hom_eq_id`: the ring map R(V) → R(V) induced by the unique endomorphism of the terminal object is the identity. So `sectionsTerminalFunctorIso`, built from `ModuleCat.restrictScalarsId'App`, is a natural isomorphism from `sectionsTerminalFunctor V` to `SheafOfModules.evaluation R (op V)`, which its docstring says Tag 01ES needs.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.2.4 | `exists_cechAugmentation_eq` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/AugmentationIsAKernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 27 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CechSheaf.augmentedKernelFork`, `Stacks.Cohomology.CechSheaf.homologyZeroIso`, `Stacks.Cohomology.CechSheaf.isIso_kernelLift_cechAugmentation`, `Stacks.Cohomology.CechSheaf.isLimit_augmentedKernelFork`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
