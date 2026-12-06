# Sectionwise kernels of morphisms of module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedModuleAbelian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site and `g : X ⟶ Y` a morphism of sheaves of `R`-modules. The submodule `SheafOfModules.kerSubmodule g` has sections `ker(g_U)` over `U`. Naturality makes restrictions preserve these kernels, and separatedness of `Y` ensures that any section of `X` whose restrictions locally belong to the kernel already belongs to it.

The sheaf `SheafOfModules.kerObj g` is this subsheaf with sectionwise inclusion `kerIota g`, a monomorphism annihilated by `g`. A map `h : Z ⟶ X` killed by `g` factors through `kerLift h` by restricting the codomain of each component to the kernel; monicity gives uniqueness. The construction `SheafOfModules.kerIsLimit` records the kernel universal property.

The function `Stacks.restr` is the restriction map of a presheaf of modules, with target M(V) rather than its restriction of scalars; `restr_app` gives compatibility with a morphism of module presheaves, `restr_sections` with global sections, and the lemmas in `SheafOfModules` give the identity, composition, additivity and semilinearity rules. The kernel result is for ungraded module sheaves and needs no sheafification hypothesis. The graded abelian structure and colimit claims in the module docstring are not stated here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedModuleAbelian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 161 declarations of the source file 17 are kept. The 144 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
