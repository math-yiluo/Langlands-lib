# Internal Hom from coproducts, the structure sheaf and free modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SheafInternalHomFirstVariable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of commutative rings on a site `(C,J)`, with weak sheafification for abelian-group presheaves and `J.WEqualsLocallyBijective` for them. Fix a sheaf `H` of `R`-modules. The declarations are in `Stacks.SheafOfModules.InternalHom` and use the first-variable internal Hom of the localized symmetric monoidal structure.

- `ihomCoproductIsoProduct` identifies `Hom_R(∐ Zᵢ,H)` with `∏ Hom_R(Zᵢ,H)` by passing to products in the opposite category and using preservation of products.
- `ihomUnitIso` identifies `Hom_R(R,H)` with `H` by the unit isomorphism, transporting across the identification of the monoidal unit with the structure sheaf.
- `ihomFreeIsoProduct` combines these to give `Hom_R(R^{(ι)},H) ≅ ∏_{ι} H` for a free sheaf on the index type `ι`.

The rings, the module sections and the index types all lie in the single universe `max u v`, where `u` and `v` are the object and morphism universes of `C`; the index types need not be finite. The module docstring also announces left exactness in the first variable (the internal Hom out of a cokernel as a kernel); it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/SheafInternalHomFirstVariable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.InternalHom.ihomCokernelIsoKernel`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
