# The section represented by the unit tensor in an associated sheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafIsos`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed space, `R` a commutative ring, and `α : R → Γ(X,𝒪_X)` a ring homomorphism. `Stacks.AssociatedSheaf.moduleSheafification` is the sheafification functor from module presheaves over the structure presheaf to module sheaves over the structure sheaf. It uses existence of sheafification and the locally bijective description of weak equivalences on the open-cover site.

For an `R`-module `M`, an open `U`, and `m ∈ M`, `Stacks.AssociatedSheaf.tensorUnitSection` is the image of `1 ⊗ m` in the associated sheaf on `U`. It is obtained by applying the unit of the module sheafification adjunction to the tensor in `𝒪_X(U) ⊗[R] M`, with scalars on `𝒪_X(U)` induced by `α` and restriction to `U`. If `X` and `R` are in universe `u` and `M` in universe `v`, the associated sheaf has sections in `max u v`.

Of the definitions and results listed in the module docstring (universe lifts of presheaves and sheaves of modules, the unit of the adjunction on `1 ⊗ m`, the identification of the associated sheaf with a pullback along `π : X → ({*}, R)`), only these two definitions are in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/AssociatedSheafIsos.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 48 declarations of the source file 2 are kept. The 46 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
