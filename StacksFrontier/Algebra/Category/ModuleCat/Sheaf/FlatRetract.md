# A retract of a flat sheaf of modules is flat

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatRetract`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of commutative rings on a site admitting weak sheafification of abelian groups, with weak equivalences the locally bijective maps. `Stacks.SheafOfModules.FlatRetract.isFlat_of_retract` states that if `i : M ⟶ N` and `r : N ⟶ M` satisfy `i ≫ r = 𝟙 M` and `N` is flat, then `M` is flat; flatness is `AlgebraicGeometry.SheafOfModules.IsFlat`. `Stacks.SheafOfModules.FlatRetract.isFlat_of_iso` (flatness passes from `M` to `N` along `M ≅ N`) follows by taking the inverse and the isomorphism as `i` and `r`.

Right exactness of tensoring leaves preservation of monomorphisms to prove. For a monomorphism `ι : A ⟶ B`, the naturality square for `i` writes `(M ⊗ ι) ≫ (i ⊗ B)` as `(i ⊗ A) ≫ (N ⊗ ι)`, a split monomorphism followed by a monomorphism (`N` is flat), so `M ⊗ ι` is monic. The section universe is independent of the site universes.

The file cites Stacks Project Tags 03EY and 03ER; the statement is the direct-summand companion of the two-out-of-three statements of 03EY.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatRetract.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
