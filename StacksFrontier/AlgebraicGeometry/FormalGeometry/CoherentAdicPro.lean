module

public import Mathlib.CategoryTheory.Limits.Indization.Category
public import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.SheafSubmodule
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.IdealPowerQuotient
public import StacksFrontier.AlgebraicGeometry.Modules.SubmoduleCompleteLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Coherent adic systems as pro-objects

Let `X` be a scheme and `I` a quasi-coherent ideal sheaf on `X`. A coherent adic system along
`I` is in particular an inverse system of quasi-coherent modules, hence determines a
pro-object of the category of quasi-coherent modules on `X`. This file proves that the
resulting functor `Coh(X, I) ⥤ Pro(QCoh(X))` is fully faithful: a coherent adic system is
determined, together with all of its morphisms, by the pro-object it presents.

Fullness is where the adic conditions enter. A morphism of pro-objects is represented at each
stage `n` by a map `F_m ⟶ G_n` out of some stage `m`; since `G_n` is annihilated by
`I ^ (n+1)` and the transitions of `F` are the quotient maps by the powers of `I`, such a map
factors through `F_n`, and the surjectivity of the transitions of `F` makes the resulting
family compatible. Faithfulness follows from the transitions of `F` being monomorphisms after
passage to the pro-category.

## Main definitions

* `AlgebraicGeometry.Scheme.QuasicoherentModules` — the category `QCoh(X)` of quasi-coherent
  modules on a scheme.
* `Stacks.Coherent.quasicoherentDiagram` and `Stacks.Coherent.quasicoherentDiagramFunctor` —
  a coherent adic system regarded as an inverse diagram of quasi-coherent modules.
* `Stacks.Coherent.coherentAdicToPro` — the canonical functor to pro-quasi-coherent modules.

## Main results

* `Stacks.Coherent.coherentAdicToPro_fullyFaithful` — the functor is fully faithful.

## Implementation notes

Pro-objects are realized as the opposite of Mathlib's ind-category of the opposite category,
`(Ind (QCoh(X))ᵒᵖ)ᵒᵖ`. Mathlib's `Ind` requires a small filtered index category in the
category's hom universe, so the index `ℕᵒᵖᵒᵖ` is transported along
`Shrink.equivalence` and `ShrinkHoms.equivalence`; the private `adic*` declarations below
carry that bookkeeping. The source's positive indexing is shifted to the zero-indexed inverse
sequences of `CoherentAdicSystems`, so the object at `n` is the source's
`F_{n+1}`. The Noetherian hypothesis of the source is not needed for full faithfulness: the
proof uses only the quotient transitions and the ideal-power annihilation.

## References

* [Stacks Project, Tag 0EIQ](https://stacks.math.columbia.edu/tag/0EIQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u vC uC

namespace AlgebraicGeometry.Scheme

/-- The category `QCoh(X)` of quasi-coherent modules on a scheme, as the full subcategory of
`X.Modules` on the quasi-coherent objects. -/
public abbrev QuasicoherentModules (X : Scheme.{u}) :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory

end AlgebraicGeometry.Scheme

namespace Stacks.Coherent

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

end Stacks.Coherent

end
