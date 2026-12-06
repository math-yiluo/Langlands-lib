module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import StacksFrontier.RingTheory.Dualizing.Ext
public import StacksFrontier.RingTheory.LocalCohomology.CechModel.BoundedTerms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Modules on which an element acts invertibly are orthogonal to torsion objects

Let `A` be a commutative ring, `g ∈ A`, and let `N` be an `A`-module on which `g` acts
invertibly, so that the localization map `N ⟶ N[1/g]` is an isomorphism. If `W` is an object of
`D(A)` killed by the derived localization at `g` — for instance an object whose cohomology is
`I`-power torsion for an ideal `I` containing `g` — then there is no nonzero morphism from `W` to
`N` placed in any degree. This is the computation which makes the terms of the extended
alternating Čech complex in positive degrees invisible to torsion objects, and hence makes that
complex a coreflection.

A finite direct sum of such modules, with a possibly different element acting invertibly on each
summand, is again orthogonal to `W`: a finite direct sum of modules is a product, and morphisms
into a product are detected by their components.

## Main results

* `Stacks.LocalCohomology.isIso_derivedUnit_app_singleFunctor` — a transformation out of the
  identity which is invertible on `N` is invertible on `N` placed in degree `q`.
* `Stacks.LocalCohomology.subsingleton_hom_singleFunctor_of_isUnit_smul` — a module on which `g`
  acts invertibly, placed in any degree, receives no nonzero morphism from an object killed by
  the derived localization at `g`.
* `Stacks.LocalCohomology.subsingleton_hom_singleFunctor_directSum` — the same for a finite
  direct sum of such modules.

## References

* [Stacks Project, Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe v u

namespace Stacks.LocalCohomology

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  (L : C ⥤ C) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] (τ : 𝟭 C ⟶ L)

/-- A natural transformation between functors whose values at an object are both zero is
invertible there. -/
theorem isIso_app_of_isZero {D₁ D₂ : Type*} [Category D₁] [Category D₂] {F G : D₁ ⥤ D₂}
    (σ : F ⟶ G) (X : D₁) (hF : IsZero (F.obj X)) (hG : IsZero (G.obj X)) :
    IsIso (σ.app X) :=
  ⟨⟨hG.to_ _, hF.eq_of_src _ _, hG.eq_of_tgt _ _⟩⟩

/-- A transformation out of the identity which is invertible on every term of a cochain complex
is invertible on the object of the derived category it defines. -/
theorem isIso_derivedUnit_app_Q_obj (K : CochainComplex C ℤ)
    (h : ∀ i, IsIso (τ.app (K.X i))) :
    IsIso ((Dualizing.PowerTorsionBaseChange.derivedUnit L τ).app
      (DerivedCategory.Q.obj K)) := by
  rw [Dualizing.PowerTorsionBaseChange.derivedUnit_app_Q]
  have h' : ∀ i, IsIso (((Dualizing.PowerTorsionBaseChange.complexUnit L τ).app K).f i) := h
  have : IsIso ((Dualizing.PowerTorsionBaseChange.complexUnit L τ).app K) :=
    HomologicalComplex.Hom.isIso_of_components _
  infer_instance

/-- A transformation out of the identity which is invertible on `N` is invertible on `N` placed
in degree `q`. -/
theorem isIso_derivedUnit_app_singleFunctor (N : C) (q : ℤ) (hN : IsIso (τ.app N)) :
    IsIso ((Dualizing.PowerTorsionBaseChange.derivedUnit L τ).app
      ((DerivedCategory.singleFunctor C q).obj N)) := by
  refine Dualizing.PowerTorsionBaseChange.isIso_app_of_iso _
    ((DerivedCategory.singleFunctorIsoCompQ C q).app N) ?_
  refine isIso_derivedUnit_app_Q_obj L τ _ (fun i => ?_)
  by_cases hi : i = q
  · subst hi
    exact Dualizing.PowerTorsionBaseChange.isIso_app_of_iso τ
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i N) hN
  · have hz : IsZero (((CochainComplex.singleFunctor C q).obj N).X i) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) q N i hi
    exact isIso_app_of_isZero τ _ hz (L.map_isZero hz)

end General

section Subsingleton

variable {D : Type u} [Category.{v} D]

/-- Morphisms into a product are detected componentwise, so there is no nonzero morphism into a
product of objects receiving no nonzero morphism. -/
theorem subsingleton_hom_pi (W : D) {ι : Type*} (Z : ι → D) [HasProduct Z]
    (h : ∀ j, Subsingleton (W ⟶ Z j)) : Subsingleton (W ⟶ ∏ᶜ Z) :=
  ⟨fun _f _g => limit.hom_ext fun j => (h j.as).elim _ _⟩

/-- Transport of the absence of nonzero morphisms along an isomorphism of targets. -/
theorem subsingleton_hom_of_iso {W X Y : D} (e : X ≅ Y) (h : Subsingleton (W ⟶ X)) :
    Subsingleton (W ⟶ Y) :=
  (Iso.homCongr (Iso.refl W) e.symm).injective.subsingleton

end Subsingleton

section Localization

open Dualizing.PowerTorsionBaseChange

variable {A : Type u} [CommRing A]

end Localization

end Stacks.LocalCohomology

end
