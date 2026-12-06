module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.UniversalProperty
public import StacksFrontier.AlgebraicGeometry.FiniteTypeSubalgebra.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineStability
public import StacksFrontier.AlgebraicGeometry.RelativeSpecEssSurj.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # scratch -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace Stacks.FiniteFactorization

/-- The preimage of a basic open, computed through `Scheme.Hom.appLE` for an open that is
exactly the preimage. -/
theorem preimage_basicOpen_appLE {Y Z : Scheme.{u}} (g : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens}
    (h : V ≤ g ⁻¹ᵁ U) (h' : g ⁻¹ᵁ U ≤ V) (r : Γ(Z, U)) :
    g ⁻¹ᵁ Z.basicOpen r = Y.basicOpen (g.appLE U V h r) := by
  have : IsIso (homOfLE h) := ⟨homOfLE h', Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply, Scheme.basicOpen_res_eq,
    Scheme.preimage_basicOpen]

/-- Surjectivity passes to a composite of ring maps. -/
theorem surjective_comp {R₁ R₂ R₃ : CommRingCat.{u}} {p : R₁ ⟶ R₂} {q : R₂ ⟶ R₃}
    (hp : Function.Surjective p) (hq : Function.Surjective q) :
    Function.Surjective (p ≫ q) := fun z => by
  obtain ⟨y, hy⟩ := hq z
  obtain ⟨x, hx⟩ := hp y
  exact ⟨x, by rw [ConcreteCategory.comp_apply, hx, hy]⟩

/-- Surjectivity of a composite whose second factor is an isomorphism gives surjectivity of the
first factor. -/
theorem surjective_of_comp_isIso {R₁ R₂ R₃ : CommRingCat.{u}} {p : R₁ ⟶ R₂} (q : R₂ ⟶ R₃)
    [IsIso q] (h : Function.Surjective (p ≫ q)) : Function.Surjective p := by
  intro y
  obtain ⟨x, hx⟩ := h (q.hom y)
  exact ⟨x, (ConcreteCategory.bijective_of_isIso q).1 hx⟩

/-- `Scheme.Hom.appLE` commutes with restricting both the open of the target and the open of the
source. -/
theorem appLE_restrict {Y Z : Scheme.{u}} (g : Y ⟶ Z) {P P' : Z.Opens} {W W' : Y.Opens}
    (hPP' : P' ≤ P) (hWW' : W' ≤ W) (e : W ≤ g ⁻¹ᵁ P) (e' : W' ≤ g ⁻¹ᵁ P') (x : Γ(Z, P)) :
    (g.appLE P' W' e').hom ((Z.presheaf.map (homOfLE hPP').op).hom x) =
      (Y.presheaf.map (homOfLE hWW').op).hom ((g.appLE P W e).hom x) := by
  have h1 : Z.presheaf.map (homOfLE hPP').op ≫ g.appLE P' W' e'
      = g.appLE P W' (hWW'.trans e) := Scheme.Hom.map_appLE _ _ _
  have h2 : g.appLE P W e ≫ Y.presheaf.map (homOfLE hWW').op
      = g.appLE P W' (hWW'.trans e) := Scheme.Hom.appLE_map _ _ _
  exact congrArg (fun k : Γ(Z, P) ⟶ Γ(Y, W') => k.hom x) (h1.trans h2.symm)

/-- A morphism restricted to an affine open of the target, over which its source is affine and
the map on sections is surjective, is a closed immersion. -/
theorem isClosedImmersion_morphismRestrict {X Y : Scheme.{u}} (h : X ⟶ Y) (Z : Y.Opens)
    (hZ : IsAffineOpen Z) (hXZ : IsAffineOpen (h ⁻¹ᵁ Z))
    (hs : Function.Surjective (h.app Z)) : IsClosedImmersion (h ∣_ Z) := by
  have : IsAffine Z.toScheme := hZ
  have : IsAffine (h ⁻¹ᵁ Z).toScheme := hXZ
  have hs' : Function.Surjective (h.app (Z.ι ''ᵁ ⊤)) := by
    rw [Scheme.Opens.ι_image_top]; exact hs
  refine IsClosedImmersion.of_surjective_of_isAffine _ ?_
  rw [morphismRestrict_appTop]
  exact surjective_comp hs' (ConcreteCategory.bijective_of_isIso
    (X.presheaf.map (eqToHom (image_morphismRestrict_preimage h Z ⊤)).op)).2

section Normalization

variable {X S : Scheme.{u}} (f : X ⟶ S)

end Normalization

section RelativeSpec

open Stacks.AffineAlgebraEquivalence Stacks.RelativeSpec

end RelativeSpec

section Main

open Stacks.AffineAlgebraEquivalence Stacks.RelativeSpec

end Main

end Stacks.FiniteFactorization

end
