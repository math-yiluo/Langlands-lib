module

public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Relative
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineTilde
public import StacksFrontier.AlgebraicGeometry.EventualLimitProperties.Basic
public import StacksFrontier.AlgebraicGeometry.PullbackInvertible.Basic
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Eventual equality of morphisms of finitely presented modules through a cofiltered limit

Let `D` be a cofiltered diagram of schemes with affine transition morphisms, let `c` be a limit
cone on it and let `ψ₁, ψ₂ : F ⟶ G` be two morphisms of sheaves of modules of finite
presentation on a quasi-compact stage `D.obj i`.  If the pullbacks of `ψ₁` and `ψ₂` to `c.pt`
agree, then already their pullbacks to some stage `D.obj j` over `i` agree.  This is part (3)
of Tag 01ZR.

## Main results

* `Stacks.AlgebraicGeometry.ModuleLimits.exists_pullback_map_eq_of_isLimit`: the statement
  above, for a cofiltered diagram with affine transition morphisms whose morphisms live in the
  universe of the schemes; only the stage carrying the two morphisms is quasi-compact.
* `Stacks.AlgebraicGeometry.ModuleLimits.exists_pullback_map_eq_of_isLimit'`: the same with the
  index morphism universe unrestricted, so at the universe shape
  `{I : Type u} [Category.{v} I] (D : I ⥤ Scheme.{u})` and with no smallness hypothesis.
* `Stacks.AlgebraicGeometry.ModuleLimits.hom_ext_of_restrict_cover`: two morphisms of sheaves of
  modules on a scheme are equal as soon as their restrictions to the members of an open covering
  are equal.
* `Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_restrict`: the restriction of a
  module of finite presentation to an open subscheme is of finite presentation.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
* [Stacks Project, Tag 05N7](https://stacks.math.columbia.edu/tag/05N7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe v u

namespace Stacks.AlgebraicGeometry.ModuleLimits

open Scheme.Modules

/-! ### Transporting an equality of images along a natural isomorphism -/

/-! ### Restriction to an open subscheme -/

/-- Restriction of sections along an inclusion of opens commutes with a morphism of sheaves of
modules, elementwise. -/
theorem Hom_app_presheaf_map {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens}
    (hV : V ≤ U) (m : Γ(M, U)) :
    N.presheaf.map (homOfLE hV).op (φ.app U m) =
      φ.app V (M.presheaf.map (homOfLE hV).op m) := by
  simpa using (congrArg (fun k => (ConcreteCategory.hom k) m)
    (φ.mapPresheaf.naturality (homOfLE hV).op)).symm

/-- The image of an open contained in `W` under the inclusion of `W` is that open. -/
theorem image_preimage_of_le {X : Scheme.{u}} {W V : X.Opens} (h : V ≤ W) :
    W.ι ''ᵁ (W.ι ⁻¹ᵁ V) = V := by
  ext x
  simp only [Scheme.Hom.coe_image, TopologicalSpace.Opens.map_coe, Set.mem_image,
    Set.mem_preimage, SetLike.mem_coe]
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, h hx⟩, hx, rfl⟩⟩

/-- Two morphisms of sheaves of modules on a scheme are equal as soon as their restrictions to
the members of an open covering agree. -/
theorem hom_ext_of_restrict_cover {X : Scheme.{u}} {M N : X.Modules} {φ ψ : M ⟶ N}
    {ι : Type*} (W : ι → X.Opens) (hW : ∀ x : X, ∃ a, x ∈ W a)
    (h : ∀ a, (Scheme.Modules.restrictFunctor (W a).ι).map φ =
      (Scheme.Modules.restrictFunctor (W a).ι).map ψ) : φ = ψ := by
  have key : ∀ (a : ι) (V : X.Opens), V ≤ W a → φ.app V = ψ.app V := fun a V hV ↦ by
    have h₁ : φ.app ((W a).ι ''ᵁ ((W a).ι ⁻¹ᵁ V)) = ψ.app ((W a).ι ''ᵁ ((W a).ι ⁻¹ᵁ V)) :=
      congrArg (fun k => Scheme.Modules.Hom.app k ((W a).ι ⁻¹ᵁ V)) (h a)
    rwa [image_preimage_of_le hV] at h₁
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext m
  refine N.isSheaf.section_ext (U := op U) fun x hx ↦ ?_
  obtain ⟨a, ha⟩ := hW x
  refine ⟨U ⊓ W a, inf_le_left, ⟨hx, ha⟩, ?_⟩
  rw [Hom_app_presheaf_map φ inf_le_left m, Hom_app_presheaf_map ψ inf_le_left m,
    key a (U ⊓ W a) inf_le_right]

/-! ### Tag 01ZR (3) in the general case -/

section

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D)

end

/-! ### The index morphism universe -/

section IndexHomUniverse

open CategoryTheory.Functor

variable {I : Type u} [Category.{v} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D)

end IndexHomUniverse

end Stacks.AlgebraicGeometry.ModuleLimits

end
