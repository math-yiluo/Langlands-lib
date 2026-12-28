import Langlands.Stabilization.TwistedElliptic.FixedVertex

/-! # Lifting Weil classes to the full dual torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusDual

open GroupScheme Elliptic Elliptic.AdelicLocalization ClassFieldTheory.Global
open TorusClass TorusClass.AtLevel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] {L : QuasiSplitChart F} {W : Type*} [Group W]
  [TopologicalSpace W] (p : W →* Gal F) (T : EndoscopicTorus L)

/-- The two full-torus coordinates of a representative. Only the projection
of the Weil coordinate to the dual of the image torus is required continuous. -/
structure FullLift (z : cycles p (T.R.r ≫ T.R.v)) where
  d : Points T.R.T
  u : W → Points T.R.T
  vertex : pull T.R.r d = z.val.2⁻¹
  weil : ∀ w, pull T.image (u w) = z.val.1 w

theorem pull_r_surjective : Function.Surjective (pull T.R.r) := by
  intro z
  refine Langlands.Topology.exists_complex_character_extension (push T.R.r) ?_ z
  intro x y h
  exact congrArg ofAdd (T.r_injective (congrArg toAdd h))

namespace FullLift

/-- Choice of lifts for any total cocycle. -/
def ofCycle (z : cycles p (T.R.r ≫ T.R.v)) : FullLift p T z :=
  let hd := pull_r_surjective T z.val.2⁻¹
  let hu := fun w => pull_surjective T.image T.closedImage (z.val.1 w)
  ⟨hd.choose, fun w => (hu w).choose, hd.choose_spec, fun w => (hu w).choose_spec⟩

variable {p T} {z : cycles p (T.R.r ≫ T.R.v)} (M : FullLift p T z)

theorem relative : relativePair T M.d M.u = z.val :=
  Prod.ext (funext M.weil) ((congrArg Inv.inv M.vertex).trans (inv_inv z.val.2))

/-- The Weil lifts multiply up to the image of the dual norm. -/
theorem product (w v : W) : ∃ t, pull T.norm t =
    M.u w * action T.R.T (p w) (M.u v) * (M.u (w*v))⁻¹ := by
  rw [norm_iff, map_mul, map_mul, map_inv (pull T.image) (M.u (w*v)),
    pull_action, M.weil, M.weil, M.weil]
  rw [← show z.val.1 (w*v) = z.val.1 w * action T.R.V (p w) (z.val.1 v) from z.property.2.1 w v]
  exact mul_inv_cancel (z.val.1 (w*v))

/-- The central factor in the commutator of the lifted twist and Weil element. -/
def factor (w : W) : Points T.R.T :=
  M.d * (action T.R.T (p w) M.d)⁻¹ * (pull T.R.v (z.val.1 w))⁻¹

private theorem factor_identity {G : Type*} [CommGroup G] (d u a b : G) :
    d * b = d * a⁻¹ * (u * b⁻¹)⁻¹ * (u * a) := by
  rw [mul_inv_rev, inv_inv, mul_assoc (d * a⁻¹), mul_assoc b, inv_mul_cancel_left,
    mul_assoc d, mul_comm b a, inv_mul_cancel_left]

theorem commutator (w : W) : M.d * pull T.twistT.hom (M.u w) =
    M.factor w * (M.u w * action T.R.T (p w) M.d) := by
  rw [factor, ← M.weil, pull_difference]
  exact factor_identity M.d (M.u w) (action T.R.T (p w) M.d) (pull T.twistT.hom (M.u w))

theorem central (w : W) : pull T.R.r (M.factor w) = 1 := by
  have hz : pull (T.R.r ≫ T.R.v) (z.val.1 w) = z.val.2⁻¹ * action T.R.Tsc (p w) z.val.2 := z.property.2.2 w
  rw [pull_comp] at hz
  rw [factor, map_mul, map_mul, map_inv (pull T.R.r) (action T.R.T (p w) M.d),
    map_inv (pull T.R.r) (pull T.R.v (z.val.1 w)), pull_action, M.vertex, hz,
    map_inv (action T.R.Tsc (p w)) z.val.2, inv_inv (action T.R.Tsc (p w) z.val.2)]
  exact mul_inv_cancel (z.val.2⁻¹ * action T.R.Tsc (p w) z.val.2)

private theorem product_identity {G : Type*} [CommGroup G] (d a b x y : G) :
    d * b⁻¹ * (x * y)⁻¹ = d * a⁻¹ * x⁻¹ * (a * b⁻¹ * y⁻¹) := by
  rw [show d * b⁻¹ = d * a⁻¹ * (a * b⁻¹) by rw [mul_assoc, inv_mul_cancel_left], mul_inv_rev]
  rw [mul_comm y⁻¹ x⁻¹, mul_mul_mul_comm]

theorem factor_cocycle (w v : W) :
    M.factor (w*v) = M.factor w * action T.R.T (p w) (M.factor v) := by
  have hz : z.val.1 (w*v) = z.val.1 w * action T.R.V (p w) (z.val.1 v) := z.property.2.1 w v
  simp only [factor, hz, map_mul, action_mul, pull_action]
  rw [map_inv (action T.R.T (p w)) (action T.R.T (p v) M.d),
    map_inv (action T.R.T (p w)) (pull T.R.v (z.val.1 v))]
  exact product_identity M.d (action T.R.T (p w) M.d)
    (action T.R.T (p w) (action T.R.T (p v) M.d)) (pull T.R.v (z.val.1 w))
    (action T.R.T (p w) (pull T.R.v (z.val.1 v)))

theorem continuous_factor [NumberField F] (hp : Continuous p) (x : Lattice T.R.T) :
    Continuous fun w => M.factor w x := by
  have hb := (boundary_mem p (𝟙 T.R.T.toGrp) hp T.R.maxT.1 M.d).1 x
  have hu := z.property.1 (push T.R.v x)
  have hd : Continuous fun w => (M.d x)⁻¹ * action T.R.T (p w) M.d x := hb
  have ha : Continuous fun w => action T.R.T (p w) M.d x := by
    exact ((continuous_const (y := M.d x)).mul hd).congr fun w =>
      mul_inv_cancel_left (M.d x) (action T.R.T (p w) M.d x)
  exact (continuous_const.mul ha.inv).mul hu.inv

end FullLift

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology

variable [NumberField F] {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀) (E : Level F)
  (D : EndoscopicPair L) (hd : D.Elliptic) (hu : SplitsAt D.torus.Usc E)
  (hr : SplitsAt D.torus.R.Tsc E) (hv : SplitsAt D.torus.R.V E)
  {κ : D.torus.DualPoint} (hi : D.Induces κ)
  (π : S.WeilGroup →* Gal F) (hπ : π = S.toGalois.toMonoidHom)

include hi hu in
theorem exists_fullLift : ∃ (z : cycles π (D.torus.R.r ≫ D.torus.R.v))
    (M : FullLift π D.torus z),
    classOf π (D.torus.R.r ≫ D.torus.R.v) z = characterClass S E π hπ D.torus hd hr hv D.character ∧
    pull D.torus.j (pull D.torus.R.r M.d) = κ.val⁻¹ := by
  obtain ⟨z,hz⟩ := QuotientGroup.mk_surjective (characterClass S E π hπ D.torus hd hr hv D.character)
  let M := FullLift.ofCycle π D.torus z
  refine ⟨z,M,hz,?_⟩
  rw [M.vertex]
  exact (map_inv (pull D.torus.j) z.val.2).trans
    (congrArg Inv.inv (characterClass_restrict E S D hd hu hr hv hi π hπ z hz))

end Langlands.Stabilization.TwistedElliptic.TorusDual
