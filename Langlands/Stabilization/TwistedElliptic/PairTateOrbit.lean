import Langlands.Stabilization.TwistedElliptic.PairTateNorm
import Langlands.Stabilization.TwistedElliptic.PairTateCoroot

/-! # The integral kernel on the image torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme GeometricRoot Elliptic Elliptic.GaloisTransfer TorusClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] {L : QuasiSplitChart F} (T : EndoscopicTorus L)

/-- The sum of the first `n` iterates of the twist on the ambient cocharacters. -/
def twistSum (n : ℕ) : Module.End ℤ (Adelic.X T.R.T) :=
  ∑ k ∈ Finset.range n, (T.twistX ^ k).toLinearMap

theorem twistSum_apply (n : ℕ) (y : Adelic.X T.R.T) :
    T.twistSum n y = ∑ k ∈ Finset.range n, (T.twistX ^ k) y := by
  rw [twistSum, LinearMap.sum_apply]
  rfl

theorem twistSum_twistX (n : ℕ) (hn : T.twistX ^ n = 1) (y : Adelic.X T.R.T) :
    T.twistSum n (T.twistX y) = T.twistSum n y := by
  rw [twistSum_apply, twistSum_apply, ← RootOrbit.sum_range_shift_one
    (fun j => (T.twistX ^ j) y) n (by rw [hn, pow_zero])]
  simp only [pow_succ, LinearEquiv.mul_apply]

/-- Every cocharacter of the image subtorus has zero orbit sum. -/
theorem image_twist_sum_zero (n : ℕ) (hn : T.twistX ^ n = 1) (x : Adelic.X T.R.V) :
    ∑ k ∈ Finset.range n, (T.twistX ^ k) (cocharacterMap T.image x) = 0 := by
  obtain ⟨g⟩ := T.nonempty_geom
  rw [← T.twistSum_apply]
  apply (LinearMap.IsPerfPair.bijective_right g.P.toLinearMap).injective
  apply LinearMap.ext
  intro χ
  change g.P.toLinearMap χ (T.twistSum n (cocharacterMap T.image x)) = g.P.toLinearMap χ 0
  obtain ⟨ψ, hψ⟩ := (LinearMap.IsPerfPair.bijective_left g.P.toLinearMap).surjective
    ((g.P.toLinearMap χ).comp (T.twistSum n))
  have hi : geomTorusMap T.twistT.hom ≫ ψ = ψ := by
    apply (LinearMap.IsPerfPair.bijective_left g.P.toLinearMap).injective
    apply LinearMap.ext
    intro y
    calc
      _ = g.P.toLinearMap ψ (T.twistX y) := by
        rw [g.toLinearMap_eq, T.twistX_apply, latticePairing_apply, latticePairing_apply,
          Category.assoc]
      _ = _ := by rw [hψ, LinearMap.comp_apply, LinearMap.comp_apply, T.twistSum_twistX n hn]
  rw [map_zero, ← LinearMap.comp_apply, ← hψ, g.toLinearMap_eq]
  change latticePairing (geometric T.R.T) ψ (x ≫ geomTorusMap T.image) = 0
  rw [latticePairing_apply, Category.assoc, T.image_comp_eq_zero ψ hi, Limits.comp_zero,
    map_zero]

variable [NumberField F]

local notation "K" => AlgebraicClosure F

theorem projection_eq_zero_iff_coroot (g : T.Geom) (y : Adelic.X T.R.T) :
    T.choice.projection K y = 0 ↔ y ∈ g.P.corootSpan ℤ := by
  rw [AlgebraicFundamentalGroup.Choice.projection, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero,
    T.choice.corootImage_eq_corootSpan L.quasiSplit.isConnectedReductive g.isRootDatum]
  rfl

/-- The integral kernel is the image from the simply connected torus. -/
theorem imageProjection_eq_zero_iff (h : IsOfFinOrder T.twistX) (x : Adelic.X T.R.V) :
    T.imageProjection x = 0 ↔ ∃ u, cocharacterMap (T.R.r ≫ T.R.v) u = x := by
  rw [T.imageProjection_apply, neg_eq_zero]
  change T.choice.projection K (cocharacterMap T.image x) = 0 ↔ _
  constructor
  · obtain ⟨g⟩ := T.nonempty_geom
    let := g.reduced
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    intro hx
    have hz := (T.projection_eq_zero_iff_coroot g _).mp hx
    obtain ⟨y, hy, he⟩ := g.twist.coroot_difference hn _ hz (T.image_twist_sum_zero n hp x)
    obtain ⟨u, hu⟩ := (T.projection_eq_zero_iff y).mp
      ((T.projection_eq_zero_iff_coroot g y).mpr hy)
    refine ⟨u, T.cocharacterMap_image_injective ?_⟩
    rw [cocharacterMap_comp, hu, T.image_v]
    exact he
  · rintro ⟨u, rfl⟩
    have hu := (T.projection_eq_zero_iff _).mpr ⟨u, rfl⟩
    rw [cocharacterMap_comp, T.image_v, map_sub, ← T.centrePull_projection, hu,
      LinearEquiv.map_zero T.centrePull, sub_zero]

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
