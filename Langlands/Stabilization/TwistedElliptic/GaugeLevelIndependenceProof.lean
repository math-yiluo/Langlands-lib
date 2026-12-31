import Langlands.Stabilization.TwistedElliptic.SimplyConnectedTamagawaOne
import Langlands.Stabilization.TwistedElliptic.RationalGaugeIndependenceProof

/-! # Eventual equality of finite volumes on a fixed group -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicSiegelFactors TraceDensity

universe u

variable {F : Type u} [Field F] [NumberField F]

namespace TraceDensity

/-- At every sufficiently large finite set the Gram factors multiply to one. -/
theorem eventually_prod_gramFactor {q : F} (hq : q ≠ 0) :
    ∀ᶠ s : Finset (Place F) in atTop, ∏ p ∈ s, gramFactor q p = 1 := by
  classical
  have hf := hasFiniteMulSupport_norm_finiteProjection_diagonal F hq
  have h : (gramFactor q).HasFiniteMulSupport := by
    refine ((Set.finite_range (Sum.inl : InfinitePlace F → Place F)).union
      (hf.image Sum.inr)).subset ?_
    rintro (w | v) hp
    · exact Or.inl ⟨w, rfl⟩
    · refine Or.inr ⟨v, ?_, rfl⟩
      change ‖finiteProjection F v (diagonal F q)‖ ≠ 1
      intro he
      exact hp (by rw [gramFactor, rationalModulus, he, Real.sqrt_one])
  filter_upwards [eventually_ge_atTop h.toFinset] with s hs
  refine HasProd.unique ?_ (hasProd_gramFactor hq)
  exact hasProd_prod_of_ne_finset_one fun p hp =>
    Classical.byContradiction fun hn => hp (hs (h.mem_toFinset.mpr hn))

namespace GaugeLevel

variable {A : GroupScheme (Spec (CommRingCat.of F))} {d : ℕ} (a b : GaugeLevel A d)

/-- The same finite set suffices for all test sets, since the local scale is
determined by the rational bases and representations. -/
theorem eventually_prod_sliceMass :
    ∀ᶠ s : Finset (Place F) in atTop, ∀ D,
      ∏ p ∈ s, sliceMass a.dm p D = ∏ p ∈ s, sliceMass b.dm p D := by
  obtain ⟨q, hq, h⟩ := a.sliceMass_change b
  filter_upwards [eventually_prod_gramFactor hq, eventually_prod_gramFactor a.det_ne_zero]
    with s hq' ha
  intro D
  simp only [h, Finset.prod_mul_distrib, Finset.prod_div_distrib, hq', ha, div_one, one_mul]

end GaugeLevel
end TraceDensity

theorem gaugeLevelIndependence : GaugeLevelIndependenceStatement.{u} := by
  intro F _ _ A d a b
  let c := a.withRectangle b
  have hK : c.K = b.K := rfl
  have hr : c.t / ((c.m.map Subtype.val) c.K).toReal = b.t / ((b.m.map Subtype.val) b.K).toReal := by
    apply (div_eq_div_iff c.mass_pos.ne' b.mass_pos.ne').mpr
    rw [hK]
    exact IsCovolume.scale_cross c.reductive c.strip b.strip b.K
  filter_upwards [a.eventually_volume_withRectangle b, c.eventually_prod_sliceMass b] with s hs hp
  rw [hs]
  change c.volume s = b.volume s
  rw [GaugeLevel.volume, GaugeLevel.volume, mul_div_right_comm, mul_div_right_comm b.t, hr, hK, hp]

end Langlands.Stabilization.TwistedElliptic
