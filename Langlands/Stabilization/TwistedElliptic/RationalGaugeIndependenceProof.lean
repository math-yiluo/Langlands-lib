import Langlands.Stabilization.TwistedElliptic.RationalGaugeIndependence
import Langlands.Stabilization.TwistedElliptic.RationalGaugeChange

/-! # Level independence by change of rational gauge and cancellation in the strip -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints TraceDensity

universe u

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} {d : ℕ}

/-- Strip mass and the mass of any fixed set change by the same Haar scalar. -/
theorem IsCovolume.scale_cross {m l : AdelicMeasure A} {t u : ℝ}
    (hA : IsConnectedReductive A) (hm : IsCovolume m t) (hl : IsCovolume l u)
    (K : Set (AdelicGroupPoints F A)) :
    t * (l K).toReal = u * (m K).toReal := by
  have := hA.isAffineHom
  have := hA.smooth
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have := AdelicGroupPoints.secondCountableTopology F A
  have := hm.1
  have := hl.1
  let c := Measure.haarScalarFactor m l
  have h : m = c • l := Measure.isMulLeftInvariant_eq_smul _ _
  have hs (U : Set (AdelicGroupPoints F A)) : (m U).toReal = (c : ℝ) * (l U).toReal := by
    rw [h, Measure.smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul]
  obtain ⟨n, χ, hχ⟩ := hl.2.2.2.1
  obtain ⟨D, hD⟩ := hl.2.2.2.2.1
  have hD' : IsFundamentalDomain (rationalSubgroup F A) D m := by
    exact hD.mono (Measure.AbsolutelyContinuous.mk fun s _ he => by
      rw [h, Measure.smul_apply, Measure.nnreal_smul_coe_apply, he, mul_zero])
  rw [← hm.2.2.2.2.2 n χ hχ D hD', ← hl.2.2.2.2.2 n χ hχ D hD, hs, hs K]
  ring

namespace TraceDensity.GaugeLevel

variable (a b : GaugeLevel A d)

/-- The product formula cancels the local changes of gauge in a fixed rectangle. -/
theorem ratio_of_same_rectangle (hK : a.K = b.K) :
    Tendsto (fun s => a.volume s / b.volume s) atTop (𝓝 1) := by
  obtain ⟨q, hq, h⟩ := a.sliceMass_change b
  have hp : Tendsto (fun s : Finset (Place F) => ∏ p ∈ s, gramFactor q p) atTop (𝓝 1) :=
    hasProd_gramFactor hq
  have hp' : Tendsto (fun s : Finset (Place F) => ∏ p ∈ s, gramFactor (gramOf a.X).det p)
      atTop (𝓝 1) := hasProd_gramFactor a.det_ne_zero
  have ht := hp.div hp' one_ne_zero
  rw [div_one] at ht
  refine ht.congr fun s => ?_
  have he : a.t / ((a.m.map Subtype.val) a.K).toReal = b.t / ((b.m.map Subtype.val) b.K).toReal := by
    apply (div_eq_div_iff a.mass_pos.ne' b.mass_pos.ne').mpr
    rw [hK]
    exact IsCovolume.scale_cross a.reductive a.strip b.strip b.K
  have hn := (div_pos b.strip.2.1 b.mass_pos).ne'
  have hm : (∏ p ∈ s, sliceMass b.dm p b.K) ≠ 0 :=
    (Finset.prod_pos fun p _ => b.sliceMass_pos p).ne'
  unfold volume
  rw [mul_div_right_comm, mul_div_right_comm b.t, he, hK]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  rw [mul_div_mul_left _ _ hn, mul_div_cancel_right₀ _ hm]
  rfl

/-- Retain all gauge and measure data, changing only the rectangle. -/
def withRectangle : GaugeLevel A d :=
  { a with K := b.K, compact := b.compact, nhds := b.nhds, rectangle := b.rectangle }

private theorem eventually_outside_subset :
    ∀ᶠ s : Finset (Place F) in atTop,
      (Subtype.val : outside (⊤ : Subgroup (AdelicGroupPoints F A)) s → _) ⁻¹' a.K ⊆
        Subtype.val ⁻¹' b.K := by
  have := a.reductive.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  let U (p : Place F) := {x : AdelicGroupPoints F A | atPlace F A p x ≠ 1}
  have ho (p : Place F) : IsOpen (U p) :=
    isClosed_singleton.isOpen_compl.preimage (atPlace F A p).continuous
  have hcov : a.K \ interior b.K ⊆ ⋃ p, U p := by
    intro x hx
    by_contra h
    apply hx.2
    have he : x = 1 := by
      apply ext_atPlace F A
      intro p
      rw [map_one]
      exact Classical.byContradiction fun hn => h (Set.mem_iUnion.mpr ⟨p, hn⟩)
    rw [he]
    exact mem_interior_iff_mem_nhds.mpr b.nhds
  obtain ⟨t, ht⟩ := (a.compact.diff isOpen_interior).elim_finite_subcover U ho hcov
  filter_upwards [eventually_ge_atTop t] with s hs
  intro x hx
  change x.val ∈ b.K
  apply interior_subset
  by_contra hn
  obtain ⟨p, hp, hne⟩ := Set.mem_iUnion₂.mp (ht ⟨hx, hn⟩)
  exact hne (((mem_outside _ _ _).mp x.property).2 p (hs hp))

/-- On the complements of sufficiently large finite sets, both compact
neighborhoods restrict to the same set. -/
theorem eventually_same_outside :
    ∀ᶠ s : Finset (Place F) in atTop,
      (Subtype.val : outside (⊤ : Subgroup (AdelicGroupPoints F A)) s → _) ⁻¹' a.K =
        Subtype.val ⁻¹' b.K := by
  filter_upwards [a.eventually_outside_subset b, b.eventually_outside_subset a] with s h k
  exact Set.Subset.antisymm h k

theorem eventually_volume_withRectangle :
    ∀ᶠ s in atTop, a.volume s = (a.withRectangle b).volume s := by
  have := a.reductive.isAffineHom
  have := a.reductive.smooth
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have := a.haar
  have := a.slice
  obtain ⟨c⟩ := top_placewise.boxMeasures isClosed_univ a.m a.dm
  filter_upwards [a.eventually_same_outside b] with s hs
  have aux (l : GaugeLevel A d) (c' : BoxMeasures l.m l.dm) :
      l.volume s = l.t / (c'.away s (Subtype.val ⁻¹' l.K)).toReal := by
    have hmass := l.mass_eq_away_mul_prod c' s
    have hp : (∏ p ∈ s, sliceMass l.dm p l.K) ≠ 0 :=
      (Finset.prod_pos fun p _ => l.sliceMass_pos p).ne'
    rw [volume, hmass, mul_div_mul_right _ _ hp]
  rw [aux a c, aux (a.withRectangle b) c, hs]
  rfl

end TraceDensity.GaugeLevel

theorem rationalGaugeIndependence : RationalGaugeIndependenceStatement.{u} := by
  intro F _ _ A d a b
  refine ((a.withRectangle b).ratio_of_same_rectangle b rfl).congr' ?_
  filter_upwards [a.eventually_volume_withRectangle b] with s hs
  rw [hs]

end Langlands.Stabilization.TwistedElliptic
