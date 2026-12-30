import Langlands.Stabilization.TwistedElliptic.TraceDensityNormalization
import Langlands.Stabilization.TwistedElliptic.TraceDensityWhole
import Langlands.Stabilization.TwistedElliptic.TraceDensitySliceComparison
import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasureCharts

/-! # Global transport from simultaneous one-place comparisons -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] [NumberField F]
  {I G H : GroupScheme (Spec (CommRingCat.of F))}

namespace TraceDensity

theorem OutsideEquiv.exists_id {S T : Subgroup (AdelicGroupPoints F H)}
    {s : Finset (Place F)} (h : outside S s = outside T s) :
    ∃ e : OutsideEquiv S T s, ∀ z, (e.equiv z).val = z.val := by
  obtain ⟨f, hf⟩ : ∃ f : outside S s ≃ₜ* outside T s, ∀ z, (f z).val = z.val := by
    rw [h]
    exact ⟨ContinuousMulEquiv.refl _, fun _ => rfl⟩
  exact ⟨⟨f, fun z p => by rw [hf]⟩, hf⟩

end TraceDensity

namespace AdelicPair

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}
  (P : AdelicPair R)

open GeometricTransport in
theorem stab_one (x : P.Rep) (hx : x.val = 1) : P.stab x = adelicImage P.a := by
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.A.X.left := isAffine_of_isAffineHom P.A.X.hom
  ext g
  rw [mem_stab, hx, one_mul, inv_one, mul_one]
  constructor
  · intro hg
    obtain ⟨t, ht, he⟩ := exists_adelicImage P.a P.closedA hg (fun σ => action_extend P.H σ g)
    exact extend_inj P.H he ▸ ht
  · rintro ⟨a, rfl⟩
    exact ⟨_, (extend_map P.a a).symm⟩

private theorem initial_family (da : AdelicMeasure P.A) (ha : da.IsHaarMeasure) :
    ∃ m : P.Family, (∀ x, (m x).IsHaarMeasure) ∧ ∀ x : P.Rep, x.val = 1 →
      P.push m x = da.map (AdelicGroupPoints.map F P.A P.H P.a) := by
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.A.X.left := isAffine_of_isAffineHom P.A.X.hom
  have := P.reductive.smooth
  have : IsClosedImmersion P.a.hom.hom.left := P.closedA
  have he := AdelicGroupPoints.isClosedEmbedding_map F P.A P.H P.a
  let j : AdelicGroupPoints F P.A ≃ₜ* adelicImage P.a :=
    AdelicGroupPoints.rangeEquiv F P.a he.isEmbedding
  have h (x : P.Rep) : ∃ m₀ : Measure (P.stab x), m₀.IsHaarMeasure ∧
      (x.val = 1 → m₀.map Subtype.val = da.map (AdelicGroupPoints.map F P.A P.H P.a)) := by
    by_cases hx : x.val = 1
    · rw [P.stab_one x hx]
      refine ⟨da.map j, inferInstance, fun _ => ?_⟩
      rw [Measure.map_map measurable_subtype_coe (show Measurable (⇑j) from j.continuous.measurable)]
      rfl
    · have : LocallyCompactSpace (P.stab x) := (P.isClosed_stab x).locallyCompactSpace
      exact ⟨Measure.haar, inferInstance, fun h => (hx h).elim⟩
  choose m hm hm' using h
  exact ⟨m, hm, hm'⟩

/-- Normalize the global Haar measures simultaneously. Equivariance for
conjugation by elements of the stabilizer itself gives right invariance. -/
theorem transportsFrom_of_slices
    (dm : ∀ (x : P.Rep) p, Measure (atOnly (P.stab x) p))
    (hdm : ∀ x p, (dm x p).IsHaarMeasure)
    (h : ∀ (x y : P.Rep) {k : ℕ} {ρ : MatrixRepresentation P.H (Fin k)},
      IsClosedSubgroup ρ → ∀ p, SliceComparison (dm x) (dm y) ρ p)
    (da : AdelicMeasure P.A) (ha : da.IsHaarMeasure) :
    ∃ m : P.Family, P.TransportsFrom da m := by
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have := P.reductive.smooth
  obtain ⟨m, hm, hbase⟩ := P.initial_family da ha
  let b (x : P.Rep) : BoxMeasures (m x) (dm x) := by
    have := hm x
    have := hdm x
    exact Classical.choice
      ((P.stab_isPlacewise x).boxMeasures (P.isClosed_stab x) (m x) (dm x))
  let x₀ : P.Rep := ⟨1, P.invariant_one⟩
  obtain ⟨n, d, hn₀, hn, hsc⟩ := BoxMeasures.exists_normalized P.stab m hm dm b x₀
  obtain ⟨k, ρ, hρ⟩ := P.exists_closedRepresentation
  have hconj (x y : P.Rep) (g : AdelicGroupPoints F P.H)
      (hr : y.val * (x.val * extend P.H g)⁻¹ ∈ (wideMap P.a).range) :
      (n x).map (P.stabConj hr).symm = n y := by
    have := hn x
    have := hn y
    apply (d x).map_of_empty (d y) g (P.stabConj hr).symm (fun _ => rfl)
    intro e he
    exact hsc x y ∅ e (SliceComparison.preserves (h x y hρ) (d x) (d y) e g he)
  refine ⟨n, fun x => ⟨hn x, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨fun g => ?_⟩
    have := hn x
    have hr : x.val * (x.val * extend P.H g.val)⁻¹ ∈ (wideMap P.a).range := by
      rw [mul_inv_rev, ← mul_assoc, ← map_inv]
      exact (P.mem_stab x g.val⁻¹).mp (inv_mem g.property)
    let f := (P.stabConj hr).symm
    have he : (fun z : P.stab x => z * g) = (g * ·) ∘ f := by
      funext z
      apply Subtype.ext
      change z.val * g.val = g.val * (g.val⁻¹ * z.val * g.val)
      group
    rw [he, ← Measure.map_map (measurable_const_mul g) (show Measurable (⇑f) from f.continuous.measurable),
      show (n x).map f = n x from hconj x x g.val hr, map_mul_left_eq_self]
  · intro x hx
    have he : x = x₀ := Subtype.ext hx
    subst x
    unfold push
    rw [hn₀]
    exact hbase x₀ rfl
  · intro x y g hr
    unfold push
    rw [← hconj x y g hr, Measure.map_map measurable_subtype_coe
      (show Measurable (⇑(P.stabConj hr).symm) from (P.stabConj hr).symm.continuous.measurable),
      Measure.map_map (P.measurable_mul_mul g⁻¹ g) measurable_subtype_coe]
    rfl
  · intro x y p hp j τ hτ C hc hC
    have heq : outside (P.stab x) {p} = outside (P.stab y) {p} := by
      rw [outside_singleton, outside_singleton, hp]
    obtain ⟨e, he⟩ := OutsideEquiv.exists_id heq
    have hs := hsc x y {p} e (SliceComparison.preserves (h x y hρ) (d x) (d y) e 1
      (fun z => by simp [he]))
    exact (h y x hτ p).compare (d x) (d y) e he hs C hc hC

end AdelicPair
end Langlands.Stabilization.TwistedElliptic
