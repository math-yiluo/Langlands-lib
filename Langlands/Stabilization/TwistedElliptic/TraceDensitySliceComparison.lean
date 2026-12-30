import Langlands.Stabilization.TwistedElliptic.InnerLocalPreservation
import Langlands.Stabilization.TwistedElliptic.AdelicTransportReductionProof
import Langlands.Stabilization.TwistedElliptic.AdelicStabilizerSlice

/-! # The two global tests from a comparison of one-place Haar measures -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))}
  {S T : Subgroup (AdelicGroupPoints F H)} {m : Measure S} {n : Measure T}
  {dm : ∀ p, Measure (atOnly S p)} {dn : ∀ p, Measure (atOnly T p)}
  {k : ℕ} {ρ : MatrixRepresentation H (Fin k)} {p : Place F}

/-- There is a chart pair with nonzero Gram determinants and every such pair
has the prescribed ratio of one-place masses, in source-over-target order. -/
def SliceComparison (dm : ∀ p, Measure (atOnly S p)) (dn : ∀ p, Measure (atOnly T p))
    (ρ : MatrixRepresentation H (Fin k)) (p : Place F) : Prop :=
  (∃ U V a, RatioAt S T ρ ρ U V a p) ∧
    ∀ U V a, RatioAt S T ρ ρ U V a p →
      Tendsto (fun r => sliceMass dm p (U r) / sliceMass dn p (V r)) (𝓝[>] 0) (𝓝 a)

variable [IsAffine H.X.left]

/-- Conjugation, including the identity on equal outside groups, preserves
one-place masses under the comparison hypothesis. -/
theorem SliceComparison.preserves [LocallyOfFiniteType H.X.hom]
    (h : ∀ p, SliceComparison dm dn ρ p) (b : BoxMeasures m dm) (d : BoxMeasures n dn)
    {s : Finset (Place F)} (e : OutsideEquiv S T s) (g : AdelicGroupPoints F H)
    (he : ∀ z, (e.equiv z).val = g⁻¹ * z.val * g) : e.PreservesSlices dm dn := by
  intro p hp
  have := AdelicGroupPoints.secondCountableTopology F H
  have ht := isClosed_atOnly d.closed p
  have : LocallyCompactSpace (atOnly T p) := ht.locallyCompactSpace
  have : SecondCountableTopology (atOnly T p) :=
    ht.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have := b.slice_haar p
  have := d.slice_haar p
  obtain ⟨U, V, a, hu⟩ := (h p).1
  let K := placeCompletion F p
  let M := (ρ.affineMatrix (CommAlgCat.of F K)).comp (atPlace F H p).toMonoidHom
  have hc : ConjugateOver (RingHom.id K) (fun z : atOnly S p => (M z.val).val)
      (fun z => (M (e.single hp z).val).val) := by
    refine ⟨(M g)⁻¹, fun z => ?_⟩
    simp only [e.single_val, he, Subgroup.coe_inclusion, RingHom.mapMatrix_id,
      RingHom.id_apply, map_mul, map_inv, inv_inv, Units.val_mul]
  obtain ⟨W, hw, hf⟩ := hu.transfer (e.single hp)
    (show Function.Injective (RingHom.id K) from Function.injective_id) hc
  apply image_mass_of_ratio_one (e.single hp) (dm p) (dn p) (fun r => Subtype.val ⁻¹' U r)
  simpa only [sliceMass, hf] using (h p).2 U W 1 hw

/-- Equal outside masses let the one-place ratio pass to tubes. -/
theorem localRatio_agrees {K : Type v} [NontriviallyNormedField K]
    {M : AdelicGroupPoints F H → Matrix (Fin k) (Fin k) K} {mult : ℕ}
    (b : BoxMeasures m dm) (d : BoxMeasures n dn)
    {C : Set (outside S {p})} {D : Set (outside T {p})}
    (hC : 0 < (b.away {p} C).toReal) (hm : (b.away {p} C).toReal = (d.away {p} D).toReal)
    (hCD : Subtype.val '' C = Subtype.val '' D) {U V a}
    (h : LocalRatio (atOnly T p) (atOnly S p) M M mult U V a)
    (hl : Tendsto (fun r => sliceMass dn p (U r) / sliceMass dm p (V r)) (𝓝[>] 0) (𝓝 a)) :
    Agrees M mult (atOnly S p) (atOnly T p) (Subtype.val '' C)
      (m.map Subtype.val) (n.map Subtype.val) := by
  obtain ⟨j, c', c, hc', hc, rfl, rfl, rfl⟩ := h
  refine ⟨j, c, c', hc, hc', hl.congr fun r => ?_⟩
  rw [b.tube C c, hCD, d.tube D c', ← hm, mul_div_mul_left _ _ hC.ne']
  have pre {A : Subgroup (AdelicGroupPoints F H)} (z : Chart A M j) :
      (Subtype.val : A → _) ⁻¹' z.tube {1} r = z.param '' Metric.ball 0 r := by
    ext x
    constructor
    · rintro ⟨u, hu, y, (rfl : y = 1), he⟩
      exact ⟨u, hu, Subtype.ext (by simpa using he.symm)⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, 1, rfl, (mul_one _).symm⟩
  rw [sliceMass, sliceMass, pre c, pre c']

/-- The common outside factor cancels when the two one-place measures
are compared in target-over-source order. -/
theorem SliceComparison.compare (h : SliceComparison dn dm ρ p)
    (b : BoxMeasures m dm) (d : BoxMeasures n dn) (e : OutsideEquiv S T {p})
    (he : ∀ z, (e.equiv z).val = z.val) (hs : b.Scales d e.equiv 1)
    (C : Set (away S p)) (hc : IsCompact C) (hC : C ∈ 𝓝 1) :
    Compare ρ (atOnly S p) (atOnly T p) (Subtype.val '' C) (m.map Subtype.val)
      (n.map Subtype.val) p := by
  obtain ⟨D, hd, hD, hDC⟩ := exists_transfer (outside_singleton S p).symm C hc hC
  have := b.away_haar {p}
  have hp := mass_pos_of_compact_nhds (b.away {p}) hd hD
  have hm := (hs D).trans (one_mul _)
  have heD : Subtype.val '' D = Subtype.val '' (e.equiv '' D) := by
    rw [Set.image_image, show (fun z => (e.equiv z).val) = fun z => z.val from funext he]
  obtain ⟨U, V, a, hu⟩ := h.1
  have hl := h.2 U V a hu
  rw [← hDC]
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact localRatio_agrees (K := w.Completion) b d hp hm heD hu hl
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact localRatio_agrees (K := FiniteCompletion F v) b d hp hm heD hu hl

end Langlands.Stabilization.TwistedElliptic.TraceDensity
