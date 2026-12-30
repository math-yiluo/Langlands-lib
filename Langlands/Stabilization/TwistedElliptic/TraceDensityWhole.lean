import Langlands.Stabilization.TwistedElliptic.TraceDensityScalar

/-! # The comparison at the empty exceptional set -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {F : Type u} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))}
  {S T : Subgroup (AdelicGroupPoints F H)} {m : Measure S} {n : Measure T}
  {dm : ∀ p, Measure (atOnly S p)} {dn : ∀ p, Measure (atOnly T p)}

theorem outside_empty (S : Subgroup (AdelicGroupPoints F H)) : outside S ∅ = S := by
  ext g
  simp [mem_outside]

theorem BoxMeasures.empty_mass (b : BoxMeasures m dm) (A : Set (outside S ∅)) :
    ((m.map Subtype.val) (Subtype.val '' A)).toReal = (b.away ∅ A).toReal := by
  have he : box (∅ : Finset (Place F)) (Subtype.val '' A) (fun _ _ => ∅) 0 = Subtype.val '' A := by
    ext g
    simp [box]
  rw [← he, b.formula ∅ A (fun _ _ => ∅) 0 (by simp), Finset.prod_empty, mul_one]

variable [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

/-- Comparison of real masses of all boxes at the empty exceptional set
implies equality of the global Haar measures under the isomorphism. -/
theorem BoxMeasures.map_of_empty (b : BoxMeasures m dm) (d : BoxMeasures n dn)
    [m.IsHaarMeasure] [n.IsHaarMeasure] (g : AdelicGroupPoints F H) (f : S ≃ₜ* T)
    (hf : ∀ x : S, (f x).val = g⁻¹ * x.val * g)
    (h : ∀ e : OutsideEquiv S T ∅, (∀ x, (e.equiv x).val = g⁻¹ * x.val * g) →
      b.Scales d e.equiv 1) : m.map f = n := by
  have hmass : ∀ e : outside S ∅ ≃ₜ* outside T ∅,
      (∀ x, (e x).val = g⁻¹ * x.val * g) → ∀ A,
      ((m.map Subtype.val) (Subtype.val '' A)).toReal =
      ((n.map Subtype.val) (Subtype.val '' (e '' A))).toReal := by
    intro e he A
    have hs (x : outside S ∅) (p : Place F) :
        atPlace F H p (e x).val = 1 ↔ atPlace F H p x.val = 1 := by
      rw [he, map_mul, map_mul, map_inv]
      rw [mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul, mul_inv_cancel]
    rw [b.empty_mass, d.empty_mass]
    exact (h ⟨e, hs⟩ he A).trans (one_mul _)
  rw [outside_empty, outside_empty] at hmass
  have := AdelicGroupPoints.secondCountableTopology F H
  have : LocallyCompactSpace S := b.closed.locallyCompactSpace
  have : LocallyCompactSpace T := d.closed.locallyCompactSpace
  have : SecondCountableTopology T :=
    d.closed.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  obtain ⟨A, hA, ha⟩ := (compact_basis_nhds (1 : S)).ex_mem
  have hp := mass_pos_of_compact_nhds m ha hA
  have hm := hmass f hf A
  have hs : MeasurableEmbedding (Subtype.val : S → _) :=
    MeasurableEmbedding.subtype_coe b.closed.measurableSet
  have ht : MeasurableEmbedding (Subtype.val : T → _) :=
    MeasurableEmbedding.subtype_coe d.closed.measurableSet
  rw [hs.map_apply, ht.map_apply, Set.preimage_image_eq _ Subtype.val_injective,
    Set.preimage_image_eq _ Subtype.val_injective] at hm
  let c := Measure.haarScalarFactor (m.map f) n
  have he : m.map f = c • n := Measure.isMulLeftInvariant_eq_smul _ _
  have hme : MeasurableEmbedding f := f.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hscale : (m A).toReal = (c : ℝ) * (n (f '' A)).toReal := by
    rw [← Set.preimage_image_eq A f.injective, ← hme.map_apply, he, Measure.smul_apply,
      ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul, Set.preimage_image_eq A f.injective]
  have hc : (c : ℝ) = 1 := by
    apply mul_right_cancel₀ hp.ne'
    rw [one_mul]
    rw [← hm] at hscale
    exact hscale.symm
  rw [he, show c = 1 from Subtype.ext hc, one_smul]

end Langlands.Stabilization.TwistedElliptic.TraceDensity
