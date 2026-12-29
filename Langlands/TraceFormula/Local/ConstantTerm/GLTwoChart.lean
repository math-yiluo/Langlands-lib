import Langlands.TraceFormula.Local.ConstantTerm.GLTwoCoordinates

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm.GLTwo

open MeasureTheory
open scoped NNReal

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]

/-- The bottom left entry cuts out the upper triangular group inside `GL₂`. -/
private def triangular (F : Type u) [Field F] := {g : GL (Fin 2) F | g.val 1 0 = 0}

omit [TopologicalSpace F] [IsTopologicalDivisionRing F] in
private lemma diagonal_nonzero (g : triangular F) :
    g.val.val 0 0 ≠ 0 ∧ g.val.val 1 1 ≠ 0 := by
  have h : g.val.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det g.val).ne_zero
  rw [Matrix.det_fin_two, g.property, mul_zero, sub_zero] at h
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

omit [IsTopologicalDivisionRing F] in
private lemma triangular_mul (p : (Fˣ × Fˣ) × upper F) : diag F p.1 * p.2.val ∈ triangular F := by
  change (Matrix.diagonal ![(p.1.1 : F), p.1.2] * p.2.val.val) 1 0 = 0
  simp [p.2.property.2.1]

private def triangularHomeo : ((Fˣ × Fˣ) × upper F) ≃ₜ triangular F where
  toFun p := ⟨diag F p.1 * p.2.val, triangular_mul p⟩
  invFun g := ((Units.mk0 (g.val.val 0 0) (diagonal_nonzero g).1,
    Units.mk0 (g.val.val 1 1) (diagonal_nonzero g).2),
    ⟨unipotent F (g.val.val 0 1 / g.val.val 0 0), by simp [upper, unipotent]⟩)
  left_inv p := by
    have hd : (diag F p.1).val = Matrix.diagonal ![(p.1.1 : F), p.1.2] := rfl
    have h0 : (diag F p.1 * p.2.val).val 0 0 = (p.1.1 : F) := by
      simp [hd, p.2.property.1]
    have h1 : (diag F p.1 * p.2.val).val 1 1 = (p.1.2 : F) := by
      simp [hd, p.2.property.2.2]
    refine Prod.ext (Prod.ext (Units.ext h0) (Units.ext h1)) (Subtype.ext ?_)
    change unipotent F ((diag F p.1 * p.2.val).val 0 1 / (diag F p.1 * p.2.val).val 0 0) = _
    rw [h0]
    simp [hd, unipotent_entry p.2.property]
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.diagonal ![g.val.val 0 0, g.val.val 1 1] *
      !![1, g.val.val 0 1 / g.val.val 0 0; 0, 1] = g.val.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · exact mul_div_cancel₀ _ (diagonal_nonzero g).1
    · exact g.property.symm
  continuous_toFun := ((diag F).continuous.comp continuous_fst |>.mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    have h (i j : Fin 2) : Continuous (fun g : triangular F => g.val.val i j) := by fun_prop
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_
    · exact Units.isEmbedding_val₀.continuous_iff.mpr (h 0 0)
    · exact Units.isEmbedding_val₀.continuous_iff.mpr (h 1 1)
    · exact (continuous_unipotent.comp ((h 0 1).div (h 0 0)
        (fun g => (diagonal_nonzero g).1))).subtype_mk _

variable [T2Space F]

/-- A compact subgroup gives an Iwasawa chart if each row annihilates the first
column of some member of the subgroup. -/
theorem chart_of_column (K : Subgroup (GL (Fin 2) F)) (hK : IsCompact (K : Set (GL (Fin 2) F)))
    (hc : ∀ x y : F, ∃ k ∈ K, x * k.val 0 0 + y * k.val 1 0 = 0) :
    ∃ I : IwasawaChart (GL (Fin 2) F) (Fˣ × Fˣ), I.i = diag F ∧ I.U = upper F := by
  have ha : IsClosed (triangular F) := isClosed_eq (by fun_prop) continuous_const
  have hu : IsClosed (upper F : Set (GL (Fin 2) F)) := by
    have h (i j : Fin 2) (x : F) : IsClosed {g : GL (Fin 2) F | g.val i j = x} :=
      isClosed_eq (by fun_prop) continuous_const
    exact (h 0 0 1).inter ((h 1 0 0).inter (h 1 1 1))
  let e := triangularHomeo (F := F)
  have hn : ∀ t : Fˣ × Fˣ, ∀ u ∈ upper F, diag F t * u * (diag F t)⁻¹ ∈ upper F := by
    intro t u h
    rw [← unipotent_entry h, unipotent_conj]
    simp [unipotent, upper]
  have hf : ∀ g : GL (Fin 2) F, ∃ t : Fˣ × Fˣ, ∃ u ∈ upper F, ∃ k ∈ K, g = diag F t * u * k := by
    intro g
    obtain ⟨k, hk, h⟩ := hc (g.val 1 0) (g.val 1 1)
    have h' : (g * k).val 1 0 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    obtain ⟨p, hp⟩ := e.surjective ⟨g * k, h'⟩
    have he : diag F p.1 * p.2.val = g * k := congrArg Subtype.val hp
    exact ⟨p.1, p.2.val, p.2.property, k⁻¹, K.inv_mem hk, by rw [he, mul_inv_cancel_right]⟩
  exact ⟨⟨diag F, upper F, K, hu, hK, hn, ha.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding,
    hf⟩, rfl, rfl⟩

theorem glTwo_of_column (h : ∀ (F : Type u) [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] [T2Space F] [LocallyCompactSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F], ¬ DiscreteTopology F →
    ∃ K : Subgroup (GL (Fin 2) F), IsCompact (K : Set (GL (Fin 2) F)) ∧
      ∀ x y : F, ∃ k ∈ K, x * k.val 0 0 + y * k.val 1 0 = 0) : GLTwoStatement.{u} := by
  intro F _ _ _ _ _ _ _ _ _ _ _ _
  constructor
  · intro hn
    obtain ⟨K, hK, hc⟩ := h F hn
    exact chart_of_column K hK hc
  intro I hi hU
  refine ⟨modulus_eq I hU hi, ?_, integral_eq I hU hi⟩
  intro t ht
  refine ⟨jacobian_eq I hU hi t _ rfl, ?_⟩
  rw [modulus_eq I hU hi]
  exact discriminant_eq t _ _ rfl rfl

end Langlands.TraceFormula.Local.ConstantTerm.GLTwo
