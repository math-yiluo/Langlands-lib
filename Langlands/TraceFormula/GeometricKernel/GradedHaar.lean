import Langlands.TraceFormula.GeometricKernel.GradedPolynomial
import Langlands.HarmonicAnalysis.TriangularTranslationProof
import Langlands.Global.AdelicCompactRepresentatives
import Langlands.Global.AdeleHaarProduct
import Langlands.Global.HermitianShiftVolume
import Mathlib.Topology.Instances.Matrix

/-! # Adelic Haar measure under a graded polynomial map -/

noncomputable section

open Matrix MeasureTheory Langlands.Global
open scoped Classical NNReal

namespace Langlands.TraceFormula.GeometricKernel.GradedPolynomial

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] (P : GradedPolynomial k ι)
  {A : Type*} [CommRing A] [Algebra k A] [TopologicalSpace A] [IsTopologicalRing A]

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_apply : Continuous (P.apply (A := A)) := by
  apply continuous_pi
  intro i
  simp only [apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

/-- The invertible linear part acting on coordinates over a topological algebra. -/
def linearChange (hs : Function.Surjective (P.apply (A := k))) : (ι → A) ≃ₜ+ (ι → A) :=
  let u := Units.map (algebraMap k A).mapMatrix.toMonoidHom (P.linear_isUnit hs).unit
  { toFun := fun x => u.val *ᵥ x
    invFun := fun x => u.inv *ᵥ x
    left_inv := fun x => by simp only [mulVec_mulVec, u.inv_val, one_mulVec]
    right_inv := fun x => by simp only [mulVec_mulVec, u.val_inv, one_mulVec]
    map_add' := fun x y => mulVec_add _ x y
    continuous_toFun := continuous_const.matrix_mulVec continuous_id
    continuous_invFun := continuous_const.matrix_mulVec continuous_id }

variable (hs : Function.Surjective (P.apply (A := k)))

theorem linearChange_apply (x : ι → A) :
    P.linearChange hs x = P.linear.map (algebraMap k A) *ᵥ x := rfl

/-- The nonlinear translation expressed in the linear output coordinates. -/
def shift (x : ι → A) : ι → A := P.apply ((P.linearChange hs).symm x) - x

theorem continuous_shift : Continuous (P.shift hs (A := A)) :=
  (P.continuous_apply.comp (P.linearChange hs).symm.continuous).sub continuous_id

theorem shift_congr (i : ι) (x y : ι → A)
    (h : ∀ j, P.weight j < P.weight i → x j = y j) :
    P.shift hs x i = P.shift hs y i := by
  let T := P.linearChange hs (A := A)
  have he (v : ι → A) : P.linear.map (algebraMap k A) *ᵥ T.symm v = v := T.apply_symm_apply v
  have hl (j : ι) (hj : P.weight j < P.weight i) : T.symm x j = T.symm y j := by
    refine P.eq_of_block (P.weight j) ((P.block_isUnit hs _).map (algebraMap k A).mapMatrix)
      _ _ ?_ j rfl
    intro l hl
    rw [he, he, h l (hl.trans_lt hj)]
  have ht := P.triangular (T.symm x) (T.symm y) i hl
  rw [he, he] at ht
  exact ht

section Adelic
variable [NumberField k]

private local instance : MeasurableSpace (Adeles k) := borel _
private local instance : BorelSpace (Adeles k) := ⟨rfl⟩
private local instance : T2Space (Adeles k) := adeles_t2Space k
private local instance : LocallyCompactSpace (Adeles k) := adeles_locallyCompactSpace k
private local instance : SecondCountableTopology (Adeles k) := adeles_secondCountableTopology k

omit [DecidableEq ι] in
private theorem principal_mulVec (M : Matrix ι ι k) (x : ι → Adeles k)
    (hx : ∀ i, x i ∈ principalAdeles k) :
    ∀ i, (M.map (algebraMap k (Adeles k)) *ᵥ x) i ∈ principalAdeles k := by
  intro i
  apply AddSubgroup.sum_mem
  intro j _
  obtain ⟨a, ha⟩ := hx j
  exact ⟨M i j * a, show algebraMap k (Adeles k) (M i j * a) =
    algebraMap k (Adeles k) (M i j) * x j by rw [map_mul, show algebraMap k _ a = x j from ha]⟩

set_option maxHeartbeats 800000 in
theorem measurePreserving_linearChange (μ : Measure (ι → Adeles k)) [μ.IsAddHaarMeasure] :
    MeasurePreserving (P.linearChange hs) μ μ := by
  let Γ : AddSubgroup (ι → Adeles k) := AddSubgroup.pi Set.univ (fun _ => principalAdeles k)
  have mem (x : ι → Adeles k) : x ∈ Γ ↔ ∀ i, x i ∈ principalAdeles k := by
    simp [Γ, AddSubgroup.mem_pi]
  have hd : IsDiscrete (Γ : Set (ι → Adeles k)) := by
    have := principalAdeles_discreteTopology k
    let f : Γ → (ι → principalAdeles k) := fun x i => ⟨x.val i, (mem _).mp x.property i⟩
    have hf : Continuous f := continuous_pi fun i =>
      ((_root_.continuous_apply i).comp continuous_subtype_val).subtype_mk _
    exact isDiscrete_iff_discreteTopology.mpr (DiscreteTopology.of_continuous_injective hf
      (fun x y h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))))
  have : DiscreteTopology Γ := isDiscrete_iff_discreteTopology.mp hd
  have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨C, hC, hc⟩ := exists_compact_sub_diagonal_mem k
  have hcov : ∀ x : ι → Adeles k, ∃ γ : Γ, γ.val + x ∈ Set.univ.pi (fun _ => C) := by
    intro x
    choose a ha using fun i => hc (x i)
    refine ⟨⟨fun i => -Global.diagonal k (a i), (mem _).mpr fun i =>
      (principalAdeles k).neg_mem ⟨a i, rfl⟩⟩, fun i _ => ?_⟩
    change -Global.diagonal k (a i) + x i ∈ C
    rw [add_comm, ← sub_eq_add_neg]
    exact ha i
  obtain ⟨U, hU⟩ := WeilSiegel.exists_finiteAddTransversal_of_compact Γ hd μ
    (isCompact_univ_pi fun _ => hC) hcov
  apply hU.measurePreserving
  intro x
  rw [mem, mem]
  constructor
  · exact principal_mulVec _ _
  · intro hx
    let T := P.linearChange hs (A := Adeles k)
    have hi : ∀ i, T.symm (T x) i ∈ principalAdeles k :=
      principal_mulVec (P.linear_isUnit hs).unit.inv (T x) hx
    rwa [T.symm_apply_apply] at hi

include hs in
/-- A weight-preserving polynomial map surjective on rational points preserves
any additive Haar measure on its adelic coordinate space. -/
theorem measurePreserving_apply (μ : Measure (ι → Adeles k)) [μ.IsAddHaarMeasure] :
    MeasurePreserving P.apply μ μ := by
  let ν := fun _ : ι => (Measure.addHaar : Measure (Adeles k))
  have : (Measure.pi ν).IsAddHaarMeasure := by
    unfold ν
    infer_instance
  have ht := HarmonicAnalysis.measurePreserving_finiteTriangularTranslation ν P.weight
    (P.shift hs) (P.continuous_shift hs).measurable (P.shift_congr hs)
  have h := ht.comp (P.measurePreserving_linearChange hs (Measure.pi ν))
  have he : (fun x : ι → Adeles k => fun i => P.shift hs x i + x i) ∘ P.linearChange hs =
      P.apply := by
    funext x i
    simp [Function.comp, shift]
  rw [he] at h
  obtain ⟨c,hc⟩ : ∃ c : ℝ≥0, μ = c • Measure.pi ν :=
    ⟨_,Measure.isAddLeftInvariant_eq_smul _ _⟩
  exact ⟨h.measurable, by rw [hc, Measure.map_smul, h.map_eq]; exact h.measurable.aemeasurable⟩

end Adelic
end Langlands.TraceFormula.GeometricKernel.GradedPolynomial
