import Langlands.Stabilization.TwistedElliptic.StripCovolume
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.GroupTheory.IndexNSmul

/-! # Translated strips for a finite-index character subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module
open scoped ENNReal CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.TwistedElliptic.StripChart

open GroupScheme Global AdelicGroupPoints

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem repr_coeff {n : ℕ} {χ : Fin n → rationalCharacters G}
    (hχ : IsCharacterBasis χ) (hG : IsConnectedReductive G) :
    ∃ b : Basis (Fin n) ℤ (rationalCharacters G), ∀ ψ i, b.repr ψ i = coeff hχ ψ i := by
  obtain ⟨hfree, hfin⟩ := rationalCharacterLattice F G hG
  have ht := torsion_eq_zero (Module.finBasis ℤ (rationalCharacters G))
  let e : rationalCharacters G ≃+ (Fin n → ℤ) :=
    { toFun := coeff hχ
      invFun := fun v => ∑ j, v j • χ j
      map_add' := coeff_add hχ
      left_inv := fun ψ => by simpa only [ht, add_zero] using sum_coeff hχ ψ
      right_inv := fun v => coeff_eq hχ _ v 0 (by simp) }
  exact ⟨Basis.ofEquivFun e.toIntLinearEquiv, fun _ _ => rfl⟩

private theorem translated_volume {n : ℕ} {χ : Fin n → rationalCharacters G}
    (hχ : IsCharacterBasis χ) (hG : IsConnectedReductive G)
    (N : AddSubgroup (rationalCharacters G)) (hi : 0 < N.index)
    (b : Basis (Fin n) ℤ N) (w : Fin n → ℝ) :
    volume {v : Fin n → ℝ | ∀ j, (∑ k, (coeff hχ (b j) k : ℝ) * v k) + w j ∈ Set.Ico 0 1} =
      (N.index : ℝ≥0∞)⁻¹ := by
  obtain ⟨a, ha⟩ := repr_coeff hχ hG
  let M := (a.toMatrix (fun j => (b j : rationalCharacters G))).transpose.map (Int.cast : ℤ → ℝ)
  have hd : |M.det| = (N.index : ℝ) := by
    rw [AddSubgroup.index_eq_natAbs_det a N b, Nat.cast_natAbs, Int.cast_abs, Basis.det_apply]
    unfold M
    rw [← Int.cast_det, Matrix.det_transpose]
  have hne : LinearMap.det (Matrix.toLin' M) ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact abs_pos.mp (hd.symm ▸ (show (0 : ℝ) < N.index by exact_mod_cast hi))
  have hs : {v : Fin n → ℝ | ∀ j, (∑ k, (coeff hχ (b j) k : ℝ) * v k) + w j ∈ Set.Ico 0 1} =
      Matrix.toLin' M ⁻¹' (Set.univ.pi fun j => Set.Ico (0 - w j) (1 - w j)) := by
    ext v
    simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Basis.toMatrix_apply, ha,
      Set.mem_Ico, neg_le_iff_add_nonneg, lt_sub_iff_add_lt]
  rw [hs, Measure.addHaar_preimage_linearMap _ hne, LinearMap.det_toLin', abs_inv,
    hd, Real.volume_pi_Ico (a := fun j => 0 - w j) (b := fun j => 1 - w j)]
  simp [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hi : (0 : ℝ) < N.index)]

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
local notation "H" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G

/-- The logarithmic strip has the prescribed mass since the character torsion is trivial. -/
theorem mass_logStrip (hG : IsConnectedReductive G) {m : AdelicMeasure G} {t : ℝ}
    (hm : IsCovolume m t) {n : ℕ} {χ : Fin n → rationalCharacters G}
    (hχ : IsCharacterBasis χ) :
    m (rationalDomain ∩ logStrip χ) = ENNReal.ofReal t := by
  obtain ⟨hfree, hfin⟩ := rationalCharacterLattice F G hG
  have ht := torsion_eq_zero (Module.finBasis ℤ (rationalCharacters G))
  have : Subsingleton (characterTorsion G) :=
    ⟨fun x y => Subtype.ext ((ht x).trans (ht y).symm)⟩
  have : m.IsHaarMeasure := hm.1
  have e := hm.2.2.2.2.2 n χ hχ rationalDomain (LeftCosetSpace.isFundamentalDomain Γ _ _)
  have : Nonempty (characterTorsion G) := ⟨0⟩
  rw [Nat.card_unique, Nat.cast_one, one_mul] at e
  have hne := (ENNReal.toReal_pos_iff.mp (e.symm ▸ hm.2.1 :
    0 < (m (rationalDomain ∩ logStrip χ)).toReal)).2
  rw [← e, ENNReal.ofReal_toReal hne.ne]

private theorem mass_coords (C : StripChart F G) (hG : IsConnectedReductive G)
    {m : AdelicMeasure G} {t : ℝ} (hm : IsCovolume m t)
    {V : Set (Fin C.rank → ℝ)} (hV : MeasurableSet V) :
    m (rationalDomain ∩ C.coords ⁻¹' V) = ENNReal.ofReal t * volume V := by
  have : m.IsHaarMeasure := hm.1
  obtain ⟨a, _, rfl⟩ := C.exists_eq_chartMeasure m
  let ν := a • (Measure.haar : Measure (normOneSubgroup F G))
  have hc : ν normOneDomain = ENNReal.ofReal t := by
    rw [← mass_logStrip hG hm C.isBasis]
    exact (C.chartMeasure_strip ν C.isBasis (LeftCosetSpace.isFundamentalDomain Γ _ _)).symm
  have hT : MeasurableSet (rationalDomain (F := F) (G := G)) :=
    LeftCosetSpace.measurableSet_fundamentalDomain Γ _
  have hJ := C.chart.continuous.measurable
  have hS := hT.inter (C.continuous_coords.measurable hV)
  rw [← hc, chartMeasure, Measure.map_apply hJ hS, Measure.prod_apply (hJ hS),
    ← lintegral_indicator_const hV]
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ V
  · rw [Set.indicator_of_mem hv, ← C.measure_fibre ν v]
    congr 1
    ext h
    change (C.lift v * h.val ∈ rationalDomain ∧ C.coords (C.lift v * h.val) ∈ V) ↔ _
    rw [C.coords_lift_mul, and_iff_left hv]
    rfl
  · rw [Set.indicator_of_notMem hv, ← show ν ∅ = 0 from measure_empty]
    congr 1
    ext h
    change (C.lift v * h.val ∈ rationalDomain ∧ C.coords (C.lift v * h.val) ∈ V) ↔ False
    rw [C.coords_lift_mul]
    exact ⟨fun h => hv h.2, False.elim⟩

/-- Restricting the logarithmic conditions to a sublattice divides the strip mass
by its index. Each coordinate may be shifted independently. -/
theorem mass_translated (hG : IsConnectedReductive G) {m : AdelicMeasure G} {t : ℝ}
    (hm : IsCovolume m t) (N : AddSubgroup (rationalCharacters G)) (hi : 0 < N.index)
    {n : ℕ} (b : Basis (Fin n) ℤ N) (w : Fin n → ℝ) :
    m (rationalDomain ∩ {g : H | ∀ j, characterLog F G g (b j) + w j ∈ Set.Ico 0 1}) =
      ENNReal.ofReal t * (N.index : ℝ≥0∞)⁻¹ := by
  obtain ⟨C⟩ := exists_stripChart hG
  have hn : n = C.rank := by
    obtain ⟨hfree, hfin⟩ := rationalCharacterLattice F G hG
    have : N.FiniteIndex := ⟨hi.ne'⟩
    obtain ⟨a, _⟩ := repr_coeff C.isBasis hG
    simpa only [finrank_eq_card_basis b, finrank_eq_card_basis a, Fintype.card_fin] using
      AddSubgroup.finrank_eq_of_finiteIndex N
  subst n
  let A := fun v : Fin C.rank → ℝ => fun j =>
    (∑ k, (coeff C.isBasis (b j) k : ℝ) * v k) + w j
  let V := A ⁻¹' (Set.univ.pi fun _ => Set.Ico 0 1)
  have hA : Continuous A := continuous_pi fun j => Continuous.add
    (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)) continuous_const
  have hV : MeasurableSet V :=
    hA.measurable (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico)
  have hs : {g : H | ∀ j, characterLog F G g (b j) + w j ∈ Set.Ico 0 1} = C.coords ⁻¹' V := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, V, Set.mem_pi, Set.mem_univ, forall_true_left]
    apply forall_congr'
    intro j
    rw [characterLog_eq_sum C.isBasis]
    rfl
  rw [hs, mass_coords C hG hm hV]
  congr 1
  simpa only [V, A, Set.preimage_ofPred_eq, Set.pi, Set.mem_univ, forall_true_left] using
    translated_volume C.isBasis hG N hi b w

end Langlands.Stabilization.TwistedElliptic.StripChart
