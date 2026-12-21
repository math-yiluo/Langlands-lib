import Langlands.TraceFormula.GeometricKernel.GLTwoCutoff
import Langlands.Global.AdelicGLIwasawaSummability
import Langlands.Global.AdelicGLSplitCentreQuotient

/-! # Local finiteness of the strict Borel cutoff for `GL₂`: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NNReal

set_option autoImplicit false

namespace Langlands.Global.PrimitiveAdelicHeight

open GeneralLinear

universe u

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

/-- By the product formula, the diagonal idele norms of a rational upper triangular matrix
are all equal to one. -/
theorem upperTriangularNorm_rationalUpperTriangular (i : Fin n)
    (b : upperTriangularSubgroup n F) :
    upperTriangularNorm F n i (rationalUpperTriangular F n b) = 1 := by
  change IdeleAbsoluteValue.full F
    (upperTriangularDiagonal F n (rationalUpperTriangular F n b) i) = 1
  rw [upperTriangularDiagonal_rational]
  exact IdeleAbsoluteValue.full_diagonalUnits F _

/-- Left multiplication by a rational upper triangular matrix does not change the diagonal
Iwasawa norms. -/
theorem iwasawaNorm_rational_mul (i : Fin n) {β : RationalGL F n}
    (hβ : β ∈ upperTriangularSubgroup n F) (g : AdelicGL F n) :
    iwasawaNorm F n i (AdelicGL.rational F n β * g) = iwasawaNorm F n i g := by
  have h := iwasawaNorm_mul_left F n i (rationalUpperTriangular F n ⟨β, hβ⟩) g
  rw [rationalUpperTriangular_val, upperTriangularNorm_rationalUpperTriangular, one_mul] at h
  exact h

theorem iwasawaLog_rational_mul {β : RationalGL F n}
    (hβ : β ∈ upperTriangularSubgroup n F) (g : AdelicGL F n) (j : Fin n) :
    iwasawaLog F n (AdelicGL.rational F n β * g) j = iwasawaLog F n g j := by
  simp only [iwasawaLog, iwasawaNorm_rational_mul F n j hβ]

theorem iwasawaWeight_rational_mul (s : Fin n → ℝ) {β : RationalGL F n}
    (hβ : β ∈ upperTriangularSubgroup n F) (g : AdelicGL F n) :
    iwasawaWeight F n s (AdelicGL.rational F n β * g) = iwasawaWeight F n s g := by
  simp only [iwasawaWeight, iwasawaNorm_rational_mul F n _ hβ]

/-- The spherical weight of a rational matrix depends only on its coset in
`B(F) \ GL_n(F)`. -/
theorem iwasawaWeight_rational_out_mk (s : Fin n → ℝ) (g : RationalGL F n) :
    iwasawaWeight F n s (AdelicGL.rational F n (Quotient.out
      (Quotient.mk (QuotientGroup.rightRel ((BlockShape.singletons n).parabolic F)) g))) =
      iwasawaWeight F n s (AdelicGL.rational F n g) := by
  set d := Quotient.out
    (Quotient.mk (QuotientGroup.rightRel ((BlockShape.singletons n).parabolic F)) g)
  have h : g * d⁻¹ ∈ (BlockShape.singletons n).parabolic F :=
    QuotientGroup.rightRel_apply.mp (Quotient.mk_out g)
  have hu : (g * d⁻¹)⁻¹ ∈ upperTriangularSubgroup n F :=
    (BlockShape.singletons_mem_parabolic_iff F _).mp (inv_mem h)
  have hd : d = (g * d⁻¹)⁻¹ * g := by group
  rw [hd, map_mul, iwasawaWeight_rational_mul F n s hu]

/-- Scalar adelic matrices are upper triangular. -/
theorem scalar_mem_upperTriangularSubgroup (a : Ideles F) :
    AdelicGL.scalar F n a ∈ upperTriangularSubgroup n (Adeles F) := by
  intro i j hij
  change Matrix.scalar (Fin n) (a : Adeles F) i j = 0
  rw [Matrix.scalar_apply]
  exact Matrix.diagonal_apply_ne _ (ne_of_lt hij).symm

/-- Left multiplication by a scalar idele multiplies every diagonal Iwasawa norm by the idele
norm of the scalar. -/
theorem iwasawaNorm_scalar_mul (i : Fin n) (a : Ideles F) (g : AdelicGL F n) :
    iwasawaNorm F n i (AdelicGL.scalar F n a * g) =
      IdeleAbsoluteValue.full F a * iwasawaNorm F n i g := by
  have h := iwasawaNorm_mul_left F n i ⟨_, scalar_mem_upperTriangularSubgroup F n a⟩ g
  rw [h]
  congr 1
  change IdeleAbsoluteValue.full F (upperTriangularDiagonal F n
    ⟨_, scalar_mem_upperTriangularSubgroup F n a⟩ i) = _
  congr 1
  apply Units.ext
  change Matrix.scalar (Fin n) (a : Adeles F) i i = (a : Adeles F)
  simp

theorem iwasawaLog_scalar_mul (a : Ideles F) (g : AdelicGL F n) (j : Fin n) :
    iwasawaLog F n (AdelicGL.scalar F n a * g) j =
      Real.log (((IdeleAbsoluteValue.full F a : ℝ≥0ˣ) : ℝ≥0) : ℝ) + iwasawaLog F n g j := by
  simp only [iwasawaLog, iwasawaNorm_scalar_mul, Units.val_mul, NNReal.coe_mul]
  exact Real.log_mul (IdeleAbsoluteValue.full_pos F a).ne'
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (iwasawaNorm F n j g).ne_zero)).ne'

theorem continuous_iwasawaLog_apply (j : Fin n) : Continuous fun g => iwasawaLog F n g j :=
  (NNReal.continuous_coe.comp (Units.continuous_val.comp (continuous_iwasawaNorm F n j))).log
    (fun g => (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (iwasawaNorm F n j g).ne_zero)).ne')

end Langlands.Global.PrimitiveAdelicHeight

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme PrimitiveAdelicHeight
open Langlands.GeneralLinear (BlockShape upperTriangularSubgroup)
open scoped CategoryTheory.MonObj

local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

theorem borel_le_principal : borel ≤ principal := by
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  have hnat := (DFunLike.congr_fun (AdelicGroupPoints.rational_naturality ℚ _
    ((GeneralLinearStandardFamily.family ℚ 2).p
      (GeneralLinearStandardFamily.blockIndex ℚ 2 (BlockShape.singletons 2)))) y)
  exact ⟨_, hnat⟩

theorem mem_borel_iff (g : principal) :
    g.val ∈ borel ↔ RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 g ∈
      upperTriangularSubgroup 2 ℚ := by
  have h := GeneralLinearStandardFamily.mem_parabolicRationalSubgroup_blockIndex_iff
    (BlockShape.singletons 2) g
  rw [BlockShape.singletons_mem_parabolic_iff] at h
  exact h

theorem exists_rational_of_mem_borel {b : Points} (hb : b ∈ borel) :
    ∃ β : RationalGL ℚ 2, β ∈ upperTriangularSubgroup 2 ℚ ∧
      GeneralLinearGroupPoints.adelicHomeomorph ℚ 2 b = AdelicGL.rational ℚ 2 β := by
  let g : principal := ⟨b, borel_le_principal hb⟩
  exact ⟨RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 g, (mem_borel_iff g).mp hb,
    (RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv ℚ 2 g).symm⟩

theorem rootHeight_borel_mul {b : Points} (hb : b ∈ borel) (x : Points) :
    rootHeight (b * x) = rootHeight x := by
  obtain ⟨β, hβ, hb'⟩ := exists_rational_of_mem_borel hb
  simp only [rootHeight, map_mul, hb', iwasawaLog_rational_mul ℚ 2 hβ]

theorem rootHeight_centre_mul {z : Points}
    (hz : z ∈ RestrictionSplitCentre.canonicalSubgroup ℚ group) (x : Points) :
    rootHeight (z * x) = rootHeight x := by
  obtain ⟨a, -, ha⟩ := (GeneralLinearGroupPoints.mem_splitCentre_iff ℚ 2 (by norm_num) z).mpr hz
  have ha' : GeneralLinearGroupPoints.adelicHomeomorph ℚ 2 z = AdelicGL.scalar ℚ 2 a := ha.symm
  simp only [rootHeight, map_mul, ha', iwasawaLog_scalar_mul]
  ring

theorem continuous_rootHeight : Continuous rootHeight :=
  ((continuous_iwasawaLog_apply ℚ 2 0).sub (continuous_iwasawaLog_apply ℚ 2 1)).comp
    (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2).continuous

theorem cutoff_isLocallyBoundedInvariant (t : ℝ) :
    ArthurTruncation.IsLocallyBoundedInvariant borel (cutoff t) := by
  refine ⟨?_, fun C _ => ⟨1, fun x _ => ?_⟩, fun b hb x => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const continuous_rootHeight.measurable)
      measurable_const measurable_const
  · unfold cutoff
    split_ifs <;> simp
  · simp only [cutoff, rootHeight_borel_mul hb]

/-- The exponent `λ = (3/2, -3/2)`. -/
def cutoffExponent : Fin 2 → ℝ := ![3 / 2, -3 / 2]

theorem cutoffExponent_gap :
    ∀ i j : Fin 2, j.val = i.val + 1 → 1 < cutoffExponent i - cutoffExponent j := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h
  norm_num [cutoffExponent]

theorem exp_two_mul_rootHeight (x : Points) :
    Real.exp (2 * rootHeight x) = iwasawaWeight ℚ 2 (fun j => cutoffExponent j + borelRho 2 j)
      (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2 x) := by
  rw [iwasawaWeight_eq_exp_sum, Fin.sum_univ_two]
  simp only [rootHeight, cutoffExponent, borelRho]
  congr 1
  norm_num
  ring

theorem exists_summable_majorant {C : Set Points} (hC : IsCompact C) :
    ∃ W : LeftCosetSpace (borel.subgroupOf principal) → ℝ, Summable W ∧
      ∀ c : LeftCosetSpace (borel.subgroupOf principal), ∀ x ∈ C,
        Real.exp (2 * rootHeight ((c.out : principal).val * x)) ≤ W c := by
  let s : Fin 2 → ℝ := fun j => cutoffExponent j + borelRho 2 j
  let e : LeftCosetSpace (borel.subgroupOf principal) ≃
      Quotient (QuotientGroup.rightRel ((BlockShape.singletons 2).parabolic ℚ)) :=
    GeneralLinearStandardFamily.parabolicCosetsEquiv (BlockShape.singletons 2)
  let w : Quotient (QuotientGroup.rightRel ((BlockShape.singletons 2).parabolic ℚ)) → ℝ :=
    fun q => iwasawaWeight ℚ 2 s (AdelicGL.rational ℚ 2 (Quotient.out q))
  have hw : Summable w := adelicBorelWeight_summable ℚ 2 cutoffExponent cutoffExponent_gap
  obtain ⟨M, -, hM⟩ := exists_iwasawaWeight_mul_le_of_isCompact ℚ 2 s
    (hC.image (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2).continuous)
  refine ⟨fun c => M * w (e c), (e.summable_iff.mpr hw).mul_left M, fun c x hx => ?_⟩
  let r := RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 c.out
  have hr : GeneralLinearGroupPoints.adelicHomeomorph ℚ 2 (c.out : principal).val =
      AdelicGL.rational ℚ 2 r :=
    (RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv ℚ 2 c.out).symm
  have hec : e c = Quotient.mk _ r := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  rw [exp_two_mul_rootHeight, map_mul]
  refine (hM _ _ ⟨x, hx, rfl⟩).trans (le_of_eq ?_)
  change M * iwasawaWeight ℚ 2 s _ = M * iwasawaWeight ℚ 2 s
    (AdelicGL.rational ℚ 2 (Quotient.out (e c)))
  rw [hec, iwasawaWeight_rational_out_mk, hr]

theorem finite_active {C : Set Points} {W : LeftCosetSpace (borel.subgroupOf principal) → ℝ}
    (hW : Summable W)
    (hb : ∀ c : LeftCosetSpace (borel.subgroupOf principal), ∀ x ∈ C,
      Real.exp (2 * rootHeight ((c.out : principal).val * x)) ≤ W c) (t : ℝ) :
    {c : LeftCosetSpace (borel.subgroupOf principal) |
      ∃ x ∈ C, cutoff t ((c.out : principal).val * x) ≠ 0}.Finite := by
  have hev := hW.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (2 * t)))
  refine (Filter.eventually_cofinite.mp hev).subset ?_
  rintro c ⟨x, hx, hc⟩
  have ht : t < rootHeight ((c.out : principal).val * x) := by
    by_contra h
    simp [cutoff, h] at hc
  exact not_lt.mpr ((Real.exp_le_exp.mpr (by linarith)).trans (hb c x hx))

/-- **The strict Borel cutoff for `GL₂`.** -/
theorem cutoffStatement : CutoffStatement := by
  unfold CutoffStatement
  intro Z X
  refine ⟨borel_le_principal, mem_borel_iff, continuous_rootHeight,
    fun b hb x => rootHeight_borel_mul hb x, fun z hz x => rootHeight_centre_mul hz x,
    cutoff_isLocallyBoundedInvariant, fun C hC => ?_⟩
  obtain ⟨W, hW, hb⟩ := exists_summable_majorant hC
  exact ⟨⟨W, hW, hb⟩, finite_active hW hb⟩

end Langlands.TraceFormula.GeometricKernel.GLTwo
