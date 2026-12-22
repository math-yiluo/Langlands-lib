import Langlands.TraceFormula.GeometricKernel.GLTwoGeometry
import Langlands.TraceFormula.GeometricKernel.GLTwoCutoffProof
import Langlands.Analysis.DiscreteProductSubgroupCounting
import Langlands.Global.PrincipalAdelesDiscreteProof
import Langlands.Global.AdelicGLBlockSiegel
import Langlands.Global.AdelicGLSplitCentreQuotient
import Langlands.Group.GL.SingleBlock

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal RestrictedProduct

set_option autoImplicit false

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme PrimitiveAdelicHeight
open Langlands.GeneralLinear (BlockShape upperTriangularSubgroup)

local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

local notation "E₂" => GeneralLinearGroupPoints.adelicHomeomorph ℚ 2


/-- The simple-root coordinate of the Iwasawa height on adelic matrices. -/
def matrixRootHeight (g : AdelicGL ℚ 2) : ℝ := iwasawaLog ℚ 2 g 0 - iwasawaLog ℚ 2 g 1

theorem rootHeight_eq (x : Points) : rootHeight x = matrixRootHeight (E₂ x) := rfl

theorem continuous_matrixRootHeight : Continuous matrixRootHeight :=
  (continuous_iwasawaLog_apply ℚ 2 0).sub (continuous_iwasawaLog_apply ℚ 2 1)

theorem iwasawaNorm_upperTriangular (i : Fin 2) (b : upperTriangularSubgroup 2 (Adeles ℚ)) :
    iwasawaNorm ℚ 2 i (b : AdelicGL ℚ 2) = upperTriangularNorm ℚ 2 i b := by
  simpa only [OneMemClass.coe_one, mul_one] using
    iwasawaNorm_borel_mul_compact ℚ 2 i b (1 : standardCompact ℚ 2)

theorem iwasawaLog_upperTriangular (i : Fin 2) (b : upperTriangularSubgroup 2 (Adeles ℚ)) :
    iwasawaLog ℚ 2 (b : AdelicGL ℚ 2) i =
      Real.log (((upperTriangularNorm ℚ 2 i b : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  simp only [iwasawaLog, iwasawaNorm_upperTriangular]

theorem iwasawaLog_upperTriangular_mul (i : Fin 2) (b : upperTriangularSubgroup 2 (Adeles ℚ))
    (g : AdelicGL ℚ 2) :
    iwasawaLog ℚ 2 ((b : AdelicGL ℚ 2) * g) i =
      iwasawaLog ℚ 2 (b : AdelicGL ℚ 2) i + iwasawaLog ℚ 2 g i := by
  simp only [iwasawaLog, iwasawaNorm_mul_left, iwasawaNorm_upperTriangular, Units.val_mul,
    NNReal.coe_mul]
  exact Real.log_mul (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
    (upperTriangularNorm ℚ 2 i b).ne_zero)).ne'
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (iwasawaNorm ℚ 2 i g).ne_zero)).ne'

theorem matrixRootHeight_upperTriangular_mul (b : upperTriangularSubgroup 2 (Adeles ℚ))
    (g : AdelicGL ℚ 2) :
    matrixRootHeight ((b : AdelicGL ℚ 2) * g) =
      matrixRootHeight (b : AdelicGL ℚ 2) + matrixRootHeight g := by
  simp only [matrixRootHeight, iwasawaLog_upperTriangular_mul]
  ring

/-- The diagonal `a(u)` as an element of the adelic Borel. -/
def rayBorel (u : ℝ) : upperTriangularSubgroup 2 (Adeles ℚ) :=
  borelDiagonal ℚ 2 (fun i => PositiveRealIdeles.full ℚ
    (PositiveRealTorus.expUnit (if i = 0 then u / 2 else -(u / 2))))

theorem adelicHomeomorph_ray (u : ℝ) : E₂ (ray u) = (rayBorel u : AdelicGL ℚ 2) := by
  simp only [ray, ContinuousMulEquiv.apply_symm_apply]
  rfl

theorem iwasawaLog_rayBorel (u : ℝ) (i : Fin 2) :
    iwasawaLog ℚ 2 (rayBorel u : AdelicGL ℚ 2) i = if i = 0 then u / 2 else -(u / 2) := by
  rw [iwasawaLog_upperTriangular]
  change Real.log (((IdeleAbsoluteValue.full ℚ (upperTriangularDiagonal ℚ 2
    (rayBorel u) i) : ℝ≥0ˣ) : ℝ≥0) : ℝ) = _
  simp only [rayBorel, upperTriangularDiagonal_borelDiagonal, PositiveRealIdeles.absoluteValue_full,
    Module.finrank_self, pow_one, PositiveRealTorus.log_expUnit]

theorem matrixRootHeight_rayBorel (u : ℝ) : matrixRootHeight (rayBorel u : AdelicGL ℚ 2) = u := by
  simp only [matrixRootHeight, iwasawaLog_rayBorel]
  norm_num

theorem continuous_ray : Continuous ray := by
  unfold ray
  refine (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2).symm.continuous.comp
    ((positiveDiagonal ℚ 2).continuous.comp ?_)
  exact continuous_ofAdd.comp (continuous_pi fun j => by split_ifs <;> fun_prop)

/-- Right translation by a compact set changes the root height by a bounded amount. -/
theorem exists_matrixRootHeight_mul_sub_le {K : Set (AdelicGL ℚ 2)} (hK : IsCompact K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ g k, k ∈ K → |matrixRootHeight (g * k) - matrixRootHeight g| ≤ c := by
  obtain ⟨M₁, hM₁, h₁⟩ := exists_iwasawaWeight_mul_le_of_isCompact ℚ 2 ![1, -1] hK
  obtain ⟨M₂, hM₂, h₂⟩ := exists_iwasawaWeight_mul_le_of_isCompact ℚ 2 ![-1, 1] hK
  have hw₁ (g : AdelicGL ℚ 2) : iwasawaWeight ℚ 2 ![1, -1] g = Real.exp (matrixRootHeight g) := by
    rw [iwasawaWeight_eq_exp_sum, Fin.sum_univ_two]
    simp only [matrixRootHeight, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  have hw₂ (g : AdelicGL ℚ 2) :
      iwasawaWeight ℚ 2 ![-1, 1] g = Real.exp (-matrixRootHeight g) := by
    rw [iwasawaWeight_eq_exp_sum, Fin.sum_univ_two]
    simp only [matrixRootHeight, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  refine ⟨max (|Real.log M₁|) (|Real.log M₂|), le_max_of_le_left (abs_nonneg _), ?_⟩
  intro g k hk
  have a₁ := h₁ g k hk
  have a₂ := h₂ g k hk
  rw [hw₁, hw₁] at a₁
  rw [hw₂, hw₂] at a₂
  have b₁ : matrixRootHeight (g * k) ≤ Real.log M₁ + matrixRootHeight g := by
    rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hM₁]
    exact a₁
  have b₂ : -matrixRootHeight (g * k) ≤ Real.log M₂ + -matrixRootHeight g := by
    rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hM₂]
    exact a₂
  rw [abs_le]
  constructor
  · have := le_abs_self (Real.log M₂)
    have := le_max_right (|Real.log M₁|) (|Real.log M₂|)
    linarith
  · have := le_abs_self (Real.log M₁)
    have := le_max_left (|Real.log M₁|) (|Real.log M₂|)
    linarith

private theorem unitsReal_pos (x : ℝ≥0ˣ) : 0 < ((x : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr x.ne_zero)

/-- The lower left entry of the standard compact is bounded at the infinite places. -/
theorem exists_standardCompact_entry_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (k : standardCompact ℚ 2) (v : InfinitePlace ℚ),
      ‖infiniteProjection ℚ v ((k : AdelicGL ℚ 2) 1 0)‖ ≤ M := by
  let value (v : InfinitePlace ℚ) (k : AdelicGL ℚ 2) := ‖infiniteProjection ℚ v (k 1 0)‖
  have hc : ∀ v, Continuous (value v) := fun v =>
    ((continuous_infiniteProjection ℚ v).comp (Units.continuous_val.matrix_elem 1 0)).norm
  have hcompact : IsCompact (⋃ v, value v '' (standardCompact ℚ 2 : Set (AdelicGL ℚ 2))) :=
    isCompact_iUnion fun v => (isCompact_standardCompact ℚ 2).image (hc v)
  obtain ⟨M, hM⟩ := hcompact.bddAbove
  exact ⟨max 1 M, le_max_left _ _, fun k v =>
    le_trans (hM (Set.mem_iUnion.mpr ⟨v, k, k.property, rfl⟩)) (le_max_right _ _)⟩

/-- The lower left entry of the standard compact is integral at the finite places. -/
theorem finiteProjection_standardCompact_entry_le_one (k : standardCompact ℚ 2)
    (v : FinitePlace ℚ) : ‖finiteProjection ℚ v ((k : AdelicGL ℚ 2) 1 0)‖ ≤ 1 := by
  have hk := (FiniteAdelicGL.mem_standardIntegral ℚ 2 (AdelicGL.finite ℚ 2 k)).mp
    ((mem_standardCompact_iff ℚ 2 k).mp k.property).2
  exact norm_le_one_of_mem (hk.1 1 0 v)

private theorem full_le_of_local_bounds (z : Ideles ℚ) {M : ℝ}
    (hfin : ∀ v, ‖finiteProjection ℚ v z.val‖ ≤ 1)
    (hinf : ∀ v, ‖infiniteProjection ℚ v z.val‖ ≤ M) :
    ((IdeleAbsoluteValue.full ℚ z : ℝ≥0) : ℝ) ≤ M ^ Module.finrank ℚ ℚ := by
  classical
  have hf : (∏ᶠ v, ‖z.val.2 v‖) ≤ 1 := by
    change (∏ᶠ v, ‖((ideleProductEquiv ℚ z).2).val v‖) ≤ 1
    rw [finprod_eq_prod _ (NumberField.FiniteAdeleRing.hasFiniteMulSupport_norm
      (ideleProductEquiv ℚ z).2)]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun v _ => hfin v)
  rw [IdeleAbsoluteValue.coe_full]
  calc
    _ ≤ (∏ v, ‖z.val.1 v‖ ^ v.mult) * 1 :=
      mul_le_mul_of_nonneg_left hf (Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ M ^ Module.finrank ℚ ℚ := by
      rw [mul_one, ← NumberField.InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hinf v) _)

/-- Away from the Borel, the product formula for the nonzero lower left entry of a rational
matrix bounds the root height of its product with an adelic upper triangular matrix. -/
theorem exists_matrixRootHeight_rational_mul_le :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (r : RationalGL ℚ 2), r 1 0 ≠ 0 →
      ∀ b : upperTriangularSubgroup 2 (Adeles ℚ),
        matrixRootHeight (AdelicGL.rational ℚ 2 r * b) ≤ c - matrixRootHeight b := by
  obtain ⟨M, hM, hbound⟩ := exists_standardCompact_entry_bound
  refine ⟨2 * Real.log M, by have := Real.log_nonneg hM; linarith, ?_⟩
  intro r hr b
  set g := AdelicGL.rational ℚ 2 r * (b : AdelicGL ℚ 2) with hgdef
  obtain ⟨b', k', hg, hb', hk'⟩ := exists_isStandardIwasawaFactorization ℚ 2 g
  let b₀ : upperTriangularSubgroup 2 (Adeles ℚ) := ⟨b', hb'⟩
  let k₀ : standardCompact ℚ 2 := ⟨k', hk'⟩
  have hb10 : (b : AdelicGL ℚ 2) 1 0 = 0 :=
    (GeneralLinear.mem_upperTriangularSubgroup_iff _).mp b.2 1 0 (by decide)
  have hb'10 : b' 1 0 = 0 :=
    (GeneralLinear.mem_upperTriangularSubgroup_iff _).mp hb' 1 0 (by decide)
  have hg10 : g 1 0 = algebraMap ℚ (Adeles ℚ) (r 1 0) * (b : AdelicGL ℚ 2) 0 0 := by
    rw [hgdef]
    change ((AdelicGL.rational ℚ 2 r).val * (b : AdelicGL ℚ 2).val) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hb10, mul_zero, add_zero]
    rfl
  have hg10' : g 1 0 = b' 1 1 * k' 1 0 := by
    rw [hg]
    change (b'.val * k'.val) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hb'10, zero_mul, zero_add]
  let t : Ideles ℚ := upperTriangularDiagonal ℚ 2 b₀ 1
  let z : Ideles ℚ := diagonalUnits ℚ (Units.mk0 (r 1 0) hr) *
    upperTriangularDiagonal ℚ 2 b 0 * t⁻¹
  have hz : z.val = k' 1 0 := by
    apply t.isUnit.mul_left_cancel
    have ht : t.val = b' 1 1 := rfl
    calc
      t.val * z.val = algebraMap ℚ (Adeles ℚ) (r 1 0) * (b : AdelicGL ℚ 2) 0 0 := by
        change t.val * ((algebraMap ℚ (Adeles ℚ) (r 1 0) * (b : AdelicGL ℚ 2) 0 0) *
          (t⁻¹).val) = _
        rw [mul_comm, mul_assoc, Units.inv_mul, mul_one]
      _ = t.val * k' 1 0 := by rw [← hg10, hg10', ht]
  have hfull : IdeleAbsoluteValue.full ℚ z =
      upperTriangularNorm ℚ 2 0 b * (iwasawaNorm ℚ 2 1 g)⁻¹ := by
    have h1 : iwasawaNorm ℚ 2 1 g = upperTriangularNorm ℚ 2 1 b₀ := by
      rw [hg]
      exact iwasawaNorm_borel_mul_compact ℚ 2 1 b₀ k₀
    rw [h1]
    simp only [z, map_mul, map_inv, IdeleAbsoluteValue.full_diagonalUnits, one_mul]
    rfl
  have hzle : ((IdeleAbsoluteValue.full ℚ z : ℝ≥0) : ℝ) ≤ M := by
    have := full_le_of_local_bounds z
      (fun v => hz ▸ finiteProjection_standardCompact_entry_le_one k₀ v)
      (fun v => hz ▸ hbound k₀ v)
    simpa only [Module.finrank_self, pow_one] using this
  have hdet : iwasawaNorm ℚ 2 0 g * iwasawaNorm ℚ 2 1 g =
      upperTriangularNorm ℚ 2 0 b * upperTriangularNorm ℚ 2 1 b := by
    have h₁ := prod_iwasawaNorm ℚ 2 g
    have h₂ := prod_iwasawaNorm ℚ 2 (b : AdelicGL ℚ 2)
    rw [Fin.prod_univ_two] at h₁ h₂
    rw [iwasawaNorm_upperTriangular, iwasawaNorm_upperTriangular] at h₂
    rw [h₁, h₂, hgdef, map_mul, AdelicBlockDeterminantCharacter.determinantNorm_rational, one_mul]
  set n0 := ((iwasawaNorm ℚ 2 0 g : ℝ≥0ˣ) : ℝ≥0)
  set n1 := ((iwasawaNorm ℚ 2 1 g : ℝ≥0ˣ) : ℝ≥0)
  set p0 := ((upperTriangularNorm ℚ 2 0 b : ℝ≥0ˣ) : ℝ≥0)
  set p1 := ((upperTriangularNorm ℚ 2 1 b : ℝ≥0ˣ) : ℝ≥0)
  have hn0 : 0 < (n0 : ℝ) := unitsReal_pos _
  have hn1 : 0 < (n1 : ℝ) := unitsReal_pos _
  have hp0 : 0 < (p0 : ℝ) := unitsReal_pos _
  have hp1 : 0 < (p1 : ℝ) := unitsReal_pos _
  have hdetR : (n0 : ℝ) * n1 = p0 * p1 := by
    have := congrArg (fun x : ℝ≥0ˣ => ((x : ℝ≥0) : ℝ)) hdet
    simpa only [Units.val_mul, NNReal.coe_mul] using this
  have hzR : (p0 : ℝ) * (n1 : ℝ)⁻¹ ≤ M := by
    rw [hfull] at hzle
    simpa only [Units.val_mul, NNReal.coe_mul, Units.val_inv_eq_inv_val, NNReal.coe_inv]
      using hzle
  have hlog1 : Real.log p0 - Real.log n1 ≤ Real.log M := by
    rw [← Real.log_div hp0.ne' hn1.ne']
    exact Real.log_le_log (div_pos hp0 hn1) (by rwa [div_eq_mul_inv])
  have hlog2 : Real.log n0 + Real.log n1 = Real.log p0 + Real.log p1 := by
    rw [← Real.log_mul hn0.ne' hn1.ne', ← Real.log_mul hp0.ne' hp1.ne', hdetR]
  have hgH : matrixRootHeight g = Real.log n0 - Real.log n1 := rfl
  have hbH : matrixRootHeight (b : AdelicGL ℚ 2) = Real.log p0 - Real.log p1 := by
    simp only [matrixRootHeight, iwasawaLog_upperTriangular]
    rfl
  rw [hgH, hbH]
  linarith

/-- A `2 × 2` invertible matrix with vanishing lower-left entry is upper triangular. -/
theorem mem_upperTriangularSubgroup_of_entry {R : Type*} [CommRing R]
    (g : Langlands.GeneralLinear 2 R) (h : g 1 0 = 0) : g ∈ upperTriangularSubgroup 2 R := by
  rw [GeneralLinear.mem_upperTriangularSubgroup_iff]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h
  · exact absurd hij (by decide)

/-- A rational point outside the Borel has nonzero lower-left entry. -/
theorem rationalSubgroupEquiv_entry_ne_zero {g : principal} (hg : g.val ∉ borel) :
    RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 g 1 0 ≠ 0 := fun h =>
  hg ((mem_borel_iff g).mpr (mem_upperTriangularSubgroup_of_entry _ h))

/-- The adelic image of a rational point. -/
theorem adelicHomeomorph_principal (g : principal) :
    E₂ g.val = AdelicGL.rational ℚ 2 (RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 g) :=
  (RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv ℚ 2 g).symm

/-- The upper triangular left factor of a Siegel decomposition, as an element of the
adelic upper triangular group. -/
def siegelLeft (b : Points) (hb : (E₂ b).val 1 0 = 0) : upperTriangularSubgroup 2 (Adeles ℚ) :=
  ⟨E₂ b, mem_upperTriangularSubgroup_of_entry _ hb⟩

/-- Root height of a Siegel decomposition `b * ray u * k`. -/
theorem rootHeight_siegel (b k : Points) (hb : (E₂ b).val 1 0 = 0) (u : ℝ) :
    rootHeight (b * ray u * k) = rootHeight b + u + rootHeight k := by
  rw [rootHeight_eq, map_mul, map_mul, adelicHomeomorph_ray, mul_assoc]
  have h := matrixRootHeight_upperTriangular_mul (siegelLeft b hb)
    ((rayBorel u : AdelicGL ℚ 2) * E₂ k)
  rw [matrixRootHeight_upperTriangular_mul (rayBorel u), matrixRootHeight_rayBorel] at h
  rw [show E₂ b = (siegelLeft b hb : AdelicGL ℚ 2) from rfl, h, rootHeight_eq, rootHeight_eq]
  exact (add_assoc _ _ _).symm

/-- Height estimates on a Siegel set: the root height is the diagonal parameter up to a
bounded error, and rational points outside the Borel move it to height at most `L - u`. -/
theorem exists_siegel_height_bounds {C : Set Points} (hC : IsCompact C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : ℝ) (x : Points), InSiegel C u x →
      |rootHeight x - u| ≤ L ∧
        ∀ g : principal, g.val ∉ borel → rootHeight (g.val * x) ≤ L - u := by
  obtain ⟨c, hc0, hc⟩ := exists_matrixRootHeight_mul_sub_le
    (hC.image (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2).continuous)
  obtain ⟨c', hc'0, hc'⟩ := exists_matrixRootHeight_rational_mul_le
  obtain ⟨L₀, hL₀⟩ := hC.exists_bound_of_continuousOn
    (continuous_matrixRootHeight.comp
      (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2).continuous).continuousOn
  set L₁ := max L₀ 0
  have hL₁ : ∀ x ∈ C, |rootHeight x| ≤ L₁ := fun x hx =>
    le_trans ((Real.norm_eq_abs (rootHeight x)).symm.le.trans (hL₀ x hx)) (le_max_left _ _)
  refine ⟨max (2 * L₁) (L₁ + c + c'), le_trans (by positivity) (le_max_left _ _), ?_⟩
  rintro u x ⟨b, hbC, k, hkC, hb, rfl⟩
  have hbH := abs_le.mp (hL₁ b hbC)
  have hkH := abs_le.mp (hL₁ k hkC)
  refine ⟨?_, fun g hg => ?_⟩
  · rw [rootHeight_siegel b k hb u, abs_le]
    constructor <;> linarith [le_max_left (2 * L₁) (L₁ + c + c')]
  · have hr := rationalSubgroupEquiv_entry_ne_zero hg
    let b' : upperTriangularSubgroup 2 (Adeles ℚ) := siegelLeft b hb * rayBorel u
    have hb'H : matrixRootHeight (b' : AdelicGL ℚ 2) = rootHeight b + u := by
      change matrixRootHeight ((siegelLeft b hb : AdelicGL ℚ 2) * (rayBorel u : AdelicGL ℚ 2)) = _
      rw [matrixRootHeight_upperTriangular_mul, matrixRootHeight_rayBorel]
      rfl
    have hD := hc' _ hr b'
    have hA := abs_le.mp (hc (AdelicGL.rational ℚ 2
      (RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 g) * b') (E₂ k) ⟨k, hkC, rfl⟩)
    have heq : rootHeight (g.val * (b * ray u * k)) = matrixRootHeight
        (AdelicGL.rational ℚ 2 (RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 g) *
          (b' : AdelicGL ℚ 2) * E₂ k) := by
      rw [rootHeight_eq, map_mul, map_mul, map_mul, adelicHomeomorph_principal,
        adelicHomeomorph_ray,
        show (b' : AdelicGL ℚ 2) = E₂ b * (rayBorel u : AdelicGL ℚ 2) from rfl]
      simp only [mul_assoc]
    rw [heq]
    linarith [le_max_right (2 * L₁) (L₁ + c + c')]

/-- The block shape of `GL₂` with a single block of size two. -/
def oneBlock : BlockShape 2 := ⟨1, fun _ => 2, fun _ => by norm_num, by simp⟩

/-- A positive diagonal is a positive central scalar times `a(x₀ - x₁)`. -/
theorem positiveDiagonal_eq_scalar_mul_ray (x : Fin 2 → ℝ) :
    positiveDiagonal ℚ 2 (Multiplicative.ofAdd x) =
      AdelicGL.scalar ℚ 2 (PositiveRealIdeles.full ℚ
        (PositiveRealTorus.expUnit ((x 0 + x 1) / 2))) * E₂ (ray (x 0 - x 1)) := by
  have hx : Multiplicative.ofAdd x =
      Multiplicative.ofAdd (fun _ : Fin 2 => (x 0 + x 1) / 2) *
        Multiplicative.ofAdd
          (fun j : Fin 2 => if j = 0 then (x 0 - x 1) / 2 else -((x 0 - x 1) / 2)) := by
    rw [← ofAdd_add]
    congr 1
    funext j
    fin_cases j
    · simp only [Pi.add_apply]
      norm_num
      ring
    · simp only [Pi.add_apply]
      norm_num
      ring
  rw [hx, map_mul]
  congr 1
  simp only [ray, ContinuousMulEquiv.apply_symm_apply]

/-- Siegel covering: every adelic point is moved into a fixed Siegel set by an element of
the positive centre times the rational points. -/
theorem exists_siegel_covering :
    ∃ (C : Set Points) (u₀ : ℝ), IsCompact C ∧
      ∀ x : Points, ∃ h ∈ RestrictionSplitCentre.canonicalRationalSubgroup ℚ group,
        ∃ u ≥ u₀, InSiegel C u (h * x) := by
  obtain ⟨L, R, t, hL, hR, hLB, -, hrep⟩ := exists_rational_parabolic_blockSiegel ℚ oneBlock
  refine ⟨(E₂).symm '' (L ∪ R), -t, (hL.union hR).image (E₂).symm.continuous, fun x => ?_⟩
  obtain ⟨δ, l, k, v, hl, hk, hv, heq, -⟩ := hrep (E₂ x)
  set a := PositiveRealIdeles.full ℚ (PositiveRealTorus.expUnit ((v 0 + v 1) / 2)) with ha
  let h : Points := (E₂).symm (AdelicGL.scalar ℚ 2 a⁻¹ * AdelicGL.rational ℚ 2 δ.val)
  have hH : h ∈ RestrictionSplitCentre.canonicalRationalSubgroup ℚ group := by
    have hmem : E₂ h ∈ AdelicGL.splitCentreRationalSubgroup ℚ 2 := by
      rw [ContinuousMulEquiv.apply_symm_apply]
      refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ?_) (Subgroup.mem_sup_right ⟨δ.val, rfl⟩)
      exact ⟨a⁻¹, ⟨(PositiveRealTorus.expUnit ((v 0 + v 1) / 2))⁻¹,
        map_inv (PositiveRealIdeles.full ℚ) _⟩, rfl⟩
    rw [← GeneralLinearGroupPoints.map_canonicalRationalSubgroup ℚ 2 (by norm_num)] at hmem
    obtain ⟨h', hh', hEq⟩ := hmem
    rwa [(E₂).injective hEq] at hh'
  refine ⟨h, hH, v 0 - v 1, ?_, ?_⟩
  · let i₀ : Fin oneBlock.length := ⟨0, by decide⟩
    have hc := hv i₀ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
    have h0 : oneBlock.index i₀ ⟨0, by decide⟩ = 0 :=
      Fin.ext (oneBlock.singleBlock_index_val rfl i₀ _)
    have h1 : oneBlock.index i₀ ⟨1, by decide⟩ = 1 :=
      Fin.ext (oneBlock.singleBlock_index_val rfl i₀ _)
    rw [h0, h1] at hc
    change -t ≤ v 0 - v 1
    linarith
  · refine ⟨(E₂).symm l, ⟨l, Or.inl hl, rfl⟩, (E₂).symm k, ⟨k, Or.inr hk, rfl⟩, ?_, ?_⟩
    · rw [ContinuousMulEquiv.apply_symm_apply]
      exact (GeneralLinear.mem_upperTriangularSubgroup_iff _).mp (hLB hl) 1 0 (by decide)
    · apply (E₂).injective
      have hc : l * AdelicGL.scalar ℚ 2 a = AdelicGL.scalar ℚ 2 a * l :=
        (AdelicGL.scalar_commute ℚ 2 a l).eq.symm
      rw [map_mul, map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply,
        ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply, mul_assoc, heq,
        positiveDiagonal_eq_scalar_mul_ray, ← ha, ← mul_assoc l, hc, map_inv]
      simp only [mul_assoc, inv_mul_cancel_left]

/-! ### Counting rationals with bounded archimedean size and compact finite part -/

/-- The rationals embedded diagonally in `ℝ × 𝔸_f`. -/
def rationalPairs : AddSubgroup (ℝ × FiniteAdeles ℚ) :=
  ((Rat.castHom ℝ).toAddMonoidHom.prod
    (algebraMap ℚ (FiniteAdeles ℚ)).toAddMonoidHom).range

theorem rationalPairs_discreteTopology : DiscreteTopology rationalPairs := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  refine isOpen_induced_iff.mpr ⟨Metric.ball (0 : ℝ) 1 ×ˢ
    {f : FiniteAdeles ℚ | ∀ v : FinitePlace ℚ, f v ∈ v.adicCompletionIntegers ℚ},
    Metric.isOpen_ball.prod (RestrictedProduct.isOpen_forall_mem
      (fun v : FinitePlace ℚ ↦ Valued.isOpen_valuationSubring _)), ?_⟩
  ext ⟨_, q, rfl⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hq : q = 0 := by
      refine eq_zero_of_forall_mem_adicCompletionIntegers_of_forall_lt_one ℚ
        (fun v ↦ h₂ v) (fun w ↦ ?_)
      rw [Rat.infinitePlace_apply, Rat.cast_abs]
      have h : ‖(q : ℝ)‖ < 1 := mem_ball_zero_iff.mp h₁
      rwa [Real.norm_eq_abs] at h
    subst hq
    ext <;> simp
  · intro h
    have h' := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero] at h'
    rw [h']
    exact ⟨Metric.mem_ball_self one_pos, fun v ↦ (v.adicCompletionIntegers ℚ).zero_mem⟩

/-- Rationals of archimedean size at most `R` whose finite adelic image lies in a fixed
compact set: finitely many, at most linearly many in `R`. -/
theorem exists_rational_count {K : Set (FiniteAdeles ℚ)} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 ≤ R →
      {q : ℚ | |(q : ℝ)| ≤ R ∧ algebraMap ℚ (FiniteAdeles ℚ) q ∈ K}.Finite ∧
      ({q : ℚ | |(q : ℝ)| ≤ R ∧ algebraMap ℚ (FiniteAdeles ℚ) q ∈ K}.ncard : ℝ) ≤
        B * (1 + R) := by
  have := rationalPairs_discreteTopology
  have : T2Space (FiniteAdeles ℚ) := inferInstanceAs (T2Space (Πʳ v : FinitePlace ℚ,
    [FiniteCompletion ℚ v, v.adicCompletionIntegers ℚ]))
  obtain ⟨B, hB, hcount⟩ :=
    Langlands.Analysis.discreteProductSubgroupCounting rationalPairs K hK
  refine ⟨B, hB, fun R hR => ?_⟩
  obtain ⟨hfin, hcard⟩ := hcount R hR
  let f : ℚ → ℝ × FiniteAdeles ℚ := fun q => ((q : ℝ), algebraMap ℚ (FiniteAdeles ℚ) q)
  have hinj : Function.Injective f := fun a b h => by
    have : (a : ℝ) = b := congrArg Prod.fst h
    exact_mod_cast this
  have himg : f '' {q : ℚ | |(q : ℝ)| ≤ R ∧ algebraMap ℚ (FiniteAdeles ℚ) q ∈ K} =
      (rationalPairs : Set (ℝ × FiniteAdeles ℚ)) ∩ (Metric.closedBall (0 : ℝ) R ×ˢ K) := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨q, ⟨hq₁, hq₂⟩, hq⟩
      refine ⟨⟨q, hq⟩, ?_⟩
      simp only [f, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact hq₁), hq₂⟩
    · rintro ⟨⟨q, hq⟩, h₁, h₂⟩
      refine ⟨q, ⟨?_, ?_⟩, hq⟩
      · have h := mem_closedBall_zero_iff.mp h₁
        have ha : a = (q : ℝ) := (congrArg Prod.fst hq).symm
        rw [ha, Real.norm_eq_abs] at h
        exact h
      · have hb : b = algebraMap ℚ (FiniteAdeles ℚ) q := (congrArg Prod.snd hq).symm
        rw [← hb]
        exact h₂
  rw [Module.finrank_self, pow_one] at hcard
  rw [← himg] at hfin hcard
  exact ⟨Set.Finite.of_finite_image hfin hinj.injOn,
    by rwa [Set.ncard_image_of_injective _ hinj] at hcard⟩

/-! ### Adelic entry bounds -/

theorem norm_infiniteProjection_algebraMap (v : InfinitePlace ℚ) (q : ℚ) :
    ‖infiniteProjection ℚ v (algebraMap ℚ (Adeles ℚ) q)‖ = |(q : ℝ)| := by
  change ‖(algebraMap ℚ (Adeles ℚ) q).1 v‖ = _
  simp [WithAbs.norm_toAbs_eq]
  rw [← Rat.cast_abs]
  exact Rat.infinitePlace_apply v q

theorem exists_infiniteProjection_bound {X : Type*} [TopologicalSpace X] {Θ : Set X}
    (hΘ : IsCompact Θ) {f : X → Adeles ℚ} (hf : Continuous f) (v : InfinitePlace ℚ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ θ ∈ Θ, ‖infiniteProjection ℚ v (f θ)‖ ≤ A := by
  obtain ⟨A, hA⟩ := hΘ.exists_bound_of_continuousOn
    ((continuous_infiniteProjection ℚ v).comp hf).norm.continuousOn
  exact ⟨max A 0, le_max_right _ _, fun θ hθ =>
    le_trans (by simpa only [Function.comp_apply, norm_norm] using hA θ hθ) (le_max_left _ _)⟩

theorem continuous_entry (i j : Fin 2) :
    Continuous fun g : AdelicGL ℚ 2 => (g : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) i j :=
  Units.continuous_val.matrix_elem i j

/-! ### Entries of a rational point between two Siegel points -/

/-- Entries of `P * Y * Q` for `2 × 2` matrices with `P`, `Q` and the product upper
triangular and with unit diagonal entries `P 1 1`, `Q 0 0`. -/
theorem upperTriangular_triple_entries {R : Type*} [CommRing R]
    (P Y Q : Matrix (Fin 2) (Fin 2) R) (hP : P 1 0 = 0) (hQ : Q 1 0 = 0)
    (hP₁ : IsUnit (P 1 1)) (hQ₀ : IsUnit (Q 0 0)) (h : (P * Y * Q) 1 0 = 0) :
    (P * Y * Q) 0 0 = P 0 0 * Y 0 0 * Q 0 0 ∧ (P * Y * Q) 1 1 = P 1 1 * Y 1 1 * Q 1 1 ∧
      (P * Y * Q) 0 1 =
        P 0 0 * Y 0 0 * Q 0 1 + P 0 0 * Y 0 1 * Q 1 1 + P 0 1 * Y 1 1 * Q 1 1 := by
  have hY : Y 1 0 = 0 := by
    have h' : P 1 1 * Y 1 0 * Q 0 0 = 0 := by
      rw [← h]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hP, hQ]
      ring
    exact hP₁.mul_right_eq_zero.mp (hQ₀.mul_left_eq_zero.mp h')
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hP, hQ, hY]
    ring

/-- Entries of a diagonal conjugate of a `2 × 2` matrix. -/
theorem diagonal_conj_apply {R : Type*} [CommRing R] (α β : Fin 2 → R)
    (N : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (Matrix.diagonal α * N * Matrix.diagonal β) i j = α i * N i j * β j := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The adele of a positive real number `e^s` placed at the infinite place. -/
def fullExp (s : ℝ) : Adeles ℚ :=
  ((PositiveRealIdeles.full ℚ (PositiveRealTorus.expUnit s) : Ideles ℚ) : Adeles ℚ)

theorem fullExp_add (s t : ℝ) : fullExp (s + t) = fullExp s * fullExp t := by
  have h : PositiveRealTorus.expUnit (s + t) =
      PositiveRealTorus.expUnit s * PositiveRealTorus.expUnit t := by
    apply Units.ext
    apply NNReal.eq
    exact Real.exp_add s t
  simp only [fullExp, h, map_mul, Units.val_mul]

theorem fullExp_zero : fullExp 0 = 1 := by
  have h : PositiveRealTorus.expUnit 0 = 1 := by
    apply Units.ext
    apply NNReal.eq
    exact Real.exp_zero
  simp only [fullExp, h, map_one, Units.val_one]

theorem fullExp_finite (s : ℝ) : (fullExp s).2 = 1 := rfl

theorem norm_infiniteProjection_fullExp (v : InfinitePlace ℚ) (s : ℝ) :
    ‖infiniteProjection ℚ v (fullExp s)‖ = Real.exp s :=
  PositiveRealIdeles.norm_full_infinite_value ℚ v _

theorem positiveDiagonal_val (w : Multiplicative (Fin 2 → ℝ)) :
    (positiveDiagonal ℚ 2 w : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) =
      Matrix.diagonal fun i => fullExp (w.toAdd i) := rfl

/-- Parameter triples: a left upper triangular factor, a middle factor and the inverse of a
right upper triangular factor. -/
abbrev Triple := AdelicGL ℚ 2 × AdelicGL ℚ 2 × AdelicGL ℚ 2

/-- The diagonal entry `(0, 0)` of the product of a triple of upper triangular matrices. -/
def entry00 (θ : Triple) : Adeles ℚ := θ.1 0 0 * θ.2.1 0 0 * θ.2.2 0 0

/-- The diagonal entry `(1, 1)` of the product of a triple of upper triangular matrices. -/
def entry11 (θ : Triple) : Adeles ℚ := θ.1 1 1 * θ.2.1 1 1 * θ.2.2 1 1

/-- The part of the `(0, 1)` entry not involving the middle off-diagonal entry. -/
def entry01a (θ : Triple) : Adeles ℚ :=
  θ.1 0 0 * θ.2.1 0 0 * θ.2.2 0 1 + θ.1 0 1 * θ.2.1 1 1 * θ.2.2 1 1

/-- The part of the `(0, 1)` entry through the middle off-diagonal entry. -/
def entry01b (θ : Triple) : Adeles ℚ := θ.1 0 0 * θ.2.1 0 1 * θ.2.2 1 1

private theorem continuous_entry_fst (i j : Fin 2) :
    Continuous fun θ : Triple => (θ.1 : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) i j :=
  (continuous_entry i j).comp continuous_fst

private theorem continuous_entry_snd_fst (i j : Fin 2) :
    Continuous fun θ : Triple => (θ.2.1 : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) i j :=
  (continuous_entry i j).comp (continuous_fst.comp continuous_snd)

private theorem continuous_entry_snd_snd (i j : Fin 2) :
    Continuous fun θ : Triple => (θ.2.2 : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) i j :=
  (continuous_entry i j).comp (continuous_snd.comp continuous_snd)

theorem continuous_entry00 : Continuous entry00 :=
  ((continuous_entry_fst 0 0).mul (continuous_entry_snd_fst 0 0)).mul
    (continuous_entry_snd_snd 0 0)

theorem continuous_entry11 : Continuous entry11 :=
  ((continuous_entry_fst 1 1).mul (continuous_entry_snd_fst 1 1)).mul
    (continuous_entry_snd_snd 1 1)

theorem continuous_entry01a : Continuous entry01a :=
  (((continuous_entry_fst 0 0).mul (continuous_entry_snd_fst 0 0)).mul
    (continuous_entry_snd_snd 0 1)).add
  (((continuous_entry_fst 0 1).mul (continuous_entry_snd_fst 1 1)).mul
    (continuous_entry_snd_snd 1 1))

theorem continuous_entry01b : Continuous entry01b :=
  ((continuous_entry_fst 0 0).mul (continuous_entry_snd_fst 0 1)).mul
    (continuous_entry_snd_snd 1 1)

/-- The compact set of middle factors `k₁ d k₂⁻¹`. -/
def middleSet (C D : Set Points) : Set (AdelicGL ℚ 2) :=
  (fun p : Points × Points × Points => E₂ p.1 * E₂ p.2.1 * (E₂ p.2.2)⁻¹) '' (C ×ˢ D ×ˢ C)

/-- The compact parameter set of triples. -/
def tripleSet (C D : Set Points) : Set Triple :=
  (E₂ '' C) ×ˢ middleSet C D ×ˢ ((fun g => g⁻¹) '' (E₂ '' C))

theorem isCompact_tripleSet {C D : Set Points} (hC : IsCompact C) (hD : IsCompact D) :
    IsCompact (tripleSet C D) := by
  have hE : Continuous E₂ := (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2).continuous
  have hKC : IsCompact (E₂ '' C) := hC.image hE
  refine hKC.prod (IsCompact.prod ?_ (hKC.image continuous_inv))
  exact (hC.prod (hD.prod hC)).image (((hE.comp continuous_fst).mul
    (hE.comp (continuous_fst.comp continuous_snd))).mul
      (hE.comp (continuous_snd.comp continuous_snd)).inv)

/-- Points of the positive centre are central. -/
theorem centre_commute {z : Points} (hz : z ∈ RestrictionSplitCentre.canonicalSubgroup ℚ group)
    (w : Points) : z * w = w * z := by
  obtain ⟨a, -, ha⟩ := (GeneralLinearGroupPoints.mem_splitCentre_iff ℚ 2 (by norm_num) z).mpr hz
  apply (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2).injective
  rw [map_mul, map_mul]
  have ha' : E₂ z = AdelicGL.scalar ℚ 2 a := ha.symm
  rw [ha']
  exact AdelicGL.scalar_commute ℚ 2 a _

/-- Entries of a Borel rational point `γ` with `z x⁻¹ γ y ∈ D` for Siegel points `x`, `y`:
up to the inverse of the positive central scalar `t`, they are given by a parameter triple,
with the off-diagonal middle entry scaled by `e^u`. -/
theorem siegel_entries {C D : Set Points} {u : ℝ} {x y : Points} (hx : InSiegel C u x)
    (hy : InSiegel C u y) {g : principal} (hg : g.val ∈ borel) {z : Points}
    (hz : z ∈ RestrictionSplitCentre.canonicalSubgroup ℚ group)
    (hzd : z * (x⁻¹ * g.val * y) ∈ D) :
    ∃ θ ∈ tripleSet C D, ∃ t : ℝ≥0ˣ,
      ((t : ℝ≥0) : ℝ) ^ 2 =
        ((AdelicBlockDeterminantCharacter.determinantNorm ℚ 2 (θ.1 * θ.2.1 * θ.2.2) : ℝ≥0) : ℝ) ∧
      let c : Adeles ℚ := (((PositiveRealIdeles.full ℚ t)⁻¹ : Ideles ℚ) : Adeles ℚ)
      let r := RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 g
      algebraMap ℚ (Adeles ℚ) (r 0 0) = c * entry00 θ ∧
      algebraMap ℚ (Adeles ℚ) (r 1 1) = c * entry11 θ ∧
      algebraMap ℚ (Adeles ℚ) (r 0 1) = c * (entry01a θ + fullExp u * entry01b θ) := by
  obtain ⟨b₁, hb₁, k₁, hk₁, hb₁0, rfl⟩ := hx
  obtain ⟨b₂, hb₂, k₂, hk₂, hb₂0, rfl⟩ := hy
  set d := z * ((b₁ * ray u * k₁)⁻¹ * g.val * (b₂ * ray u * k₂)) with hd
  obtain ⟨a, ⟨t, rfl⟩, ha⟩ :=
    (GeneralLinearGroupPoints.mem_splitCentre_iff ℚ 2 (by norm_num) z).mpr hz
  have ha' : E₂ z = AdelicGL.scalar ℚ 2 (PositiveRealIdeles.full ℚ t) := ha.symm
  set A := E₂ (ray u) with hA
  set N := E₂ k₁ * E₂ d * (E₂ k₂)⁻¹ with hN
  let θ : Triple := (E₂ b₁, N, (E₂ b₂)⁻¹)
  have hθ : θ ∈ tripleSet C D :=
    ⟨⟨b₁, hb₁, rfl⟩, ⟨(k₁, d, k₂), ⟨hk₁, hzd, hk₂⟩, rfl⟩, ⟨E₂ b₂, ⟨b₂, hb₂, rfl⟩, rfl⟩⟩
  have hgd : g.val = z⁻¹ * ((b₁ * ray u * k₁) * d * (b₂ * ray u * k₂)⁻¹) := by
    rw [hd, ← mul_assoc (b₁ * ray u * k₁) z, ← centre_commute hz (b₁ * ray u * k₁)]
    group
  have hE : E₂ g.val = (AdelicGL.scalar ℚ 2 (PositiveRealIdeles.full ℚ t))⁻¹ *
      (E₂ b₁ * (A * N * A⁻¹) * (E₂ b₂)⁻¹) := by
    rw [hgd]
    simp only [map_mul, map_inv, ha', hN, hA]
    group
  refine ⟨θ, hθ, t, ?_, ?_⟩
  · have h1 : AdelicBlockDeterminantCharacter.determinantNorm ℚ 2 (E₂ g.val) = 1 := by
      rw [adelicHomeomorph_principal, AdelicBlockDeterminantCharacter.determinantNorm_rational]
    rw [hE, map_mul, map_inv, AdelicBlockDeterminantCharacter.determinantNorm_scalar,
      PositiveRealIdeles.absoluteValue_full, map_mul, map_mul, map_mul, map_mul, map_inv,
      mul_comm (AdelicBlockDeterminantCharacter.determinantNorm ℚ 2 A), mul_assoc _ _ (_⁻¹),
      mul_inv_cancel, mul_one, Module.finrank_self, pow_one] at h1
    have h2 := inv_mul_eq_one.mp h1
    have h3 := congrArg (fun w : ℝ≥0ˣ => ((w : ℝ≥0) : ℝ)) h2
    simp only [Units.val_pow_eq_pow_val, NNReal.coe_pow] at h3
    rw [h3]
    congr 2
    rw [map_mul (AdelicBlockDeterminantCharacter.determinantNorm ℚ 2) (θ.1 * θ.2.1) θ.2.2,
      map_mul (AdelicBlockDeterminantCharacter.determinantNorm ℚ 2) θ.1 θ.2.1]
  · intro c r
    let α : Fin 2 → Adeles ℚ := fun i => fullExp (if i = 0 then u / 2 else -(u / 2))
    let β : Fin 2 → Adeles ℚ := fun i => fullExp (-(if i = 0 then u / 2 else -(u / 2)))
    have hAval : ((A : AdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) =
        Matrix.diagonal α := by
      simp only [hA, ray, ContinuousMulEquiv.apply_symm_apply]
      rfl
    have hAinv : ((A⁻¹ : AdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) =
        Matrix.diagonal β := by
      simp only [hA, ray, ContinuousMulEquiv.apply_symm_apply, ← map_inv, ← ofAdd_neg]
      rfl
    set P : Matrix (Fin 2) (Fin 2) (Adeles ℚ) :=
      ((E₂ b₁ : AdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) with hPd
    set Q : Matrix (Fin 2) (Fin 2) (Adeles ℚ) :=
      (((E₂ b₂)⁻¹ : AdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) with hQd
    set Nm : Matrix (Fin 2) (Fin 2) (Adeles ℚ) :=
      ((N : AdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) with hNd
    have hEm : ((E₂ g.val : AdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) =
        Matrix.scalar (Fin 2) c * (P * (Matrix.diagonal α * Nm * Matrix.diagonal β) * Q) := by
      rw [hE, ← map_inv]
      simp only [Units.val_mul, hAval, hAinv]
      rfl
    have hrij : ∀ i j, algebraMap ℚ (Adeles ℚ) (r i j) =
        c * (P * (Matrix.diagonal α * Nm * Matrix.diagonal β) * Q) i j := by
      intro i j
      rw [show algebraMap ℚ (Adeles ℚ) (r i j) =
          ((E₂ g.val : AdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) i j by
        rw [adelicHomeomorph_principal]; rfl, hEm, Matrix.scalar_apply, Matrix.diagonal_mul]
    have hc : IsUnit c := ((PositiveRealIdeles.full ℚ t)⁻¹ : Ideles ℚ).isUnit
    have hr10 : r 1 0 = 0 :=
      (GeneralLinear.mem_upperTriangularSubgroup_iff _).mp ((mem_borel_iff g).mp hg) 1 0
        (by decide)
    have h10 : (P * (Matrix.diagonal α * Nm * Matrix.diagonal β) * Q) 1 0 = 0 := by
      have h := hrij 1 0
      rw [hr10, map_zero] at h
      exact hc.mul_right_eq_zero.mp h.symm
    have hQmem : (E₂ b₂)⁻¹ ∈ upperTriangularSubgroup 2 (Adeles ℚ) :=
      (upperTriangularSubgroup 2 (Adeles ℚ)).inv_mem (mem_upperTriangularSubgroup_of_entry _ hb₂0)
    have hQ10 : Q 1 0 = 0 :=
      (GeneralLinear.mem_upperTriangularSubgroup_iff _).mp hQmem 1 0 (by decide)
    have hP₁ : IsUnit (P 1 1) := (upperTriangularDiagonal ℚ 2 (siegelLeft b₁ hb₁0) 1).isUnit
    have hQ₀ : IsUnit (Q 0 0) := (upperTriangularDiagonal ℚ 2 ⟨_, hQmem⟩ 0).isUnit
    obtain ⟨e00, e11, e01⟩ := upperTriangular_triple_entries P _ Q hb₁0 hQ10 hP₁ hQ₀ h10
    have hαβ0 : α 0 * β 0 = 1 := by
      show fullExp (u / 2) * fullExp (-(u / 2)) = 1
      rw [← fullExp_add, add_neg_cancel, fullExp_zero]
    have hαβ1 : α 1 * β 1 = 1 := by
      show fullExp (-(u / 2)) * fullExp (-(-(u / 2))) = 1
      rw [← fullExp_add, add_neg_cancel, fullExp_zero]
    have hαβ01 : α 0 * β 1 = fullExp u := by
      show fullExp (u / 2) * fullExp (-(-(u / 2))) = fullExp u
      rw [← fullExp_add]
      congr 1
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hrij, e00, diagonal_conj_apply]
      show _ = c * (P 0 0 * Nm 0 0 * Q 0 0)
      linear_combination (c * P 0 0 * Nm 0 0 * Q 0 0) * hαβ0
    · rw [hrij, e11, diagonal_conj_apply]
      show _ = c * (P 1 1 * Nm 1 1 * Q 1 1)
      linear_combination (c * P 1 1 * Nm 1 1 * Q 1 1) * hαβ1
    · rw [hrij, e01]
      simp only [diagonal_conj_apply]
      show _ = c * ((P 0 0 * Nm 0 0 * Q 0 1 + P 0 1 * Nm 1 1 * Q 1 1) +
        fullExp u * (P 0 0 * Nm 0 1 * Q 1 1))
      linear_combination (c * P 0 0 * Nm 0 0 * Q 0 1) * hαβ0 +
        (c * P 0 0 * Nm 0 1 * Q 1 1) * hαβ01 + (c * P 0 1 * Nm 1 1 * Q 1 1) * hαβ1

/-! ### The sharp support count -/

/-- Borel separation: for large `u`, a rational point linking two Siegel points through the
positive centre and a compact set lies in the Borel. -/
theorem exists_siegel_borel {C D : Set Points} (hC : IsCompact C) (hD : IsCompact D) :
    ∃ u₁ : ℝ, 0 ≤ u₁ ∧ ∀ u ≥ u₁, ∀ x y : Points, InSiegel C u x → InSiegel C u y →
      ∀ g : principal, (∃ z ∈ RestrictionSplitCentre.canonicalSubgroup ℚ group,
        z * (x⁻¹ * g.val * y) ∈ D) → g.val ∈ borel := by
  obtain ⟨L, hL0, hL⟩ := exists_siegel_height_bounds hC
  obtain ⟨c, hc0, hc⟩ := exists_matrixRootHeight_mul_sub_le
    (hD.image (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2).continuous)
  refine ⟨L + c + 1, by positivity, fun u hu x y hx hy g ⟨z, hz, hzd⟩ => ?_⟩
  by_contra hg
  have h1 := (hL u y hy).2 g hg
  have h2 := abs_le.mp (hL u x hx).1
  have hgy : g.val * y = z⁻¹ * (x * (z * (x⁻¹ * g.val * y))) := by
    rw [← mul_assoc x z, ← centre_commute hz x]
    group
  have h3 : rootHeight (g.val * y) = rootHeight (x * (z * (x⁻¹ * g.val * y))) := by
    rw [hgy, rootHeight_centre_mul (inv_mem hz)]
  have h4 := abs_le.mp (hc (E₂ x) (E₂ (z * (x⁻¹ * g.val * y))) ⟨_, hzd, rfl⟩)
  have h5 : rootHeight (x * (z * (x⁻¹ * g.val * y))) =
      matrixRootHeight (E₂ x * E₂ (z * (x⁻¹ * g.val * y))) := by
    rw [rootHeight_eq, map_mul]
  have h6 : rootHeight x = matrixRootHeight (E₂ x) := rootHeight_eq x
  linarith

/-- The inverse of the positive central scalar is bounded on the parameter triples. -/
theorem exists_centre_inv_bound {C D : Set Points} (hC : IsCompact C) (hD : IsCompact D) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ θ ∈ tripleSet C D, ∀ t : ℝ≥0ˣ,
      ((t : ℝ≥0) : ℝ) ^ 2 =
        ((AdelicBlockDeterminantCharacter.determinantNorm ℚ 2 (θ.1 * θ.2.1 * θ.2.2) : ℝ≥0) : ℝ) →
      ((t : ℝ≥0) : ℝ)⁻¹ ≤ T := by
  have hdet : Continuous fun θ : Triple =>
      (((AdelicBlockDeterminantCharacter.determinantNorm ℚ 2 (θ.1 * θ.2.1 * θ.2.2) : ℝ≥0ˣ) :
        ℝ≥0) : ℝ)⁻¹ :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp
      ((AdelicBlockDeterminantCharacter.determinantNorm ℚ 2).continuous.comp
        ((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
          (continuous_snd.comp continuous_snd))))).inv₀ (fun θ => (unitsReal_pos _).ne')
  obtain ⟨T', hT'⟩ := (isCompact_tripleSet hC hD).exists_bound_of_continuousOn hdet.continuousOn
  refine ⟨max 1 T', le_max_left _ _, fun θ hθ t ht => ?_⟩
  have htpos : 0 < ((t : ℝ≥0) : ℝ) := unitsReal_pos t
  have h1 : |(((t : ℝ≥0) : ℝ) ^ 2)⁻¹| ≤ T' := by
    have := hT' θ hθ
    rw [Real.norm_eq_abs] at this
    rw [ht]
    exact this
  rw [abs_of_pos (by positivity), ← inv_pow] at h1
  have hs : 0 < ((t : ℝ≥0) : ℝ)⁻¹ := inv_pos.mpr htpos
  rcases le_or_gt ((t : ℝ≥0) : ℝ)⁻¹ 1 with h | h
  · exact h.trans (le_max_left _ _)
  · exact le_trans (by nlinarith) (le_max_right _ _)

/-- The counting lemma packaged with an explicit finite set. -/
theorem exists_rational_count_set {K : Set (FiniteAdeles ℚ)} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 ≤ R → ∃ S : Set ℚ, S.Finite ∧ (S.ncard : ℝ) ≤ B * (1 + R) ∧
      ∀ q : ℚ, |(q : ℝ)| ≤ R → algebraMap ℚ (FiniteAdeles ℚ) q ∈ K → q ∈ S := by
  obtain ⟨B, hB, h⟩ := exists_rational_count hK
  exact ⟨B, hB, fun R hR => ⟨_, (h R hR).1, (h R hR).2, fun q h₁ h₂ => ⟨h₁, h₂⟩⟩⟩

/-- Archimedean size and finite part of a rational entry of the form `c * w`. -/
theorem entry_count_data {q : ℚ} {c w : Adeles ℚ} (hq : algebraMap ℚ (Adeles ℚ) q = c * w)
    (hc : c.2 = 1) (v : InfinitePlace ℚ) :
    |(q : ℝ)| = ‖infiniteProjection ℚ v c‖ * ‖infiniteProjection ℚ v w‖ ∧
      algebraMap ℚ (FiniteAdeles ℚ) q = w.2 := by
  constructor
  · rw [← norm_infiniteProjection_algebraMap v q, hq, map_mul, norm_mul]
  · change (algebraMap ℚ (Adeles ℚ) q).2 = _
    rw [hq, Prod.snd_mul, hc, one_mul]

theorem fullInv_finite (t : ℝ≥0ˣ) :
    ((((PositiveRealIdeles.full ℚ t)⁻¹ : Ideles ℚ) : Adeles ℚ)).2 = 1 := by
  rw [← map_inv]
  rfl

theorem norm_infiniteProjection_fullInv (v : InfinitePlace ℚ) (t : ℝ≥0ˣ) :
    ‖infiniteProjection ℚ v (((PositiveRealIdeles.full ℚ t)⁻¹ : Ideles ℚ) : Adeles ℚ)‖ =
      ((t : ℝ≥0) : ℝ)⁻¹ := by
  rw [← map_inv]
  exact (PositiveRealIdeles.norm_full_infinite_value ℚ v t⁻¹).trans
    (by rw [Units.val_inv_eq_inv_val, NNReal.coe_inv])

/-- Sharp support count: for large `u`, the rational points linking two points of the
Siegel set with parameter `u` through the positive centre and a compact set are Borel points,
and there are `O(e^u)` of them. -/
theorem exists_siegel_count {C : Set Points} (hC : IsCompact C) {D : Set Points}
    (hD : IsCompact D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ≥ M, ∃ S : Finset principal,
      (S.card : ℝ) ≤ M * Real.exp u ∧ (∀ g ∈ S, g.val ∈ borel) ∧
      ∀ x y : Points, InSiegel C u x → InSiegel C u y →
        ∀ g : principal, (∃ z ∈ RestrictionSplitCentre.canonicalSubgroup ℚ group,
          z * (x⁻¹ * g.val * y) ∈ D) → g ∈ S := by
  classical
  obtain ⟨u₁, hu₁0, hu₁⟩ := exists_siegel_borel hC hD
  obtain ⟨T, hT1, hT⟩ := exists_centre_inv_bound hC hD
  have hΘ := isCompact_tripleSet hC hD
  have hT0 : 0 ≤ T := by linarith
  let v₀ : InfinitePlace ℚ := Rat.infinitePlace
  obtain ⟨A00, hA00, hA00b⟩ := exists_infiniteProjection_bound hΘ continuous_entry00 v₀
  obtain ⟨A11, hA11, hA11b⟩ := exists_infiniteProjection_bound hΘ continuous_entry11 v₀
  obtain ⟨Aa, hAa, hAab⟩ := exists_infiniteProjection_bound hΘ continuous_entry01a v₀
  obtain ⟨Ab, hAb, hAbb⟩ := exists_infiniteProjection_bound hΘ continuous_entry01b v₀
  obtain ⟨B00, hB00, hc00⟩ :=
    exists_rational_count_set (hΘ.image (continuous_snd.comp continuous_entry00))
  obtain ⟨B11, hB11, hc11⟩ :=
    exists_rational_count_set (hΘ.image (continuous_snd.comp continuous_entry11))
  obtain ⟨B01, hB01, hc01⟩ := exists_rational_count_set
    (hΘ.image (continuous_snd.comp (continuous_entry01a.add continuous_entry01b)))
  have hK₀0 : 0 ≤ B00 * (1 + T * A00) * (B01 * (1 + T * Aa + T * Ab) * (B11 * (1 + T * A11))) :=
    by positivity
  refine ⟨max (B00 * (1 + T * A00) * (B01 * (1 + T * Aa + T * Ab) * (B11 * (1 + T * A11)))) u₁,
    le_trans hu₁0 (le_max_right _ _), fun u hu => ?_⟩
  have hu0 : 0 ≤ u := le_trans hu₁0 (le_trans (le_max_right _ _) hu)
  obtain ⟨S00, hf00, hn00, hS00⟩ := hc00 (T * A00) (by positivity)
  obtain ⟨S11, hf11, hn11, hS11⟩ := hc11 (T * A11) (by positivity)
  obtain ⟨S01, hf01, hn01, hS01⟩ := hc01 (T * (Aa + Real.exp u * Ab)) (by positivity)
  let Tu : Set principal := {g | g.val ∈ borel ∧ ∃ x y : Points, InSiegel C u x ∧
    InSiegel C u y ∧ ∃ z ∈ RestrictionSplitCentre.canonicalSubgroup ℚ group,
      z * (x⁻¹ * g.val * y) ∈ D}
  let Φ : principal → ℚ × ℚ × ℚ := fun g =>
    (RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 g 0 0,
      RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 g 0 1,
      RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 g 1 1)
  have hΦ : Set.MapsTo Φ Tu (S00 ×ˢ S01 ×ˢ S11) := by
    rintro g ⟨hg, x, y, hx, hy, z, hz, hzd⟩
    obtain ⟨θ, hθ, t, ht, h00, h11, h01⟩ := siegel_entries hx hy hg hz hzd
    have hTt := hT θ hθ t ht
    have d00 := entry_count_data h00 (fullInv_finite t) v₀
    have d11 := entry_count_data h11 (fullInv_finite t) v₀
    have d01 := entry_count_data h01 (fullInv_finite t) v₀
    rw [norm_infiniteProjection_fullInv] at d00 d11 d01
    refine ⟨hS00 _ ?_ ?_, hS01 _ ?_ ?_, hS11 _ ?_ ?_⟩
    · rw [d00.1]
      exact mul_le_mul hTt (hA00b θ hθ) (norm_nonneg _) hT0
    · rw [d00.2]
      exact ⟨θ, hθ, rfl⟩
    · rw [d01.1]
      have hw : ‖infiniteProjection ℚ v₀ (entry01a θ + fullExp u * entry01b θ)‖ ≤
          Aa + Real.exp u * Ab := by
        rw [map_add, map_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_infiniteProjection_fullExp]
        exact add_le_add (hAab θ hθ) (mul_le_mul_of_nonneg_left (hAbb θ hθ) (Real.exp_pos u).le)
      exact mul_le_mul hTt hw (norm_nonneg _) hT0
    · rw [d01.2]
      refine ⟨θ, hθ, ?_⟩
      show (entry01a θ + entry01b θ).2 = (entry01a θ + fullExp u * entry01b θ).2
      rw [Prod.snd_add, Prod.snd_add, Prod.snd_mul, fullExp_finite, one_mul]
    · rw [d11.1]
      exact mul_le_mul hTt (hA11b θ hθ) (norm_nonneg _) hT0
    · rw [d11.2]
      exact ⟨θ, hθ, rfl⟩
  have hr10 : ∀ p : principal, p.val ∈ borel →
      RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 p 1 0 = 0 := fun p hp =>
    (GeneralLinear.mem_upperTriangularSubgroup_iff _).mp ((mem_borel_iff p).mp hp) 1 0
      (by decide)
  have hinj : Set.InjOn Φ Tu := by
    intro g hg g' hg' h
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨e00, e01, e11⟩ := h
    apply (RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2).injective
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact e00
    · exact e01
    · exact (hr10 g hg.1).trans (hr10 g' hg'.1).symm
    · exact e11
  have hfinS : (S00 ×ˢ S01 ×ˢ S11).Finite := hf00.prod (hf01.prod hf11)
  have hTfin : Tu.Finite := Set.Finite.of_finite_image (hfinS.subset hΦ.image_subset) hinj
  refine ⟨hTfin.toFinset, ?_, fun g hg => ((hTfin.mem_toFinset).mp hg).1, ?_⟩
  · have hcardN : Tu.ncard ≤ S00.ncard * (S01.ncard * S11.ncard) := by
      rw [← hinj.ncard_image, ← Set.ncard_prod, ← Set.ncard_prod]
      exact Set.ncard_le_ncard hΦ.image_subset hfinS
    have hcardR : (Tu.ncard : ℝ) ≤ (S00.ncard : ℝ) * ((S01.ncard : ℝ) * S11.ncard) := by
      exact_mod_cast hcardN
    have he : 1 ≤ Real.exp u := Real.one_le_exp hu0
    have h01le : 1 + T * (Aa + Real.exp u * Ab) ≤ (1 + T * Aa + T * Ab) * Real.exp u := by
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (by positivity : (0 : ℝ) ≤ 1 + T * Aa),
        mul_nonneg hT0 hAb]
    rw [← Set.ncard_eq_toFinset_card Tu hTfin]
    calc (Tu.ncard : ℝ) ≤ (S00.ncard : ℝ) * ((S01.ncard : ℝ) * S11.ncard) := hcardR
      _ ≤ B00 * (1 + T * A00) * (B01 * (1 + T * (Aa + Real.exp u * Ab)) *
            (B11 * (1 + T * A11))) :=
        mul_le_mul hn00 (mul_le_mul hn01 hn11 (by positivity) (by positivity)) (by positivity)
          (by positivity)
      _ ≤ B00 * (1 + T * A00) * (B01 * ((1 + T * Aa + T * Ab) * Real.exp u) *
            (B11 * (1 + T * A11))) := by
        gcongr
      _ = B00 * (1 + T * A00) * (B01 * (1 + T * Aa + T * Ab) * (B11 * (1 + T * A11))) *
            Real.exp u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos u).le
  · intro x y hx hy g hz
    rw [hTfin.mem_toFinset]
    exact ⟨hu₁ u (le_trans (le_max_right _ _) hu) x y hx hy g hz, x, y, hx, hy, hz⟩

/-- Proof of the split `GL₂` geometry statement. -/
theorem geometryStatement : GeometryStatement := by
  intro _
  exact ⟨continuous_ray, exists_siegel_covering,
    fun C hC => ⟨exists_siegel_height_bounds hC, fun D hD => exists_siegel_count hC hD⟩⟩

end Langlands.TraceFormula.GeometricKernel.GLTwo
