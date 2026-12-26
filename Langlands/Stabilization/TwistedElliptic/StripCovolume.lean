import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa
import Langlands.Global.AdelicFiniteVolumeProof
import Langlands.Global.AdelicLogSection
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Global.LeftCosetSubgroupSlice
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndexProof

/-! # Strip covolumes from a logarithmic chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ENNReal NNReal CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints

universe u

/-- A character basis with a continuous section of the character logarithm in its
coordinates, through points commuting with the rational points. -/
structure StripChart (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) where
  rank : ℕ
  basis : Fin rank → rationalCharacters G
  isBasis : IsCharacterBasis basis
  lift : (Fin rank → ℝ) → AdelicGroupPoints F G
  continuous : Continuous lift
  coordinates : ∀ v i, dualEval F G (basis i) (characterLog F G (lift v)) = v i
  commute : ∀ v, ∀ q ∈ rationalSubgroup F G, lift v * q = q * lift v

namespace StripChart

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-! ### Coordinates in a character basis -/

/-- A character logarithm vanishes on torsion characters. -/
theorem characterLog_torsion (g : AdelicGroupPoints F G) (τ : characterTorsion G) :
    characterLog F G g τ.val = 0 := by
  let φ : rationalCharacters G →+ ℝ := characterLog F G g
  obtain ⟨n, hn, he⟩ := ((AddCommGroup.mem_torsion τ.val).mp τ.property).exists_nsmul_eq_zero
  have h : (n : ℝ) * φ τ.val = 0 := by
    rw [← nsmul_eq_mul, ← map_nsmul, he, map_zero]
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- The integral coordinates of a character in a character basis. -/
def coeff {n : ℕ} {χ : Fin n → rationalCharacters G} (hχ : IsCharacterBasis χ)
    (ψ : rationalCharacters G) : Fin n → ℤ :=
  ((Equiv.ofBijective _ hχ).symm ψ).1

/-- The torsion part of a character relative to a character basis. -/
def torsionPart {n : ℕ} {χ : Fin n → rationalCharacters G} (hχ : IsCharacterBasis χ)
    (ψ : rationalCharacters G) : characterTorsion G :=
  ((Equiv.ofBijective _ hχ).symm ψ).2

theorem sum_coeff {n : ℕ} {χ : Fin n → rationalCharacters G} (hχ : IsCharacterBasis χ)
    (ψ : rationalCharacters G) :
    (∑ j, coeff hχ ψ j • χ j) + (torsionPart hχ ψ).val = ψ :=
  (Equiv.ofBijective _ hχ).apply_symm_apply ψ

theorem coeff_eq {n : ℕ} {χ : Fin n → rationalCharacters G} (hχ : IsCharacterBasis χ)
    (ψ : rationalCharacters G) (b : Fin n → ℤ) (τ : characterTorsion G)
    (h : (∑ j, b j • χ j) + τ.val = ψ) : coeff hχ ψ = b := by
  have h' : (b, τ) = (Equiv.ofBijective _ hχ).symm ψ := by
    rw [Equiv.eq_symm_apply]
    exact h
  rw [coeff, ← h']

theorem coeff_add {n : ℕ} {χ : Fin n → rationalCharacters G} (hχ : IsCharacterBasis χ)
    (ψ ψ' : rationalCharacters G) : coeff hχ (ψ + ψ') = coeff hχ ψ + coeff hχ ψ' := by
  apply coeff_eq hχ _ _ (torsionPart hχ ψ + torsionPart hχ ψ')
  conv_rhs => rw [← sum_coeff hχ ψ, ← sum_coeff hχ ψ']
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, AddSubgroup.coe_add]
  abel

theorem coeff_zero {n : ℕ} {χ : Fin n → rationalCharacters G} (hχ : IsCharacterBasis χ) :
    coeff hχ 0 = 0 :=
  coeff_eq hχ 0 0 0 (by simp)

theorem coeff_sum {n : ℕ} {χ : Fin n → rationalCharacters G} (hχ : IsCharacterBasis χ)
    {idx : Type*} (s : Finset idx) (f : idx → rationalCharacters G) :
    coeff hχ (∑ i ∈ s, f i) = ∑ i ∈ s, coeff hχ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

theorem coeff_zsmul {n : ℕ} {χ : Fin n → rationalCharacters G} (hχ : IsCharacterBasis χ)
    (k : ℤ) (ψ : rationalCharacters G) : coeff hχ (k • ψ) = k • coeff hχ ψ := by
  let f : rationalCharacters G →+ (Fin n → ℤ) :=
    AddMonoidHom.mk' (coeff hχ) (coeff_add hχ)
  exact map_zsmul f k ψ

theorem coeff_basis {n : ℕ} {χ : Fin n → rationalCharacters G} (hχ : IsCharacterBasis χ)
    (k : Fin n) : coeff hχ (χ k) = Pi.single k 1 := by
  apply coeff_eq hχ _ _ 0
  simp [Pi.single_apply]

theorem coeff_torsion {n : ℕ} {χ : Fin n → rationalCharacters G} (hχ : IsCharacterBasis χ)
    (τ : characterTorsion G) : coeff hχ τ.val = 0 :=
  coeff_eq hχ _ _ τ (by simp)

/-- A character logarithm is determined by its values on a character basis. -/
theorem characterLog_eq_sum {n : ℕ} {χ : Fin n → rationalCharacters G}
    (hχ : IsCharacterBasis χ) (g : AdelicGroupPoints F G) (ψ : rationalCharacters G) :
    characterLog F G g ψ = ∑ j, (coeff hχ ψ j : ℝ) * characterLog F G g (χ j) := by
  let φ : rationalCharacters G →+ ℝ := characterLog F G g
  change φ ψ = ∑ j, (coeff hχ ψ j : ℝ) * φ (χ j)
  conv_lhs => rw [← sum_coeff hχ ψ]
  rw [map_add, map_sum]
  have ht : φ (torsionPart hχ ψ).val = 0 := characterLog_torsion g _
  rw [ht, add_zero]
  simp only [map_zsmul, zsmul_eq_mul]

/-- The integral change-of-basis matrix between two character bases. -/
def changeMatrix {n n' : ℕ} {χ : Fin n → rationalCharacters G} (hχ : IsCharacterBasis χ)
    (χ' : Fin n' → rationalCharacters G) : Matrix (Fin n') (Fin n) ℤ :=
  fun j k => coeff hχ (χ' j) k

theorem changeMatrix_mul {n n' : ℕ} {χ : Fin n → rationalCharacters G}
    {χ' : Fin n' → rationalCharacters G} (hχ : IsCharacterBasis χ) (hχ' : IsCharacterBasis χ') :
    changeMatrix hχ' χ * changeMatrix hχ χ' = 1 := by
  ext k l
  have h := congrFun (coeff_basis hχ k) l
  conv_lhs at h => rw [← sum_coeff hχ' (χ k)]
  rw [coeff_add, coeff_torsion, add_zero, coeff_sum] at h
  simp only [coeff_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [Matrix.mul_apply, changeMatrix, Matrix.one_apply, h, Pi.single_apply]
  by_cases hkl : k = l
  · subst hkl; simp
  · simp [hkl, Ne.symm hkl]

/-- Two character bases have the same length. -/
theorem rank_eq {n n' : ℕ} {χ : Fin n → rationalCharacters G}
    {χ' : Fin n' → rationalCharacters G} (hχ : IsCharacterBasis χ) (hχ' : IsCharacterBasis χ') :
    n = n' := by
  let e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n' → ℤ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' (changeMatrix hχ χ'))
      (Matrix.toLin' (changeMatrix hχ' χ))
      (by rw [← Matrix.toLin'_mul, changeMatrix_mul hχ' hχ, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, changeMatrix_mul hχ hχ', Matrix.toLin'_one])
  simpa using e.finrank_eq

/-- The change-of-basis matrix between two character bases is unimodular. -/
theorem abs_det_changeMatrix {n : ℕ} {χ χ' : Fin n → rationalCharacters G}
    (hχ : IsCharacterBasis χ) (hχ' : IsCharacterBasis χ') :
    |((changeMatrix hχ χ').map (Int.castRingHom ℝ)).det| = 1 := by
  have hunit : (changeMatrix hχ χ').det * (changeMatrix hχ' χ).det = 1 := by
    rw [← Matrix.det_mul, changeMatrix_mul hχ' hχ, Matrix.det_one]
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hunit with h | h <;> simp [h]

/-- The unit box in the coordinates of a second character basis has Lebesgue measure one
in the coordinates of the first. -/
theorem volume_box {n n' : ℕ} {χ : Fin n → rationalCharacters G}
    {χ' : Fin n' → rationalCharacters G} (hχ : IsCharacterBasis χ) (hχ' : IsCharacterBasis χ') :
    volume {v : Fin n → ℝ | ∀ j, ∑ k, (changeMatrix hχ χ' j k : ℝ) * v k ∈ Set.Ico 0 1} = 1 := by
  obtain rfl := rank_eq hχ hχ'
  let M : Matrix (Fin n) (Fin n) ℝ := (changeMatrix hχ χ').map (Int.castRingHom ℝ)
  have hset : {v : Fin n → ℝ | ∀ j, ∑ k, (changeMatrix hχ χ' j k : ℝ) * v k ∈ Set.Ico 0 1} =
      Matrix.toLin' M ⁻¹' Set.univ.pi fun _ => Set.Ico 0 1 := by
    ext v
    simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hdet : |M.det| = 1 := abs_det_changeMatrix hχ hχ'
  have hne : LinearMap.det (Matrix.toLin' M) ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h
    rw [h] at hdet
    simp at hdet
  rw [hset, MeasureTheory.Measure.addHaar_preimage_linearMap _ hne, LinearMap.det_toLin',
    abs_inv]
  change ENNReal.ofReal (|M.det|)⁻¹ * _ = 1
  rw [hdet, inv_one, ENNReal.ofReal_one, one_mul,
    Real.volume_pi_Ico (a := fun _ : Fin n => 0) (b := fun _ => 1)]
  simp

/-! ### The chart -/

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
variable (C : StripChart F G)

/-- The coordinates of the character logarithm in the basis of the chart. -/
def coords (g : AdelicGroupPoints F G) : Fin C.rank → ℝ :=
  fun i => characterLog F G g (C.basis i)

theorem continuous_coords : Continuous C.coords :=
  continuous_pi fun i => continuous_characterLog_eval F G (C.basis i)

theorem coords_mul (g h : AdelicGroupPoints F G) :
    C.coords (g * h) = C.coords g + C.coords h := by
  funext i
  simp only [coords, characterLog_mul]
  rfl

theorem coords_one : C.coords 1 = 0 := by
  funext i
  simp only [coords, characterLog_one]
  rfl

theorem coords_inv (g : AdelicGroupPoints F G) : C.coords g⁻¹ = -C.coords g := by
  have h := C.coords_mul g⁻¹ g
  rw [inv_mul_cancel, coords_one] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm

theorem coords_lift (v : Fin C.rank → ℝ) : C.coords (C.lift v) = v :=
  funext (C.coordinates v)

theorem coords_normOne (h : normOneSubgroup F G) : C.coords h = 0 := by
  funext i
  simp only [coords, (characterLog_eq_zero_iff F G _).mpr h.2]
  rfl

theorem mem_normOne_of_coords_eq_zero {g : AdelicGroupPoints F G} (h : C.coords g = 0) :
    g ∈ normOneSubgroup F G := by
  rw [← characterLog_eq_zero_iff]
  apply AddMonoidHom.ext
  intro ψ
  rw [characterLog_eq_sum C.isBasis g ψ]
  have h' : ∀ j, characterLog F G g (C.basis j) = 0 := fun j => congrFun h j
  simp only [h', mul_zero, Finset.sum_const_zero]
  rfl

/-- The norm-one factor of an adelic point relative to the section of the chart. -/
def normPart (g : AdelicGroupPoints F G) : normOneSubgroup F G :=
  ⟨(C.lift (C.coords g))⁻¹ * g, C.mem_normOne_of_coords_eq_zero (by
    rw [C.coords_mul, C.coords_inv, C.coords_lift, neg_add_cancel])⟩

theorem continuous_normPart : Continuous C.normPart :=
  Continuous.subtype_mk ((C.continuous.comp C.continuous_coords).inv.mul continuous_id) _

theorem coords_lift_mul (v : Fin C.rank → ℝ) (h : normOneSubgroup F G) :
    C.coords (C.lift v * h.val) = v := by
  rw [C.coords_mul, C.coords_lift, C.coords_normOne, add_zero]

/-- Multiplication `(v, h) ↦ s(v) h` is a homeomorphism onto the adelic group. -/
def chart : (Fin C.rank → ℝ) × normOneSubgroup F G ≃ₜ AdelicGroupPoints F G where
  toFun p := C.lift p.1 * p.2.val
  invFun g := (C.coords g, C.normPart g)
  left_inv p := by
    obtain ⟨v, h⟩ := p
    refine Prod.ext (C.coords_lift_mul v h) (Subtype.ext ?_)
    change (C.lift (C.coords (C.lift v * h.val)))⁻¹ * (C.lift v * h.val) = h.val
    rw [C.coords_lift_mul, inv_mul_cancel_left]
  right_inv g := by
    change C.lift (C.coords g) * ((C.lift (C.coords g))⁻¹ * g) = g
    rw [mul_inv_cancel_left]
  continuous_toFun := (C.continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := C.continuous_coords.prodMk C.continuous_normPart

@[simp] theorem chart_apply (p : (Fin C.rank → ℝ) × normOneSubgroup F G) :
    C.chart p = C.lift p.1 * p.2.val := rfl

@[simp] theorem chart_symm_apply (g : AdelicGroupPoints F G) :
    C.chart.symm g = (C.coords g, C.normPart g) := rfl

/-- The measure on the adelic group given by Lebesgue measure on the coordinates and a
measure on the norm-one group. -/
def chartMeasure (ν : Measure (normOneSubgroup F G)) : Measure (AdelicGroupPoints F G) :=
  ((volume : Measure (Fin C.rank → ℝ)).prod ν).map C.chart

/-- **Product formula.** For an s-finite left-invariant `ν`, the inverse image of a
measurable rectangle in chart coordinates under left translation by `g` has mass
`vol(B) ν(A)`. -/
theorem chartMeasure_preimage (ν : Measure (normOneSubgroup F G)) [SFinite ν]
    [ν.IsMulLeftInvariant] (g : AdelicGroupPoints F G) {B : Set (Fin C.rank → ℝ)}
    {A : Set (normOneSubgroup F G)} (hB : MeasurableSet B) (hA : MeasurableSet A) :
    C.chartMeasure ν {x | C.chart.symm (g * x) ∈ B ×ˢ A} = volume B * ν A := by
  have hS : MeasurableSet {x | C.chart.symm (g * x) ∈ B ×ˢ A} :=
    (hB.prod hA).preimage (C.chart.symm.continuous.measurable.comp (measurable_const_mul g))
  rw [chartMeasure, Measure.map_apply C.chart.continuous.measurable hS,
    Measure.prod_apply (C.chart.continuous.measurable hS)]
  have hslice : ∀ v : Fin C.rank → ℝ,
      ν (Prod.mk v ⁻¹' (C.chart ⁻¹' {x | C.chart.symm (g * x) ∈ B ×ˢ A})) =
        {v | C.coords g + v ∈ B}.indicator (fun _ => ν A) v := by
    intro v
    have hco : ∀ h : normOneSubgroup F G,
        C.coords (g * (C.lift v * h.val)) = C.coords g + v := by
      intro h
      rw [C.coords_mul, C.coords_lift_mul]
    have hk : (C.lift (C.coords g + v))⁻¹ * (g * C.lift v) ∈ normOneSubgroup F G := by
      apply C.mem_normOne_of_coords_eq_zero
      rw [C.coords_mul, C.coords_inv, C.coords_lift, C.coords_mul, C.coords_lift,
        neg_add_cancel]
    let k : normOneSubgroup F G := ⟨_, hk⟩
    have hnp : ∀ h : normOneSubgroup F G, C.normPart (g * (C.lift v * h.val)) = k * h := by
      intro h
      apply Subtype.ext
      change (C.lift (C.coords (g * (C.lift v * h.val))))⁻¹ * (g * (C.lift v * h.val)) =
        (C.lift (C.coords g + v))⁻¹ * (g * C.lift v) * h.val
      rw [hco]
      group
    by_cases hc : C.coords g + v ∈ B
    · rw [Set.indicator_of_mem (show v ∈ {v | C.coords g + v ∈ B} from hc)]
      have hpre : Prod.mk v ⁻¹' (C.chart ⁻¹' {x | C.chart.symm (g * x) ∈ B ×ˢ A}) =
          (fun h => k * h) ⁻¹' A := by
        ext h
        change (C.coords (g * (C.lift v * h.val)) ∈ B ∧
          C.normPart (g * (C.lift v * h.val)) ∈ A) ↔ k * h ∈ A
        rw [hco, hnp]
        exact ⟨fun h' => h'.2, fun h' => ⟨hc, h'⟩⟩
      rw [hpre, measure_preimage_mul]
    · rw [Set.indicator_of_notMem (show v ∉ {v | C.coords g + v ∈ B} from hc)]
      have hpre : Prod.mk v ⁻¹' (C.chart ⁻¹' {x | C.chart.symm (g * x) ∈ B ×ˢ A}) = ∅ := by
        ext h
        change (C.coords (g * (C.lift v * h.val)) ∈ B ∧
          C.normPart (g * (C.lift v * h.val)) ∈ A) ↔ False
        rw [hco]
        exact ⟨fun h' => hc h'.1, False.elim⟩
      rw [hpre, measure_empty]
  simp_rw [hslice]
  have hmeas : MeasurableSet {v | C.coords g + v ∈ B} :=
    hB.preimage (continuous_const.add continuous_id).measurable
  rw [lintegral_indicator_const hmeas, mul_comm]
  congr 1
  exact measure_preimage_add volume (C.coords g) B

/-- A σ-finite left-invariant measure gives a left-invariant chart measure. -/
theorem isMulLeftInvariant_chartMeasure (ν : Measure (normOneSubgroup F G))
    [SigmaFinite ν] [ν.IsMulLeftInvariant] : (C.chartMeasure ν).IsMulLeftInvariant := by
  constructor
  intro g
  set P := (volume : Measure (Fin C.rank → ℝ)).prod ν
  have hP : P = (Measure.map (g * ·) (C.chartMeasure ν)).map C.chart.symm := by
    apply Measure.prod_eq
    intro B A hB hA
    rw [Measure.map_apply C.chart.symm.continuous.measurable (hB.prod hA),
      Measure.map_apply (measurable_const_mul g)
        (C.chart.symm.continuous.measurable (hB.prod hA))]
    exact C.chartMeasure_preimage ν g hB hA
  calc Measure.map (g * ·) (C.chartMeasure ν)
      = ((Measure.map (g * ·) (C.chartMeasure ν)).map C.chart.symm).map C.chart := by
        rw [Measure.map_map C.chart.continuous.measurable C.chart.symm.continuous.measurable,
          Homeomorph.self_comp_symm, Measure.map_id]
    _ = C.chartMeasure ν := by rw [← hP]; rfl

theorem chartMeasure_smul (ν : Measure (normOneSubgroup F G)) [SFinite ν] (a : ℝ≥0) :
    C.chartMeasure (a • ν) = a • C.chartMeasure ν := by
  rw [chartMeasure, chartMeasure, Measure.prod_smul_right, Measure.map_smul]
  exact C.chart.continuous.measurable.aemeasurable

/-- Every Haar measure on the adelic group is a chart measure of a positive multiple of the
Haar measure of the norm-one group. -/
theorem exists_eq_chartMeasure (m : Measure (AdelicGroupPoints F G)) [m.IsHaarMeasure] :
    ∃ a : ℝ≥0, a ≠ 0 ∧ m = C.chartMeasure (a • (Measure.haar : Measure (normOneSubgroup F G))) := by
  let ν : Measure (normOneSubgroup F G) := Measure.haar
  set mu := C.chartMeasure ν
  have : mu.IsMulLeftInvariant := C.isMulLeftInvariant_chartMeasure ν
  have : IsFiniteMeasureOnCompacts mu :=
    Measure.IsFiniteMeasureOnCompacts.map ((volume : Measure (Fin C.rank → ℝ)).prod ν) C.chart
  have hu := Measure.isMulLeftInvariant_eq_smul mu m
  set κ := Measure.haarScalarFactor mu m
  have hκ : κ ≠ 0 := by
    intro h0
    have hB : MeasurableSet (Set.Icc (0 : Fin C.rank → ℝ) 1) := measurableSet_Icc
    have h1 := C.chartMeasure_preimage ν 1 hB MeasurableSet.univ
    rw [show volume (Set.Icc (0 : Fin C.rank → ℝ) 1) = 1 by simp [Real.volume_Icc_pi],
      one_mul] at h1
    have hz : mu = 0 := by rw [hu, h0, zero_smul]
    have hν : ν Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne ν)
    apply hν
    rw [← h1]
    change mu _ = 0
    rw [hz, Measure.coe_zero, Pi.zero_apply]
  refine ⟨κ⁻¹, inv_ne_zero hκ, ?_⟩
  rw [chartMeasure_smul]
  change m = κ⁻¹ • mu
  rw [hu, smul_smul, inv_mul_cancel₀ hκ, one_smul]

/-! ### Fibres of a rational fundamental domain -/

local notation "H" => AdelicGroupPoints F G
local notation "N" => normOneSubgroup F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "Λ" => rationalNormOneSubgroup F G

/-- The Library fundamental domain of the rational points in the norm-one group. -/
abbrev normOneDomain : Set N :=
  LeftCosetSpace.fundamentalDomain Λ (isDiscrete_rationalNormOneSubgroup F G)

/-- The Library fundamental domain of the rational points in the adelic group. -/
abbrev rationalDomain : Set H :=
  LeftCosetSpace.fundamentalDomain Γ (isDiscrete_rationalSubgroup F G)

theorem comap_rationalSubgroup : (Γ).comap (N).subtype = Λ := by
  ext x
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, Subtype.ext hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, congrArg Subtype.val hq⟩

/-- Each fibre of the chart over the rational fundamental domain is a fundamental domain
of the rational points in the norm-one group. -/
theorem measure_fibre (ν : Measure N) [ν.IsMulLeftInvariant] (v : Fin C.rank → ℝ) :
    ν {h : N | C.lift v * h.val ∈ rationalDomain} = ν normOneDomain := by
  have hT : MeasurableSet (rationalDomain (F := F) (G := G)) :=
    LeftCosetSpace.measurableSet_fundamentalDomain Γ _
  have hE : IsFundamentalDomain ((Γ).comap (N).subtype) normOneDomain ν := by
    rw [comap_rationalSubgroup]
    exact LeftCosetSpace.isFundamentalDomain Λ _ _
  have : Countable ((Γ).comap (N).subtype) :=
    comap_rationalSubgroup (F := F) (G := G) ▸ inferInstanceAs (Countable Λ)
  have huniq : ∀ g : H, ∃! q : Γ, (q : H) * g ∈ (C.lift v * ·) ⁻¹' rationalDomain := by
    intro g
    have hmem : ∀ q : Γ, ((q : H) * g ∈ (C.lift v * ·) ⁻¹' rationalDomain) ↔
        (q : H) * (C.lift v * g) ∈ rationalDomain (F := F) (G := G) := by
      intro q
      rw [Set.mem_preimage, ← mul_assoc, ← mul_assoc, C.commute v q q.2]
    simp only [hmem]
    exact LeftCosetSpace.fundamentalDomain_unique Γ (isDiscrete_rationalSubgroup F G)
      (C.lift v * g)
  have h := LeftCosetSpace.measure_subgroupSlice Γ N
    (rationalSubgroup_le_normOneSubgroup F G)
    (hT.preimage (measurable_const_mul (C.lift v))) huniq ν hE 1
  convert h using 2
  ext h
  simp [LeftCosetSpace.subgroupSlice]

/-! ### Evaluation on strips -/

theorem measurableSet_logStrip {n : ℕ} (χ : Fin n → rationalCharacters G) :
    MeasurableSet (logStrip (F := F) χ) := by
  have hc : Continuous fun g : H => fun j => dualEval F G (χ j) (characterLog F G g) :=
    continuous_pi fun j => (continuous_dualEval F G (χ j)).comp (continuous_characterLog F G)
  have he : logStrip (F := F) χ = (fun g : H => fun j => dualEval F G (χ j) (characterLog F G g)) ⁻¹'
      Set.univ.pi fun _ => Set.Ico 0 1 := by
    ext g
    simp [logStrip]
  rw [he]
  exact hc.measurable (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico)

theorem logStrip_invariant {n : ℕ} (χ : Fin n → rationalCharacters G) (q : Γ) :
    (fun x : H => q • x) ⁻¹' logStrip (F := F) χ = logStrip χ := by
  ext x
  change (∀ j, dualEval F G (χ j) (characterLog F G (q.val * x)) ∈ Set.Ico 0 1) ↔
    ∀ j, dualEval F G (χ j) (characterLog F G x) ∈ Set.Ico 0 1
  rw [characterLog_mul, (characterLog_eq_zero_iff F G _).mpr
    (rationalSubgroup_le_normOneSubgroup F G q.property), zero_add]

/-- **Strip formula.** For σ-finite left-invariant `ν`, the chart measure of the part
of any rational fundamental domain over the unit strip of any character basis equals
the `ν`-mass of a norm-one fundamental domain. -/
theorem chartMeasure_strip (ν : Measure N) [SigmaFinite ν] [ν.IsMulLeftInvariant]
    {n : ℕ} {χ : Fin n → rationalCharacters G} (hχ : IsCharacterBasis χ) {D : Set H}
    (hD : IsFundamentalDomain Γ D (C.chartMeasure ν)) :
    C.chartMeasure ν (D ∩ logStrip χ) = ν normOneDomain := by
  have : (C.chartMeasure ν).IsMulLeftInvariant := C.isMulLeftInvariant_chartMeasure ν
  have hL := measurableSet_logStrip (F := F) χ
  have hT : MeasurableSet (rationalDomain (F := F) (G := G)) :=
    LeftCosetSpace.measurableSet_fundamentalDomain Γ _
  have hJ : Measurable C.chart := C.chart.continuous.measurable
  rw [Set.inter_comm, hD.measure_set_eq (LeftCosetSpace.isFundamentalDomain Γ
    (isDiscrete_rationalSubgroup F G) _) hL (logStrip_invariant χ), chartMeasure,
    Measure.map_apply hJ (hL.inter hT), Measure.prod_apply (hJ (hL.inter hT))]
  have hco : ∀ (v : Fin C.rank → ℝ) (h : N),
      C.chart (v, h) ∈ logStrip χ ↔
        ∀ j, ∑ k, (changeMatrix C.isBasis χ j k : ℝ) * v k ∈ Set.Ico 0 1 := by
    intro v h
    change (∀ j, characterLog F G (C.lift v * h.val) (χ j) ∈ Set.Ico 0 1) ↔ _
    have he : ∀ j, characterLog F G (C.lift v * h.val) (χ j) =
        ∑ k, (changeMatrix C.isBasis χ j k : ℝ) * v k := by
      intro j
      rw [characterLog_eq_sum C.isBasis]
      have hc : ∀ k, characterLog F G (C.lift v * h.val) (C.basis k) = v k :=
        fun k => congrFun (C.coords_lift_mul v h) k
      simp only [hc]
      rfl
    simp only [he]
  set B := {v : Fin C.rank → ℝ | ∀ j, ∑ k, (changeMatrix C.isBasis χ j k : ℝ) * v k ∈ Set.Ico 0 1}
  have hBm : MeasurableSet B := by
    have hc : Continuous fun v : Fin C.rank → ℝ =>
        fun j => ∑ k, (changeMatrix C.isBasis χ j k : ℝ) * v k :=
      continuous_pi fun j => continuous_finsetSum _ fun k _ =>
        continuous_const.mul (continuous_apply k)
    have he : B = (fun v : Fin C.rank → ℝ => fun j => ∑ k, (changeMatrix C.isBasis χ j k : ℝ) * v k) ⁻¹'
        Set.univ.pi fun _ => Set.Ico 0 1 := by
      ext v
      simp [B]
    rw [he]
    exact hc.measurable (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico)
  calc
    _ = ∫⁻ v, B.indicator (fun _ => ν normOneDomain) v ∂volume := by
      apply lintegral_congr
      intro v
      by_cases hv : v ∈ B
      · rw [Set.indicator_of_mem hv, ← C.measure_fibre ν v]
        congr 1
        ext h
        change (C.chart (v, h) ∈ logStrip χ ∧ C.chart (v, h) ∈ rationalDomain) ↔ _
        rw [hco]
        exact ⟨fun h' => h'.2, fun h' => ⟨hv, h'⟩⟩
      · rw [Set.indicator_of_notMem hv, ← show ν ∅ = 0 from measure_empty]
        congr 1
        ext h
        change (C.chart (v, h) ∈ logStrip χ ∧ C.chart (v, h) ∈ rationalDomain) ↔ False
        rw [hco]
        exact ⟨fun h' => hv h'.1, False.elim⟩
    _ = _ := by
      rw [lintegral_indicator_const hBm, volume_box C.isBasis hχ, mul_one]

/-- The mass of the norm-one fundamental domain is the total mass of the quotient Haar
measure. -/
theorem haar_normOneDomain :
    (Measure.haar : Measure N) normOneDomain = normOneRationalQuotientHaarMeasure F G Set.univ := by
  unfold normOneRationalQuotientHaarMeasure LeftCosetSpace.haarQuotientMeasure
    LeftCosetSpace.discreteQuotientMeasure
  rw [LeftCosetSpace.quotientMeasure_univ]

end StripChart

open StripChart

/-- **Existence and uniqueness of the strip covolume.** For an affine group locally of
finite type with finite character torsion, a strip chart and a norm-one rational quotient of finite Haar
mass, every positive number is the strip covolume of exactly one Haar measure. -/
theorem existsUnique_isCovolume_of_stripChart {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (htor : Finite (characterTorsion G)) (C : StripChart F G)
    (hfin : IsFiniteMeasure (normOneRationalQuotientHaarMeasure F G)) {t : ℝ} (ht : 0 < t) :
    ∃! m : AdelicMeasure G, IsCovolume m t := by
  set c₀ := normOneRationalQuotientHaarMeasure F G Set.univ
  have hc₀ : c₀ ≠ 0 := Measure.measure_univ_ne_zero.mpr
    (normOneRationalQuotientHaarMeasure_ne_zero F G)
  have hc₀' : c₀ ≠ ∞ := measure_ne_top _ _
  have hk : (Nat.card (characterTorsion G) : ℝ) ≠ 0 := by
    have : Nonempty (characterTorsion G) := ⟨0⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  -- existence
  let b : ℝ≥0 := ⟨t / ((Nat.card (characterTorsion G) : ℝ) * c₀.toReal), by positivity⟩
  have hb : b ≠ 0 := by
    intro h
    have h' : t / ((Nat.card (characterTorsion G) : ℝ) * c₀.toReal) = 0 :=
      congrArg NNReal.toReal h
    rw [div_eq_zero_iff] at h'
    rcases h' with h' | h'
    · exact ht.ne' h'
    · exact (mul_ne_zero hk (ENNReal.toReal_ne_zero.mpr ⟨hc₀, hc₀'⟩)) h'
  obtain ⟨a₀, ha₀, he₀⟩ := C.exists_eq_chartMeasure (Measure.haar : AdelicMeasure G)
  let m : AdelicMeasure G := (b * a₀⁻¹) • (Measure.haar : AdelicMeasure G)
  have hm : m = C.chartMeasure (b • (Measure.haar : Measure (normOneSubgroup F G))) := by
    rw [chartMeasure_smul]
    change (b * a₀⁻¹) • (Measure.haar : AdelicMeasure G) = _
    rw [he₀, chartMeasure_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ha₀, mul_one]
  have hmH : m.IsHaarMeasure :=
    Measure.IsHaarMeasure.nnreal_smul _ (mul_ne_zero hb (inv_ne_zero ha₀))
  have hcov : IsCovolume m t := by
    refine ⟨hmH, ht, htor, ⟨C.rank, C.basis, C.isBasis⟩,
      ⟨_, LeftCosetSpace.isFundamentalDomain _ (isDiscrete_rationalSubgroup F G) m⟩, ?_⟩
    intro n χ hχ D hD
    rw [hm] at hD ⊢
    rw [C.chartMeasure_strip _ hχ hD, Measure.smul_apply, Measure.nnreal_smul_coe_apply, haar_normOneDomain,
      ENNReal.toReal_mul, ENNReal.coe_toReal]
    change (Nat.card (characterTorsion G) : ℝ) *
      (t / ((Nat.card (characterTorsion G) : ℝ) * c₀.toReal) * c₀.toReal) = t
    have : c₀.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hc₀, hc₀'⟩
    field_simp
  refine ⟨m, hcov, fun m' hm' => ?_⟩
  -- uniqueness
  have := hm'.1
  have hu := Measure.isMulLeftInvariant_eq_smul m' m
  set κ := Measure.haarScalarFactor m' m
  obtain ⟨D, hD⟩ := hcov.2.2.2.2.1
  have hD' : IsFundamentalDomain (rationalSubgroup F G) D m' := by
    exact hD.mono (Measure.AbsolutelyContinuous.mk fun s _ hs => by
      rw [hu, Measure.smul_apply, Measure.nnreal_smul_coe_apply, hs, mul_zero])
  have h1 := hcov.2.2.2.2.2 C.rank C.basis C.isBasis D hD
  have h2 := hm'.2.2.2.2.2 C.rank C.basis C.isBasis D hD'
  rw [hu, Measure.smul_apply, Measure.nnreal_smul_coe_apply, ENNReal.toReal_mul, ENNReal.coe_toReal] at h2
  have hκ : (κ : ℝ) = 1 := by
    have h3 : (κ : ℝ) * t = 1 * t := by linear_combination h2 - (κ : ℝ) * h1
    exact mul_right_cancel₀ ht.ne' h3
  rw [hu, show κ = 1 from NNReal.coe_eq_one.mp hκ, one_smul]


/-! ### Connected reductive groups -/

namespace StripChart

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A free character group has no torsion. -/
theorem torsion_eq_zero {r : ℕ} (b : Module.Basis (Fin r) ℤ (rationalCharacters G))
    (τ : characterTorsion G) : τ.val = 0 := by
  have h := (AddCommGroup.mem_torsion τ.val).mp τ.property
  apply b.equivFun.injective
  rw [map_zero]
  obtain ⟨n, hn, he⟩ := h.exists_nsmul_eq_zero
  apply IsOfFinAddOrder.eq_zero'
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, he, map_zero]⟩

/-- An integral basis of a free character group is a character basis. -/
theorem isCharacterBasis_of_basis {r : ℕ} (b : Module.Basis (Fin r) ℤ (rationalCharacters G)) :
    IsCharacterBasis (b : Fin r → rationalCharacters G) := by
  have hsub : Subsingleton (characterTorsion G) :=
    ⟨fun x y => Subtype.ext ((torsion_eq_zero b x).trans (torsion_eq_zero b y).symm)⟩
  constructor
  · intro x y h
    simp only [torsion_eq_zero b, add_zero, ← b.equivFun_symm_apply] at h
    exact Prod.ext (b.equivFun.symm.injective h) (hsub.elim _ _)
  · intro χ
    refine ⟨(b.equivFun χ, 0), ?_⟩
    simp only [torsion_eq_zero b, add_zero, ← b.equivFun_symm_apply,
      LinearEquiv.symm_apply_apply]

/-- The coordinate functional with prescribed values on an integral basis. -/
def coordinateFunctional {r : ℕ} (b : Module.Basis (Fin r) ℤ (rationalCharacters G))
    (v : Fin r → ℝ) : RealCharacterDual F G :=
  AddMonoidHom.mk' (fun χ => ∑ i, (b.repr χ i : ℝ) * v i) (by
    intro χ ψ
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, Int.cast_add, add_mul,
      Finset.sum_add_distrib])

theorem coordinateFunctional_basis {r : ℕ} (b : Module.Basis (Fin r) ℤ (rationalCharacters G))
    (v : Fin r → ℝ) (i : Fin r) : coordinateFunctional (F := F) b v (b i) = v i := by
  change ∑ j, (b.repr (b i) j : ℝ) * v j = v i
  simp [Module.Basis.repr_self, Finsupp.single_apply]

theorem continuous_coordinateFunctional {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (rationalCharacters G)) :
    Continuous (coordinateFunctional (F := F) b) := by
  apply continuous_induced_rng.mpr
  show Continuous fun (v : Fin r → ℝ) (χ : rationalCharacters G) =>
    ∑ i, ((b.repr χ i : ℤ) : ℝ) * v i
  exact continuous_pi fun χ =>
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- Adelic points of a central subgroup commute with all adelic points. -/
theorem map_mul_comm_of_isCentral {A : GroupScheme (Spec (CommRingCat.of F))} {i : A ⟶ G}
    (hc : IsCentral i) (a : AdelicGroupPoints F A) (x : AdelicGroupPoints F G) :
    AdelicGroupPoints.map F A G i a * x = x * AdelicGroupPoints.map F A G i a :=
  (commute_of_mem_center (hc _ a) x).eq

/-- A connected reductive group has a strip chart: the logarithm section through the positive
points of a split component, in the coordinates of an integral basis of characters. -/
theorem exists_stripChart (hG : IsConnectedReductive G) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : Nonempty (StripChart F G) := by
  obtain ⟨A, i, hs⟩ := exists_isSplitComponent G
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  have := Fintype.ofFinite I
  have := characterRestrictionFiniteIndexStatement F G hG A i hs
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter
    hG hs
  obtain ⟨hfree, hfin⟩ := rationalCharacterLattice F G hG
  let b := Module.finBasis ℤ (rationalCharacters G)
  let s := PositiveRealTorus.logSection F G A i hi I e
  refine ⟨⟨_, b, isCharacterBasis_of_basis b,
    fun v => s (Multiplicative.ofAdd (coordinateFunctional b v)),
    s.continuous.comp (continuous_ofAdd.comp (continuous_coordinateFunctional b)), ?_, ?_⟩⟩
  · intro v j
    have hlog : characterLog F G (s (Multiplicative.ofAdd (coordinateFunctional b v))) =
        coordinateFunctional b v :=
      congrArg Multiplicative.toAdd
        (PositiveRealTorus.characterLogHom_logSection F G A i hi I e _)
    change characterLog F G (s (Multiplicative.ofAdd (coordinateFunctional b v))) (b j) = v j
    rw [hlog, coordinateFunctional_basis]
  · intro v q _
    change PositiveRealTorus.positivePointMap F G A i _ * q = q * PositiveRealTorus.positivePointMap F G A i _
    rw [PositiveRealTorus.positivePointMap_apply]
    exact map_mul_comm_of_isCentral hs.1.2 _ _

/-- The character group of a connected reductive group has finite (indeed trivial) torsion. -/
theorem finite_characterTorsion (hG : IsConnectedReductive G) : Finite (characterTorsion G) := by
  obtain ⟨hfree, hfin⟩ := rationalCharacterLattice F G hG
  let b := Module.finBasis ℤ (rationalCharacters G)
  have hsub : Subsingleton (characterTorsion G) :=
    ⟨fun x y => Subtype.ext ((torsion_eq_zero b x).trans (torsion_eq_zero b y).symm)⟩
  exact Finite.of_subsingleton

end StripChart

/-- **Strip covolumes for connected reductive groups.** Every positive number is the strip
covolume of exactly one Haar measure on the adelic points of a connected reductive group. -/
theorem connected_existsUnique_isCovolume {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G) {t : ℝ}
    (ht : 0 < t) : ∃! m : AdelicMeasure G, IsCovolume m t := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  have : LocallyOfFiniteType G.X.hom := inferInstance
  obtain ⟨C⟩ := StripChart.exists_stripChart hG
  exact existsUnique_isCovolume_of_stripChart (StripChart.finite_characterTorsion hG) C
    (connectedReductiveFiniteVolume F G hG) ht

end Langlands.Stabilization.TwistedElliptic
