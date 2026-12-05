import Langlands.Global.AdelicLogSection
import Langlands.Global.AdelicGroupPointTopology
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters
import Langlands.Global.AdelicNormOneDecomposition
import Langlands.Global.AdelicSplitCenterHaar
import Langlands.Global.AdelicGLDeterminantNormOne
import Langlands.Global.AdelicGroupLocalPoints

/-!
# The positive points of a central split torus of `GL_n` are positive scalars

Let `F` be a number field, `n ≥ 1`, and `T` a split torus over `F` with a central morphism
`i : T → GL_n` whose character restriction is injective with image of finite index. The
positive points `A_T` of `T` (`intrinsicSubgroup F T`) map, through `positivePointMap`, to
scalar matrices. This file shows that the scalar is the idele `PositiveRealIdeles.full F t`
(the same positive real `t` at every infinite place, `1` at the finite places)
(`exists_positiveScalar_eq_positivePointMap`), and that `a ↦ t` is an isomorphism of topological
groups `positiveScalarEquiv : A_T ≃ₜ* ℝ≥0ˣ`.

The scalar `z` of `i(a)` satisfies `z^n = det i(a)`, which is the value at `a` of the character
`det ∘ i` of `T`, a positive real idele by the definition of `A_T`
(`det_adelicHomeomorph_positivePointMap`). Since `A_T` is connected (it is homeomorphic to
`ℝ^I`), the components of `z` at the finite places, which are `n`-th roots of unity, are `1`, and
at the infinite places the phase of `z`, also an `n`-th root of unity, is `1`. Surjectivity onto
`ℝ≥0ˣ` follows from the decomposition `G(𝔸) = A_T · G(𝔸)¹` and the norm of a positive real idele.
See `GeneralLinearPositiveScalars.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints

section Connected

/-- A continuous function on a preconnected space with values `n`-th roots of unity in a field
(with a `T1` topology) is constant. -/
theorem eq_of_pow_eq_one_of_preconnected {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {E : Type*} [Field E] [TopologicalSpace E] [T1Space E] {n : ℕ} (hn : 0 < n) (f : X → E)
    (hf : Continuous f) (hpow : ∀ x, f x ^ n = 1) (x y : X) : f x = f y := by
  classical
  have hfin : {z : E | z ^ n = 1}.Finite := by
    refine ((Polynomial.nthRoots n (1 : E)).toFinset.finite_toSet).subset ?_
    intro z hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
    exact hz
  exact isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete hf.continuousOn
    (fun z _ => hpow z) trivial trivial

end Connected

local instance positiveScalarsIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (iT : T.toGrp ⟶ GLₙ)

/-- The determinant of the matrix of a positive point is the value of the character `det ∘ i`. -/
theorem det_adelicHomeomorph_positivePointMap (a : intrinsicSubgroup F T) :
    Matrix.GeneralLinearGroup.det (GeneralLinearGroupPoints.adelicHomeomorph F n
      (positivePointMap F GLₙ T iT a)) =
    Lie.characterValue (characterRestrict iT
      (GroupScheme.GeneralLinear.determinantCharacter (Fin n) (CommRingCat.of F))) a.val := by
  have h := GroupScheme.GeneralLinear.characterOnAffineMatrices_determinantCharacter
    (n := Fin n) (R := CommRingCat.of F) (CommAlgCat.of F (Adeles F))
    (GeneralLinearGroupPoints.adelicHomeomorph F n (positivePointMap F GLₙ T iT a))
  refine h.symm.trans ?_
  rw [GroupScheme.GeneralLinear.characterOnAffineMatrices_apply]
  have hx : (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
      (CommAlgCat.of F (Adeles F))).symm (GeneralLinearGroupPoints.adelicHomeomorph F n
        (positivePointMap F GLₙ T iT a)) = positivePointMap F GLₙ T iT a :=
    (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
      (CommAlgCat.of F (Adeles F))).symm_apply_apply _
  rw [hx]
  unfold Lie.characterValue
  simp only [positivePointMap_apply, AdelicGroupPoints.map_apply]
  rfl

theorem exists_full_eq_det_positivePointMap (a : intrinsicSubgroup F T) :
    ∃ s : ℝ≥0ˣ, PositiveRealIdeles.full F s =
      Matrix.GeneralLinearGroup.det (GeneralLinearGroupPoints.adelicHomeomorph F n
        (positivePointMap F GLₙ T iT a)) := by
  rw [det_adelicHomeomorph_positivePointMap]
  exact (mem_intrinsicSubgroup_iff F T a.val).mp a.property _

variable {T iT}

theorem exists_scalar_eq_positivePointMap (hc : IsCentral iT) (a : intrinsicSubgroup F T) :
    ∃ z : (Adeles F)ˣ, Matrix.GeneralLinearGroup.scalar (Fin n) z =
      GeneralLinearGroupPoints.adelicHomeomorph F n (positivePointMap F GLₙ T iT a) := by
  have hmem : GeneralLinearGroupPoints.adelicHomeomorph F n (positivePointMap F GLₙ T iT a) ∈
      Subgroup.center (GL (Fin n) (Adeles F)) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨x, rfl⟩ := (GeneralLinearGroupPoints.adelicHomeomorph F n).surjective g
    rw [← map_mul, ← map_mul, (positivePointMap_commute F GLₙ T iT hc a x).eq]
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hmem
  exact hmem

variable (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)

include e in
theorem preconnectedSpace_intrinsicSubgroup : PreconnectedSpace (intrinsicSubgroup F T) := by
  constructor
  have h : Set.range (fun v : I → ℝ =>
      (positiveLogCoordinateEquiv F T I e).symm (Multiplicative.ofAdd v)) = Set.univ :=
    Set.range_eq_univ.mpr fun a => ⟨(positiveLogCoordinateEquiv F T I e a).toAdd, by simp⟩
  rw [← h]
  exact isPreconnected_range ((positiveLogCoordinateEquiv F T I e).symm.continuous.comp
    continuous_ofAdd)

include e in
/-- The positive point `i(a)` is the scalar matrix of the positive real idele `full F t`. -/
theorem exists_positiveScalar_eq_positivePointMap (hn : 0 < n) (hc : IsCentral iT)
    (a : intrinsicSubgroup F T) :
    ∃ t : ℝ≥0ˣ, GeneralLinearGroupPoints.adelicHomeomorph F n (positivePointMap F GLₙ T iT a) =
      Matrix.GeneralLinearGroup.scalar (Fin n) (PositiveRealIdeles.full F t) := by
  have := preconnectedSpace_intrinsicSubgroup F I e
  let i₀ : Fin n := ⟨0, hn⟩
  let zv : intrinsicSubgroup F T → Adeles F := fun b =>
    (GeneralLinearGroupPoints.adelicHomeomorph F n (positivePointMap F GLₙ T iT b) :
      Matrix (Fin n) (Fin n) (Adeles F)) i₀ i₀
  have hzc : Continuous zv := by
    have h1 : Continuous fun b : intrinsicSubgroup F T =>
        ((GeneralLinearGroupPoints.adelicHomeomorph F n (positivePointMap F GLₙ T iT b) :
          GL (Fin n) (Adeles F)) : Matrix (Fin n) (Fin n) (Adeles F)) :=
      Units.continuous_val.comp ((GeneralLinearGroupPoints.adelicHomeomorph F n).continuous.comp
        (positivePointMap F GLₙ T iT).continuous)
    exact (continuous_apply i₀).comp ((continuous_apply i₀).comp h1)
  have hzs : ∀ b, ∃ z : (Adeles F)ˣ, zv b = z ∧ (∃ s : ℝ≥0ˣ, z ^ n = PositiveRealIdeles.full F s) ∧
      Matrix.GeneralLinearGroup.scalar (Fin n) z =
        GeneralLinearGroupPoints.adelicHomeomorph F n (positivePointMap F GLₙ T iT b) := by
    intro b
    obtain ⟨z, hz⟩ := exists_scalar_eq_positivePointMap F n hc b
    obtain ⟨s, hs⟩ := exists_full_eq_det_positivePointMap F n T iT b
    refine ⟨z, ?_, ⟨s, ?_⟩, hz⟩
    · simp only [zv, ← hz, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_apply_eq]
    · rw [hs, ← hz, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  have hz1 : zv 1 = 1 := by
    simp only [zv, map_one, Units.val_one, Matrix.one_apply_eq]
  have hpow2 : ∀ (x : Adeles F) (k : ℕ) (v : FinitePlace F), (x ^ k).2 v = (x.2 v) ^ k := by
    intro x k v
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
  have hpow1 : ∀ (x : Adeles F) (k : ℕ) (w : InfinitePlace F), (x ^ k).1 w = (x.1 w) ^ k := by
    intro x k w
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
  have hne : ∀ b (w : InfinitePlace F), (zv b).1 w ≠ 0 := by
    intro b w h
    obtain ⟨z, hzb, -⟩ := hzs b
    have h1 : (z : Adeles F).1 w * ((z⁻¹ : (Adeles F)ˣ) : Adeles F).1 w = 1 := by
      change ((z : Adeles F) * ((z⁻¹ : (Adeles F)ˣ) : Adeles F)).1 w = 1
      rw [Units.mul_inv]
      rfl
    rw [← hzb, h, zero_mul] at h1
    exact zero_ne_one h1
  -- finite places
  have hfin : ∀ (v : FinitePlace F) b, (zv b).2 v = 1 := by
    intro v b
    have hc' : Continuous fun b => (zv b).2 v :=
      (continuous_adeleProjection F (.inr v)).comp hzc
    have hp : ∀ b, ((zv b).2 v) ^ n = 1 := by
      intro b
      obtain ⟨z, hzb, ⟨s, hs⟩, -⟩ := hzs b
      rw [hzb, ← hpow2, ← Units.val_pow_eq_pow_val, hs]
      rfl
    rw [eq_of_pow_eq_one_of_preconnected hn _ hc' hp b 1, hz1]
    rfl
  -- infinite places
  have hnorm : ∀ (w : InfinitePlace F) b, ∃ s : ℝ≥0ˣ,
      ‖(zv b).1 w‖ ^ n = ((s : ℝ≥0) : ℝ) ∧
      ∀ w' : InfinitePlace F, ‖(zv b).1 w'‖ ^ n = ((s : ℝ≥0) : ℝ) := by
    intro w b
    obtain ⟨z, hzb, ⟨s, hs⟩, -⟩ := hzs b
    have key : ∀ w' : InfinitePlace F,
        ‖(zv b).1 w'‖ ^ n = ((s : ℝ≥0) : ℝ) := by
      intro w'
      rw [← norm_pow, hzb, ← hpow1, ← Units.val_pow_eq_pow_val, hs]
      exact PositiveRealIdeles.norm_full_infinite_value F w' s
    exact ⟨s, key w, key⟩
  have hphase : ∀ (w : InfinitePlace F) b,
      extensionEmbedding w ((zv b).1 w) =
        ((‖(zv b).1 w‖ : ℝ) : ℂ) := by
    intro w b
    let f : intrinsicSubgroup F T → w.Completion := fun b => (zv b).1 w
    have hf0 : ∀ b, f b ≠ 0 := fun b => hne b w
    have hfc : Continuous f := (continuous_adeleProjection F (.inl w)).comp hzc
    let g : intrinsicSubgroup F T → ℂ := fun b =>
      extensionEmbedding w (f b) / ((‖f b‖ : ℝ) : ℂ)
    have hgc : Continuous g := by
      refine ((isometry_extensionEmbedding w).continuous.comp hfc).div
        (Complex.continuous_ofReal.comp (continuous_norm.comp hfc)) fun b => ?_
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf0 b))
    have hg : ∀ b, g b ^ n = 1 := by
      intro b
      obtain ⟨z, hzb, ⟨s, hs⟩, -⟩ := hzs b
      have hfn : f b ^ n = PositiveRealIdeles.realEmbedding F w ((s : ℝ≥0) : ℝ) := by
        have h' : ((zv b) ^ n).1 w = PositiveRealIdeles.realEmbedding F w ((s : ℝ≥0) : ℝ) := by
          rw [hzb, ← Units.val_pow_eq_pow_val, hs]
          rfl
        rw [hpow1] at h'
        exact h'
      have hs0 : (((s : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (NNReal.coe_pos.mpr (Units.zero_lt s)))
      simp only [g, div_pow, ← map_pow, hfn, PositiveRealIdeles.extensionEmbedding_realEmbedding]
      rw [← Complex.ofReal_pow, ← norm_pow, hfn, PositiveRealIdeles.norm_realEmbedding,
        abs_of_nonneg (NNReal.coe_nonneg _), div_self hs0]
    have h1 : g b = g 1 := eq_of_pow_eq_one_of_preconnected hn g hgc hg b 1
    have hg1 : g 1 = 1 := by
      simp only [g, f, hz1]
      change extensionEmbedding w 1 / ((‖(1 : w.Completion)‖ : ℝ) : ℂ) = 1
      simp
    have hfb := hf0 b
    rw [hg1] at h1
    have hne : ((‖f b‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfb)
    exact (div_eq_one_iff_eq hne).mp h1
  -- the positive real
  let w₀ : InfinitePlace F := Classical.arbitrary _
  have ht0 : 0 < ‖(zv a).1 w₀‖ :=
    norm_pos_iff.mpr (hne a w₀)
  let t : ℝ≥0ˣ := Units.mk0 ⟨_, ht0.le⟩ (by
    intro h
    exact (ne_of_gt ht0) (congrArg Subtype.val h))
  obtain ⟨z, hzb, -, hz⟩ := hzs a
  refine ⟨t, ?_⟩
  rw [← hz]
  congr 1
  apply Units.ext
  rw [← hzb]
  apply Prod.ext
  · funext w
    apply (extensionEmbedding w).injective
    change extensionEmbedding w ((zv a).1 w) = _
    rw [hphase w a, PositiveRealIdeles.full_infinite_value,
      PositiveRealIdeles.extensionEmbedding_realEmbedding]
    congr 1
    obtain ⟨s, -, hs⟩ := hnorm w₀ a
    change ‖(zv a).1 w‖ = ‖(zv a).1 w₀‖
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne').mp ((hs w).trans (hs w₀).symm)
  · apply RestrictedProduct.ext
    intro v
    exact hfin v a

theorem scalar_full_injective (hn : 0 < n) :
    Function.Injective fun t : ℝ≥0ˣ =>
      Matrix.GeneralLinearGroup.scalar (Fin n) (PositiveRealIdeles.full F t) := by
  intro t t' h
  have h' : Matrix.GeneralLinearGroup.scalar (Fin n) (PositiveRealIdeles.full F t) =
      Matrix.GeneralLinearGroup.scalar (Fin n) (PositiveRealIdeles.full F t') := h
  apply PositiveRealIdeles.full_injective F
  apply Units.ext
  have h2 := congrArg (fun g : GL (Fin n) (Adeles F) =>
    (g : Matrix (Fin n) (Fin n) (Adeles F)) ⟨0, hn⟩ ⟨0, hn⟩) h'
  simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using h2

theorem continuous_scalar_full :
    Continuous fun t : ℝ≥0ˣ =>
      Matrix.GeneralLinearGroup.scalar (Fin n) (PositiveRealIdeles.full F t) := by
  rw [Units.continuous_iff]
  have hc : Continuous fun t : ℝ≥0ˣ => ((PositiveRealIdeles.full F t : Ideles F) : Adeles F) :=
    Units.continuous_val.comp (PositiveRealIdeles.full F).continuous
  have hc' : Continuous fun t : ℝ≥0ˣ =>
      (((PositiveRealIdeles.full F t)⁻¹ : Ideles F) : Adeles F) :=
    Units.continuous_coe_inv.comp (PositiveRealIdeles.full F).continuous
  constructor
  · change Continuous fun t : ℝ≥0ˣ =>
      Matrix.scalar (Fin n) ((PositiveRealIdeles.full F t : Ideles F) : Adeles F)
    exact continuous_pi fun i => continuous_pi fun j => by
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs
      · exact hc
      · exact continuous_const
  · change Continuous fun t : ℝ≥0ˣ =>
      Matrix.scalar (Fin n) (((PositiveRealIdeles.full F t)⁻¹ : Ideles F) : Adeles F)
    exact continuous_pi fun i => continuous_pi fun j => by
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs
      · exact hc'
      · exact continuous_const

variable (T iT)

/-- The positive real of the scalar `i(a)`. -/
def positiveScalar (hn : 0 < n) (hc : IsCentral iT) (a : intrinsicSubgroup F T) : ℝ≥0ˣ :=
  (exists_positiveScalar_eq_positivePointMap F n I e hn hc a).choose

theorem positiveScalar_spec (hn : 0 < n) (hc : IsCentral iT) (a : intrinsicSubgroup F T) :
    GeneralLinearGroupPoints.adelicHomeomorph F n (positivePointMap F GLₙ T iT a) =
      Matrix.GeneralLinearGroup.scalar (Fin n)
        (PositiveRealIdeles.full F (positiveScalar F n T iT I e hn hc a)) :=
  (exists_positiveScalar_eq_positivePointMap F n I e hn hc a).choose_spec

/-- The positive real of `i(a)` as a continuous homomorphism. -/
def positiveScalarHom (hn : 0 < n) (hc : IsCentral iT) : intrinsicSubgroup F T →* ℝ≥0ˣ where
  toFun := positiveScalar F n T iT I e hn hc
  map_one' := by
    apply scalar_full_injective F n hn
    simp only [← positiveScalar_spec, map_one]
  map_mul' a b := by
    apply scalar_full_injective F n hn
    simp only [← positiveScalar_spec, map_mul]

theorem continuous_positiveScalar (hn : 0 < n) (hc : IsCentral iT) :
    Continuous (positiveScalar F n T iT I e hn hc) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let w₀ : InfinitePlace F := Classical.arbitrary _
  have hval : ∀ a, ((positiveScalar F n T iT I e hn hc a : ℝ≥0) : ℝ) =
      ‖((GeneralLinearGroupPoints.adelicHomeomorph F n (positivePointMap F GLₙ T iT a) :
        GL (Fin n) (Adeles F)) : Matrix (Fin n) (Fin n) (Adeles F)) i₀ i₀ |>.1 w₀‖ := by
    intro a
    rw [positiveScalar_spec F n T iT I e hn hc a]
    simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq]
    exact (PositiveRealIdeles.norm_full_infinite_value F w₀ _).symm
  have hcont : Continuous fun a => ((positiveScalar F n T iT I e hn hc a : ℝ≥0) : ℝ) := by
    simp_rw [hval]
    have h1 : Continuous fun b : intrinsicSubgroup F T =>
        ((GeneralLinearGroupPoints.adelicHomeomorph F n (positivePointMap F GLₙ T iT b) :
          GL (Fin n) (Adeles F)) : Matrix (Fin n) (Fin n) (Adeles F)) :=
      Units.continuous_val.comp ((GeneralLinearGroupPoints.adelicHomeomorph F n).continuous.comp
        (positivePointMap F GLₙ T iT).continuous)
    exact continuous_norm.comp ((continuous_apply w₀).comp (continuous_fst.comp
      ((continuous_apply i₀).comp ((continuous_apply i₀).comp h1))))
  have hcont' : Continuous fun a => ((positiveScalar F n T iT I e hn hc a : ℝ≥0)) :=
    continuous_induced_rng.mpr hcont
  let : IsTopologicalGroup (intrinsicSubgroup F T) := positiveIsTopologicalGroup F T I e
  rw [Units.continuous_iff]
  refine ⟨hcont', ?_⟩
  change Continuous fun a => ((positiveScalarHom F n T iT I e hn hc a)⁻¹ : ℝ≥0ˣ).val
  simp_rw [← map_inv]
  exact hcont'.comp continuous_inv

/-- The determinant norm of the scalar matrix of a positive real idele. -/
theorem determinantNorm_scalar_full (t : ℝ≥0ˣ) :
    AdelicBlockDeterminantCharacter.determinantNorm F n
        (Matrix.GeneralLinearGroup.scalar (Fin n) (PositiveRealIdeles.full F t)) =
      t ^ (Module.finrank ℚ F * n) := by
  change IdeleAbsoluteValue.full F (Matrix.GeneralLinearGroup.det
    (Matrix.GeneralLinearGroup.scalar (Fin n) (PositiveRealIdeles.full F t))) = _
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow,
    PositiveRealIdeles.absoluteValue_full, ← pow_mul]

variable (hi : Function.Injective (characterRestrict iT)) [(characterRestrict iT).range.FiniteIndex]

/-- The positive point with given positive real scalar: the positive factor, in the
decomposition `G(𝔸) = A_T · G(𝔸)¹`, of the scalar matrix of `full F t`. -/
def positiveScalarPreimage (hc : IsCentral iT) (t : ℝ≥0ˣ) : intrinsicSubgroup F T :=
  ((normOneDecompositionMulEquiv F GLₙ T iT hi I e hc).symm
    ((GeneralLinearGroupPoints.adelicHomeomorph F n).symm
      (Matrix.GeneralLinearGroup.scalar (Fin n) (PositiveRealIdeles.full F t)))).1

theorem continuous_positiveScalarPreimage (hc : IsCentral iT) :
    Continuous (positiveScalarPreimage F n T iT I e hi hc) :=
  continuous_fst.comp ((normOneDecompositionMulEquiv F GLₙ T iT hi I e hc).symm.continuous.comp
    ((GeneralLinearGroupPoints.adelicHomeomorph F n).symm.continuous.comp
      (continuous_scalar_full F n)))

/-- Every scalar matrix of a positive real idele is a positive point. -/
theorem positiveScalar_positiveScalarPreimage (hn : 0 < n) (hc : IsCentral iT) (t : ℝ≥0ˣ) :
    positiveScalar F n T iT I e hn hc (positiveScalarPreimage F n T iT I e hi hc t) = t := by
  let D := normOneDecompositionMulEquiv F GLₙ T iT hi I e hc
  let g := (GeneralLinearGroupPoints.adelicHomeomorph F n).symm
    (Matrix.GeneralLinearGroup.scalar (Fin n) (PositiveRealIdeles.full F t))
  let p := D.symm g
  change positiveScalar F n T iT I e hn hc p.1 = t
  have hg : g = positivePointMap F GLₙ T iT p.1 * p.2 := by
    rw [← normOneDecompositionMulEquiv_apply F GLₙ T iT hi I e hc p]
    exact (D.apply_symm_apply g).symm
  have h2 : GeneralLinearGroupPoints.adelicHomeomorph F n (p.2 : AdelicGroupPoints F GLₙ) =
      Matrix.GeneralLinearGroup.scalar (Fin n)
        (PositiveRealIdeles.full F ((positiveScalar F n T iT I e hn hc p.1)⁻¹ * t)) := by
    have h3 := congrArg (GeneralLinearGroupPoints.adelicHomeomorph F n) hg
    rw [map_mul, positiveScalar_spec F n T iT I e hn hc] at h3
    simp only [g, ContinuousMulEquiv.apply_symm_apply] at h3
    rw [map_mul, map_mul, map_inv, map_inv, h3, inv_mul_cancel_left]
  have hnorm := (GeneralLinearGroupPoints.mem_normOneSubgroup_iff_determinantNorm F n
    (p.2 : AdelicGroupPoints F GLₙ)).mp p.2.property
  rw [h2] at hnorm
  have h4 : ((positiveScalar F n T iT I e hn hc p.1)⁻¹ * t) ^ (Module.finrank ℚ F * n) = 1 := by
    rw [← determinantNorm_scalar_full F n]
    exact hnorm
  have hk : Module.finrank ℚ F * n ≠ 0 :=
    Nat.mul_ne_zero (Module.finrank_pos (R := ℚ) (M := F)).ne' hn.ne'
  have h5 : (positiveScalar F n T iT I e hn hc p.1)⁻¹ * t = 1 := by
    apply Units.ext
    have h6 : (((positiveScalar F n T iT I e hn hc p.1)⁻¹ * t : ℝ≥0ˣ) : ℝ≥0) ^
        (Module.finrank ℚ F * n) = (1 : ℝ≥0) ^ (Module.finrank ℚ F * n) := by
      rw [one_pow, ← Units.val_pow_eq_pow_val, h4, Units.val_one]
    exact (pow_left_inj₀ zero_le zero_le hk).mp h6
  exact inv_mul_eq_one.mp h5

include hi in
theorem positiveScalar_injective (hn : 0 < n) (hc : IsCentral iT) :
    Function.Injective (positiveScalar F n T iT I e hn hc) := by
  intro a b h
  apply positivePointMap_injective F GLₙ T iT hi I e
  apply (GeneralLinearGroupPoints.adelicHomeomorph F n).injective
  rw [positiveScalar_spec F n T iT I e hn hc, positiveScalar_spec F n T iT I e hn hc, h]

/-- The positive points of a central split torus of `GL_n` (`n ≥ 1`) are the positive reals, through
the scalar of their image. -/
def positiveScalarEquiv (hn : 0 < n) (hc : IsCentral iT) : intrinsicSubgroup F T ≃ₜ* ℝ≥0ˣ where
  toFun := positiveScalar F n T iT I e hn hc
  invFun := positiveScalarPreimage F n T iT I e hi hc
  left_inv _ := positiveScalar_injective F n T iT I e hi hn hc
    (positiveScalar_positiveScalarPreimage F n T iT I e hi hn hc _)
  right_inv t := positiveScalar_positiveScalarPreimage F n T iT I e hi hn hc t
  map_mul' := (positiveScalarHom F n T iT I e hn hc).map_mul
  continuous_toFun := continuous_positiveScalar F n T iT I e hn hc
  continuous_invFun := continuous_positiveScalarPreimage F n T iT I e hi hc

theorem adelicHomeomorph_positivePointMap_eq (hn : 0 < n) (hc : IsCentral iT)
    (a : intrinsicSubgroup F T) :
    GeneralLinearGroupPoints.adelicHomeomorph F n (positivePointMap F GLₙ T iT a) =
      Matrix.GeneralLinearGroup.scalar (Fin n)
        (PositiveRealIdeles.full F (positiveScalarEquiv F n T iT I e hi hn hc a)) :=
  positiveScalar_spec F n T iT I e hn hc a

end Langlands.TraceFormula
