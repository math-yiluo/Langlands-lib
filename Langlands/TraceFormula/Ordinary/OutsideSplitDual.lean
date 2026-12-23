import Langlands.TraceFormula.Ordinary.OutsideAdjoint
import Langlands.Endoscopy.Data.SL2EllipticTorusProof
import Langlands.Stabilization.Global.HeckeClass
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The split torus of `SL₂` and its two adjoint lines -/

noncomputable section
set_option autoImplicit false
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Stabilization.Local.WeightedCharacters Langlands.Stabilization.Global
open scoped Matrix.Norms.Operator

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

/-- The split Levi, in the same adjoint coordinates as the ambient dual group. -/
abbrev levi : MatrixLGroup UnramifiedWeil where
  n := 3
  group := torusGroup.prod ⊤
  connected := by
    have : (fun g => (g, (1 : UnramifiedWeil))) ⁻¹'
        ((torusGroup.prod ⊤ : Subgroup (ComplexGL 3 × UnramifiedWeil)) :
          Set (ComplexGL 3 × UnramifiedWeil)) = torusGroup := by
      ext g; simp [Subgroup.mem_prod]
    rw [this, torusGroup, MonoidHom.coe_range]
    exact isConnected_range continuous_torus

/-- The untwisted Levi with the matrix dimension exposed. -/
abbrev splitLevi : TwistedMatrixLGroup UnramifiedWeil where
  toMatrixLGroup := levi
  twist := 1
  twist_conj := levi.untwisted.twist_conj
  twist_conj_inv := levi.untwisted.twist_conj_inv

theorem torus_mem_levi (t : ℂˣ) (w : UnramifiedWeil) : (torus t, w) ∈ levi.group :=
  ⟨⟨t, rfl⟩, trivial⟩

theorem torus_mem_fixed (t : ℂˣ) : torus t ∈ twistFixed splitLevi := by
  refine ⟨⟨torus_mem_levi t 1, Subgroup.mem_centralizer_iff.mpr ?_⟩,
    Subgroup.mem_centralizer_iff.mpr ?_⟩
  · rintro ⟨g,w⟩ hg
    obtain ⟨r, rfl⟩ : g ∈ torusGroup := hg.1
    change (torus r * torus t, w * 1) = (torus t * torus r, 1 * w)
    rw [← map_mul, mul_comm r, map_mul, mul_one, one_mul]
  · rintro y (rfl : y = splitLevi.twist)
    change 1 * torus t = torus t * 1
    simp

/-- The coordinate of the full fixed centre is the ratio of the two diagonal entries
of a representative in `GL₂`. -/
def fixed : ℂˣ ≃* twistFixed splitLevi :=
  MulEquiv.ofBijective (torus.codRestrict _ torus_mem_fixed) (by
    constructor
    · exact fun _ _ h => torus_injective (congrArg Subtype.val h)
    · intro z
      obtain ⟨t, ht⟩ : z.val ∈ torusGroup := z.property.1.1.1
      exact ⟨t, Subtype.ext ht⟩)

theorem fixed_val (t : ℂˣ) : (fixed t).val = torus t := rfl

/-- Adjoint test for the upper root of the dual group. -/
def positive : AdjointTest splitLevi where
  G := dualGroup
  inc := fun _ hg => torusGroup_le hg.1
  twist := (Subgroup.normalizer (dualGroup : Set (ComplexGL 3))).one_mem
  normal := fun _ hg => dualGroup.le_normalizer (torusGroup_le hg.1)
  α := fixed.symm.toMonoidHom
  onto := fixed.symm.surjective

/-- Adjoint test for the lower root of the dual group. -/
def negative : AdjointTest splitLevi :=
  { positive with
    α := (fixed.symm.trans (MulEquiv.inv ℂˣ)).toMonoidHom
    onto := (fixed.symm.trans (MulEquiv.inv ℂˣ)).surjective }

theorem positive_fixed (t : ℂˣ) : positive.α (fixed t) = t := fixed.symm_apply_apply t

theorem negative_fixed (t : ℂˣ) : negative.α (fixed t) = t⁻¹ :=
  congrArg Inv.inv (positive_fixed t)

theorem action_torus (A : AdjointTest splitLevi) (t : ℂˣ) (w : UnramifiedWeil) :
    Adjoint.action A (torus t) (w := w) (torus_mem_levi t w) = (A.α (fixed t) : ℂ) • 1 := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp X.property.2 (fixed t))

/-- Derivative of the upper root subgroup in the basis `(e,h,2f)`. -/
def rootVector : Mat 3 := !![0, -2, 0; 0, 0, 2; 0, 0, 0]

theorem rootVector_lie : rootVector ∈ matrixLie dualGroup := by
  refine ⟨upper, upper_mem, Units.ext upperMatrix_zero, ?_⟩
  have hd : HasDerivAt (fun t => Matrix.of.symm (upperMatrix t))
      (Matrix.of.symm rootVector) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [upperMatrix, rootVector] <;>
      first | exact hasDerivAt_const _ _ | exact hasDerivAt_const_mul _ |
        simpa using (hasDerivAt_const_mul (-2 : ℂ) (x := 0)) |
        simpa using (((hasDerivAt_id' (0 : ℂ)).pow 2).const_mul (-2))
  let e : (Fin 3 → Fin 3 → ℂ) →ₗ[ℂ] Mat 3 := (Matrix.ofLinearEquiv ℂ).toLinearMap
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd

theorem rootVector_mem : rootVector ∈ positive.space := by
  refine ⟨rootVector_lie, (Submodule.mem_iInf _).mpr fun z => Module.End.mem_eigenspace_iff.mpr ?_⟩
  obtain ⟨t, rfl⟩ := fixed.surjective z
  rw [fixed_val, positive_fixed]
  change torusMatrix t * (rootVector * torusMatrix t⁻¹) = (t : ℂ) • rootVector
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusMatrix, rootVector, Matrix.mul_apply, Fin.sum_univ_three]
  ring

theorem lie_entry {Y : Mat 3} (hY : Y ∈ matrixLie dualGroup) : Y 0 1 + Y 1 2 = 0 := by
  obtain ⟨c, hc, h0, hd⟩ := hY
  have de (i j : Fin 3) : HasDerivAt (fun t => (c t).val i j) (Y i j) 0 := by
    let e : Mat 3 →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ i j
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
  have d := (((de 0 1).mul (de 2 2)).add ((de 1 1).mul (de 1 2))).add ((de 2 1).mul (de 0 2))
  have he (t : ℂ) := (orth_entry (c t).val 1 2).symm.trans
    (congrArg (fun M : Mat 3 => M 1 2) (dualGroup_orthogonal (hc t)).1)
  have e := d.unique ((hasDerivAt_const (0 : ℂ) (formMatrix 1 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall he))
  simpa [h0, Matrix.one_apply] using e

set_option maxHeartbeats 800000 in
private theorem positive_span (Y : Mat 3) (hY : Y ∈ positive.space) :
    Y ∈ Submodule.span ℂ {rootVector} := by
  have hy := lie_entry hY.1
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  have he := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hY.2 (fixed t))
  rw [positive_fixed] at he
  change torusMatrix t * (Y * torusMatrix t⁻¹) = (t : ℂ) • Y at he
  apply Submodule.mem_span_singleton.mpr
  refine ⟨Y 1 2 / 2, ?_⟩
  ext i j
  have hij := congrArg (fun M : Mat 3 => M i j) he
  simp only [t, torusMatrix, inv_inv, Units.val_inv_eq_inv_val, Units.val_mk0,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul] at hij
  fin_cases i <;> fin_cases j <;>
    dsimp [rootVector, Matrix.smul_apply] at hij ⊢ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add] at hij
  · linear_combination (norm := ring!) hij
  · linear_combination (norm := ring!) -hy
  · linear_combination (norm := ring!) -hij / 2
  · linear_combination (norm := ring!) 2 * hij / 3
  · linear_combination (norm := ring!) hij
  · ring!
  · linear_combination (norm := ring!) 4 * hij / 7
  · linear_combination (norm := ring!) 2 * hij / 3
  · linear_combination (norm := ring!) hij

theorem positive_space : positive.space = Submodule.span ℂ {rootVector} :=
  le_antisymm (fun _ hY => positive_span _ hY)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr rootVector_mem)

theorem positive_finrank : Module.finrank ℂ positive.space = 1 := by
  rw [positive_space]
  apply finrank_span_singleton
  intro h
  have := congrArg (fun M : Mat 3 => M 0 1) h
  change (-2 : ℂ) = 0 at this
  norm_num at this

private theorem weyl_maps (A B : AdjointTest splitLevi)
    (ha : A.G = dualGroup) (hb : B.G = dualGroup)
    (h : ∀ t, A.α (fixed t⁻¹) = B.α (fixed t))
    (Y : Mat 3) (hy : Y ∈ A.space) : matrixAd weyl Y ∈ B.space := by
  refine ⟨?_, (Submodule.mem_iInf _).mpr fun z => Module.End.mem_eigenspace_iff.mpr ?_⟩
  · obtain ⟨c, hc, h0, hd⟩ := hy.1
    have hw : weyl ∈ B.G := hb.symm ▸ weyl_mem
    refine ⟨fun t => weyl * c t * weyl⁻¹, fun t => B.G.mul_mem (B.G.mul_mem hw ?_)
      (B.G.inv_mem hw), by simp [h0], ?_⟩
    · rw [hb, ← ha]
      exact hc t
    · have d := (hd.const_mul weyl.val).mul_const (weyl⁻¹).val
      rw [mul_assoc] at d
      exact d
  · obtain ⟨t, rfl⟩ := fixed.surjective z
    have hw : torus t * weyl = weyl * torus t⁻¹ := by
      rw [← weyl_conj_torus, ← mul_assoc, ← mul_assoc, weyl_mul_self, one_mul, weyl_inv]
    have he : matrixAd (torus t⁻¹) Y = (A.α (fixed t⁻¹) : ℂ) • Y :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hy.2 (fixed t⁻¹))
    rw [fixed_val, ← Adjoint.ad_mul, hw, Adjoint.ad_mul, he, h, map_smul]

/-- Weyl conjugation identifies the two lines. -/
def weylEquiv : positive.space ≃ₗ[ℂ] negative.space where
  toLinearMap := (matrixAd weyl).restrict (weyl_maps positive negative rfl rfl
    (fun t => by rw [positive_fixed, negative_fixed]))
  invFun X := ⟨matrixAd weyl X.val, weyl_maps negative positive rfl rfl
    (fun t => by rw [positive_fixed, negative_fixed, inv_inv]) _ X.property⟩
  left_inv X := by
    apply Subtype.ext
    change matrixAd weyl (matrixAd weyl X.val) = X.val
    rw [← Adjoint.ad_mul, weyl_mul_self, Adjoint.ad_one]
  right_inv X := by
    apply Subtype.ext
    change matrixAd weyl (matrixAd weyl X.val) = X.val
    rw [← Adjoint.ad_mul, weyl_mul_self, Adjoint.ad_one]

theorem negative_finrank : Module.finrank ℂ negative.space = 1 :=
  weylEquiv.finrank_eq.symm.trans positive_finrank

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
