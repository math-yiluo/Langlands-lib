import Langlands.TraceFormula.Ordinary.OutsidePairProduct

/-! # Separation of signed characters by the unramified twists -/

noncomputable section
set_option autoImplicit false
open Classical CategoryTheory AlgebraicGeometry Langlands.GMFamily
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.Global Langlands.Stabilization.Global Langlands.Endoscopy.Data
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

namespace EulerBlock

theorem argument_deriv_zero (B : EulerBlock) (x : ℝ) :
    HasDerivAt (fun u : ℝ => B.argument 0 (u * x))
      ((x : ℂ) * (B.frequency * Complex.I)) 0 := by
  have hd := ((((hasDerivAt_id (0 : ℝ)).mul_const x).ofReal_comp).mul_const
    ((B.frequency : ℂ) * Complex.I)).cexp
  simpa [argument, id] using hd

theorem scaled_eq_of_argument_eq {B C : EulerBlock} (hq : B.q = C.q) {x y : ℝ}
    (h : ∀ u : ℝ, B.argument 0 (u * x) = C.argument 0 (u * y)) :
    B.scale * x = C.scale * y := by
  have hd := B.argument_deriv_zero x
  rw [funext h] at hd
  have he := hd.unique (C.argument_deriv_zero y)
  rw [← mul_assoc, ← mul_assoc] at he
  have hf : x * B.frequency = y * C.frequency := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    exact mul_right_cancel₀ Complex.I_ne_zero he
  unfold frequency at hf
  rw [hq, ← mul_assoc, ← mul_assoc] at hf
  have hh := mul_right_cancel₀ (Real.log_pos C.hq).ne' hf
  rw [mul_neg, mul_neg, neg_inj, mul_comm x, mul_comm y] at hh
  exact hh

end EulerBlock

namespace Satake
open Chamber
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}
  {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  {W : Finset J} {D : W → Weight U} {v : Outside V}

/-- Simultaneous unramified twists at one outside place, in weight coordinates. -/
structure TwistMap (D : W → Weight U) (p : U.Family V) (v : Outside V) where
  twist : StrongDual ℝ J → twistFixed (U.L v.val)
  eval : ∀ t : StrongDual ℝ J, CentralTwist D p (Finset.Subset.refl W) t v (twist t)

/-- Include both the sign and the test scale in the vector seen by the twist. -/
def signedVector (D : W → Weight U) (j : signed W) : J :=
  (signedWeights D j).scale • j.val.2

theorem TwistMap.separates (Z : TwistMap D p v) (hi : Function.Injective (signedVector D)) :
    Function.Injective fun j => (signedTest D p v j).α := by
  intro i j h
  change (signedTest D p v i).α = (signedTest D p v j).α at h
  apply hi
  apply ext_inner_left ℝ
  intro y
  let t := innerSL ℝ y
  change t (signedVector D i) = t (signedVector D j)
  rw [signedVector, signedVector, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine EulerBlock.scaled_eq_of_argument_eq (B := block (signedWeights D i) p v.val)
    (C := block (signedWeights D j) p v.val) rfl ?_
  intro u
  have hz := (Z.eval (u • t)).signed (Finset.Subset.refl (signed W))
  have he : ((signedTest D p v i).α (Z.twist (u • t)) : ℂ) =
      ((signedTest D p v j).α (Z.twist (u • t)) : ℂ) := by rw [h]
  exact (hz i).symm.trans (he.trans (hz j))

theorem signedVector_injective (D : W → Weight U) {c : ℝ} (hc : ∀ w, (D w).scale = c)
    {y : J} (hy : ∀ w ∈ W, 0 < ⟪w, y⟫) : Function.Injective (signedVector D) := by
  rintro ⟨⟨b,w⟩, hw⟩ ⟨⟨d,z⟩, hz⟩ h
  have hw' : w ∈ W := (Finset.mem_product.mp hw).2
  have hz' : z ∈ W := (Finset.mem_product.mp hz).2
  have hn : c ≠ 0 := (hc ⟨w, hw'⟩) ▸ (D ⟨w, hw'⟩).nonzero
  have hne : w ≠ -z := by
    intro he
    have hh := hy w hw'
    rw [he, inner_neg_left] at hh
    exact (neg_neg_of_pos (hy z hz')).not_ge hh.le
  apply Subtype.ext
  cases b <;> cases d <;>
    simp only [signedVector, signedWeights, Weight.inverse, hc, Bool.false_eq_true, ite_false,
      ite_true, neg_smul, ← smul_neg] at h <;>
    have he := smul_right_injective J hn h
  · simp [neg_inj.mp he]
  · exact (hne (neg_eq_iff_eq_neg.mp he)).elim
  · exact (hne he).elim
  · simp [he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R P : Finset E} {k : E → ℝ}

theorem signedVector_chamber (hP : P ∈ parabolics R a) (hk : ∀ β, 0 < k β)
    (D : ↥(P.image (scaledRoot a k)) → Weight U) {c : ℝ} (hc : ∀ w, (D w).scale = c) :
    Function.Injective (signedVector D) := by
  obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.mp hP
  apply signedVector_injective D hc (y := ⟨y, hy.1⟩)
  intro w hw
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hw
  exact (scaledRoot_pos hk hy.1 (mem_posSet.mp hβ).1).mp hβ

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
