import Langlands.TraceFormula.Ordinary.OutsideTransport

/-! Comparing twisted factors by intertwining Frobenius on the adjoint weight spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Classical Polynomial
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.Global Langlands.Stabilization.Global Langlands.LocalFactor
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

namespace EulerBlock

theorem factor_shift {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (B : EulerBlock) (A : Module.End ℂ M) (h : B.poly = eulerPolynomial A)
    (z : ℂ) (t : ℝ) :
    B.factor (z + Complex.I * B.scale * t) 0 =
      ((eulerPolynomial (B.argument 0 t • A)).eval (Complex.exp (-z * Real.log B.q)))⁻¹ := by
  rw [factor, denominator, h, Langlands.Henniart.Extension.eulerPolynomial_smul,
    eval_comp, eval_mul, eval_C, eval_X, argument_eq, argument_eq, ← Complex.exp_add]
  congr 3
  push_cast
  ring

end EulerBlock

namespace Satake

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {U : HeckeSpectrum F G} {W : HeckeSpectrum F H}
  {V : Finset (FinitePlace F)} {p : U.Family V} {q : W.Family V}

/-- The twisted Frobenius action on one adjoint weight space. -/
def twistedRoot (D : Weight U) (p : U.Family V) (v : Outside V)
    (g : FrobeniusLift (U.L v.val).toMatrixLGroup) (t : ℝ) :
    Module.End ℂ (D.test v.val (fun hb => v.property (p.good hb))).space :=
  (block D p v.val).argument 0 t •
    Adjoint.action (D.test v.val (fun hb => v.property (p.good hb))) g.val g.property.1

theorem factor_twistedRoot (D : Weight U) (p : U.Family V) (v : Outside V)
    {g : FrobeniusLift (U.L v.val).toMatrixLGroup} (hg : Quotient.mk _ g = p.value v.val v.property)
    (z : ℂ) (t : ℝ) :
    (block D p v.val).factor (z + Complex.I * D.scale * t) 0 =
      ((eulerPolynomial (twistedRoot D p v g t)).eval
        (Complex.exp (-z * Real.log (Ideal.absNorm v.val.asIdeal))))⁻¹ := by
  have h := block_poly D p v.property
  rw [← hg] at h
  exact EulerBlock.factor_shift (block D p v.val)
    (Adjoint.action (D.test v.val (fun hb => v.property (p.good hb))) g.val g.property.1) h z t

/-- At a good place there are lifts of the two classes and a linear equivalence that
intertwines their twisted actions. -/
def Intertwines (D : Weight U) (D' : Weight W) (p : U.Family V) (q : W.Family V)
    (t s : ℝ) (v : Outside V) : Prop :=
  ∃ (g : FrobeniusLift (U.L v.val).toMatrixLGroup) (g' : FrobeniusLift (W.L v.val).toMatrixLGroup),
    Quotient.mk _ g = p.value v.val v.property ∧ Quotient.mk _ g' = q.value v.val v.property ∧
    ∃ e : (D.test v.val (fun hb => v.property (p.good hb))).space ≃ₗ[ℂ]
          (D'.test v.val (fun hb => v.property (q.good hb))).space,
      ∀ X, e (twistedRoot D p v g t X) = twistedRoot D' q v g' s (e X)

theorem Intertwines.factor {D : Weight U} {D' : Weight W} {t s : ℝ} {v : Outside V}
    (h : Intertwines D D' p q t s v) (z : ℂ) :
    (block D' q v.val).factor (z + Complex.I * D'.scale * s) 0 =
      (block D p v.val).factor (z + Complex.I * D.scale * t) 0 := by
  obtain ⟨g, g', hg, hg', e, he⟩ := h
  have hc : e.conj (twistedRoot D p v g t) = twistedRoot D' q v g' s := by
    apply LinearMap.ext
    intro Y
    change e (twistedRoot D p v g t (e.symm Y)) = _
    rw [he, e.apply_symm_apply]
  rw [factor_twistedRoot D' q v hg', factor_twistedRoot D p v hg,
    ← hc, eulerPolynomial_conj]

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {φ : E →ₗᵢ[ℝ] E'} {P : Finset E} {a : Submodule ℝ E} {P' : Finset E'} {a' : Submodule ℝ E'}
  {D : P → Weight U} {D' : P' → Weight W} {x : E} {y : E'}

theorem matchesAt_of_intertwines
    (h : ∀ (β : P) (β' : P'), φ β = β' →
      (D β).scale = (D' β').scale ∧ ∀ v : Outside V,
        Intertwines (D β) (D' β') p q (coord a x β) (coord a' y β') v) :
    MatchesAt φ a a' D D' p q x y := by
  intro β β' he
  obtain ⟨hs, hi⟩ := h β β' he
  exact ⟨hs, fun v hv z => (hi ⟨v, hv⟩).factor z⟩

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
