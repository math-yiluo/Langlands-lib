import Langlands.TraceFormula.Ordinary.OutsideNormalizer
import Langlands.TraceFormula.Ordinary.OutsideSplitTwist

/-! Central twists of split torus lifts and conjugation by the nontrivial Weyl element. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Langlands.Global Langlands.Global.CompletionPadic
open Langlands.LocalFactor.PadicAbelian Langlands.Stabilization.Global
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

def weylMatrix : Mat 3 ≃ₐ[ℂ] Mat 3 :=
  MulSemiringAction.toAlgEquiv ℂ (Mat 3) (ConjAct.toConjAct weyl)

theorem weylMatrix_apply (g : ComplexGL 3) :
    Units.mapEquiv weylMatrix.toMulEquiv g = weyl * g * weyl⁻¹ := by
  apply Units.ext
  rfl

/-- The fixed centre is inverted and the upper weight goes to the lower one. -/
def weylWeights : Adjoint.WeightEquiv positive negative where
  matrix := weylMatrix
  ambient g := by
    change Units.mapEquiv weylMatrix.toMulEquiv g ∈ dualGroup ↔ g ∈ dualGroup
    rw [weylMatrix_apply]
    exact (Subgroup.mem_normalizer_iff.mp (dualGroup.le_normalizer weyl_mem) g).symm
  center := (fixed.symm.trans (MulEquiv.inv ℂˣ)).trans fixed
  fixed_apply z := by
    obtain ⟨t, rfl⟩ := fixed.surjective z
    change Units.mapEquiv weylMatrix.toMulEquiv (torus t) = torus (fixed.symm (fixed t))⁻¹
    rw [weylMatrix_apply, weyl_conj_torus, MulEquiv.symm_apply_apply]
  weight z := by
    change negative.α (fixed (fixed.symm z)⁻¹) = fixed.symm z
    rw [negative_fixed, inv_inv]

variable {K : Type} [Field K] [NumberField K] {V : Finset (FinitePlace K)}

/-- The central element of the split dual Levi corresponding to a norm twist. -/
def twistAt (v : FinitePlace K) (x : ℝ) : ℂˣ :=
  (HeckeCharacter.unitaryNormPower K x).finiteComponent v (uniformizerUnit (topologicalData v))

theorem twistAt_eq (v : FinitePlace K) (x : ℝ) :
    (twistAt v x : ℂ) = Complex.exp (-(Complex.I * x) * Real.log (Ideal.absNorm v.asIdeal)) := by
  rw [twistAt, HeckeCharacter.unitaryNormPower_finiteComponent,
    HeckeEulerProduct.norm_uniformizerUnit, Real.log_inv]
  push_cast
  congr 1
  ring

local notation "D" => weight K (1 / 2) (by norm_num)

theorem upper_twist (p : (spectrum K).Family V) (v : FinitePlace K) (x : ℝ) :
    (positive.α (fixed (twistAt v x)) : ℂ) = (Satake.block D p v).argument 0 (2 * x) := by
  rw [positive_fixed, twistAt_eq, EulerBlock.argument_eq]
  simp only [Satake.block, weight, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_div, Complex.ofReal_one]
  congr 1
  ring

theorem lower_twist (p : (spectrum K).Family V) (v : FinitePlace K) (x : ℝ) :
    (negative.α (fixed (twistAt v x)) : ℂ) =
      (Satake.block (D).reverse p v).argument 0 (-(2 * x)) := by
  rw [negative_fixed, Units.val_inv_eq_inv_val, twistAt_eq, ← Complex.exp_neg,
    EulerBlock.argument_eq]
  simp only [Satake.block, Satake.Weight.reverse, weight, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one]
  congr 1
  ring

variable (χ : HeckeCharacter K) (h : ramified χ ⊆ V) (ψ : HeckeCharacter K) (k : ramified ψ ⊆ V)

theorem twistedFamily_parameter (v : Outside V) (x : ℝ) :
    (twistedFamily χ h x).value v.val v.property =
      parameter (χ.finiteComponent v.val (uniformizerUnit (topologicalData v.val)) * twistAt v.val x) :=
  rfl

theorem weyl_intertwines (v : Outside V) (x y : ℝ)
    (he : (twistedFamily ψ k y).value v.val v.property =
      reflection ((twistedFamily χ h x).value v.val v.property)) :
    Satake.Intertwines D (D).reverse (family χ V h) (family ψ V k) (2 * x) (-(2 * y)) v := by
  rw [twistedFamily_parameter, twistedFamily_parameter, reflection_parameter] at he
  have he' := parameter.injective he
  let t := χ.finiteComponent v.val (uniformizerUnit (topologicalData v.val))
  let u := ψ.finiteComponent v.val (uniformizerUnit (topologicalData v.val))
  refine Satake.intertwines_of_weightEquiv (g := lift t) (g' := lift u) rfl rfl weylWeights
    (fixed (twistAt v.val x)) (fixed (twistAt v.val y))
    (upper_twist _ _ _) (lower_twist _ _ _) ?_
  change Units.mapEquiv weylMatrix.toMulEquiv (torus t * torus (twistAt v.val x)) =
    torus u * torus (twistAt v.val y)
  rw [weylMatrix_apply, ← map_mul, ← map_mul, weyl_conj_torus]
  exact congrArg torus he'.symm

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
