import Langlands.TraceFormula.Ordinary.OutsideCentralTwist
import Langlands.TraceFormula.Ordinary.OutsideFiniteDeterminant

/-! # Translation of the ordered Euler polynomials by a twist of the class -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix.Norms.Operator
open Langlands.Global Langlands.Stabilization.Global Langlands.LocalFactor
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
open Chamber

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p q : U.Family V}
  {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  {W A Q P : Finset J} {D : W → Weight U}

/-- Changing the class preserves the prescribed character values for a central twist. -/
def TwistMap.rebase {v : Outside V} (Z : TwistMap D p v) (q : U.Family V) : TwistMap D q v where
  twist := Z.twist
  eval := Z.eval

def RadicalPair.rebase {v : Outside V} (N : RadicalPair D p A Q P v) (q : U.Family V) :
    RadicalPair D q A Q P v where
  first := N.first
  second := N.second
  closedFirst := N.closedFirst
  closedSecond := N.closedSecond
  lieFirst := N.lieFirst
  lieSecond := N.lieSecond

variable (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
  (N : ∀ v : Outside V, RadicalPair D p A Q P v)

theorem pairPolynomial_lift (t : StrongDual ℝ J) (v : Outside V)
    (x : FrobeniusLift (U.L v.val).toMatrixLGroup) (hx : Quotient.mk _ x = p.value v.val v.property)
    (z : twistFixed (U.L v.val)) (hz : CentralTwist D p (Finset.Subset.refl W) t v z) :
    pairPolynomial Z hi N t v = eulerPolynomial ((N v).rho ((Z v).separates hi) x z) := by
  rw [pairPolynomial_eq]
  have hinj := (Z v).separates hi
  refine denominator_eq_actionOn (signedWeights D) p (pair_subset W A Q P) _ v x hx z
    (hz.signed _) ?_ _ ((N v).lie hinj)
  intro i j e
  have he := @hinj ⟨i.val, pair_subset W A Q P i.property⟩ ⟨j.val, pair_subset W A Q P j.property⟩ e
  exact Subtype.ext (congrArg (fun b : Chamber.signed W => b.val) he)

theorem pairPolynomial_congr (Z' : ∀ v : Outside V, TwistMap D p v)
    (N' : ∀ v : Outside V, RadicalPair D p A Q P v) {t u : StrongDual ℝ J}
    (he : ∀ w ∈ A, t w = u w) : pairPolynomial Z hi N t = pairPolynomial Z' hi N' u := by
  funext v
  rw [pairPolynomial_eq, pairPolynomial_eq, Chamber.denominator, Chamber.denominator]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hm : j.2 ∈ A := (Finset.mem_filter.mp hj).2.1.1
  rw [he _ hm]

theorem TwistMap.eval_mul {v : Outside V} (Y : TwistMap D p v) (t u : StrongDual ℝ J) :
    CentralTwist D p (Finset.Subset.refl W) (t + u) v (Y.twist t * Y.twist u) := by
  intro j
  rw [map_mul, Units.val_mul, Y.eval t j, Y.eval u j]
  simp [EulerBlock.argument, add_mul, Complex.exp_add]

/-- Translate the outside classes at the indicated spectral parameter. -/
def translated (t : StrongDual ℝ J)
    (ht : ∀ v, star ((Z v).twist t).val = ((Z v).twist t).val⁻¹) : U.Family V :=
  twistFamily p (fun v => (Z v).twist t) ht

variable (t : StrongDual ℝ J) (ht : ∀ v, star ((Z v).twist t).val = ((Z v).twist t).val⁻¹)

theorem pairPolynomial_translated (u : StrongDual ℝ J) :
    pairPolynomial (fun v => (Z v).rebase (translated Z t ht)) hi
      (fun v => (N v).rebase (translated Z t ht)) u = pairPolynomial Z hi N (t + u) := by
  funext v
  let x := (p.value v.val v.property).out
  have hx : Quotient.mk _ x = p.value v.val v.property := Quotient.out_eq _
  let y := twistLift ((Z v).twist t) (ht v) x
  have hy : Quotient.mk _ y = (translated Z t ht).value v.val v.property :=
    congrArg (twistClass ((Z v).twist t) (ht v)) hx
  rw [pairPolynomial_lift _ _ _ u v y hy ((Z v).twist u) ((Z v).eval u),
    pairPolynomial_lift Z hi N (t + u) v x hx _ ((Z v).eval_mul t u)]
  apply congrArg eulerPolynomial
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  change matrixAd (x.val * ((Z v).twist t).val * ((Z v).twist u).val) X.val =
    matrixAd (x.val * (((Z v).twist t).val * ((Z v).twist u).val)) X.val
  rw [mul_assoc]

theorem orderedRatio_translated (u : StrongDual ℝ J) :
    orderedRatio (fun v => (Z v).rebase (translated Z t ht)) hi
      (fun v => (N v).rebase (translated Z t ht)) u = orderedRatio Z hi N (t + u) := by
  rw [orderedRatio, orderedRatio, pairPolynomial_translated]

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
