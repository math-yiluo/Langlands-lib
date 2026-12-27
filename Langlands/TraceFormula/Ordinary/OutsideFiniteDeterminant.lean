import Langlands.TraceFormula.Ordinary.OutsideFiniteSupport
import Langlands.TraceFormula.Ordinary.OutsideDeterminantRatio

/-! # Finite products of the ordered determinants -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ComplexConjugate Matrix.Norms.Operator
open Langlands.Global Langlands.Stabilization.Global Langlands.LocalFactor
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

theorem EulerBlock.argument_mul (B : EulerBlock) (s : ℂ) (t : ℝ) :
    B.argument 0 t * (B.q : ℂ) ^ (-s) = B.argument s t := by
  rw [← spectralParameter_eq_cpow B.q (zero_lt_one.trans B.hq)]
  change B.argument 0 t * Complex.exp (-s * (Real.log B.q : ℂ)) = _
  rw [EulerBlock.argument, EulerBlock.argument, ← Complex.exp_add]
  simp [add_comm]

namespace Satake
open Chamber
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V T : Finset (FinitePlace F)} {p : U.Family V}
  {J : Type*} {W A Q P : Finset J} {D : W → Weight U}

theorem finiteProducts_line (T : Finset (FinitePlace F)) (D : W → Weight U) (p : U.Family V)
    (j : W) (s : ℂ) (t : ℝ) :
    (finiteProducts T D p j.val).value ((finiteProducts T D p j.val).line s t) =
      ∏ v ∈ T, (block (D j) p v).factor s t := by
  rw [finiteProducts_eq, PartialL.finiteEuler_value]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp [EulerBlock.factor, EulerBlock.denominator, EulerBlock.argument_eq,
    PartialL.line, PartialL.finiteEuler, block]

theorem signedL_finite (h : Disjoint T V) (hs : StarCompatible D p) (hu : Unitary p)
    (j : signed W) (s : ℂ) (t : ℝ) :
    (signedL (finiteProducts T D p) j.val).value ((signedL (finiteProducts T D p) j.val).line s t) =
      ∏ v ∈ T, (block (signedWeights D j) p v).factor s t := by
  obtain ⟨⟨b,w⟩, hj⟩ := j
  have hw : w ∈ W := (Finset.mem_product.mp hj).2
  cases b
  · let l := finiteProducts T D p w
    change conj (l.value (conj (l.reflect.line s t))) =
      ∏ v ∈ T, (block (D ⟨w, hw⟩).inverse p v).factor s t
    rw [PartialL.reflect_line]
    have he := finiteProducts_line T D p ⟨w, hw⟩ (conj s) t
    change l.value (l.line (conj s) t) = _ at he
    rw [he, map_prod]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [← (hs.opposite hu ⟨w,hw⟩ v (Finset.disjoint_left.mp h hv)).factor, starRingEnd_self_apply]
  · exact finiteProducts_line T D p ⟨w, hw⟩ s t

variable [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
  (N : ∀ v : Outside V, RadicalPair D p A Q P v) (t : StrongDual ℝ J)

theorem pairPolynomial_eq (v : Outside V) : pairPolynomial Z hi N t v =
    Chamber.denominator (pairIndices W A Q P) (blocks (signedWeights D) p v.val) (fun j => t j.2) := by
  have hinj := (Z v).separates hi
  symm
  refine denominator_eq_actionOn (signedWeights D) p (pair_subset W A Q P) _ v
    (p.value v.val v.property).out (Quotient.out_eq _) ((Z v).twist t) (((Z v).eval t).signed _)
    ?_ _ ((N v).lie hinj)
  intro i j e
  have he := @hinj ⟨i.val, pair_subset W A Q P i.property⟩ ⟨j.val, pair_subset W A Q P j.property⟩ e
  exact Subtype.ext (congrArg (fun b : Chamber.signed W => b.val) he)

theorem pairPolynomial_factor (v : Outside V) (s : ℂ) :
    ((pairPolynomial Z hi N t v).eval ((Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)))⁻¹ =
      ∏ j ∈ pairIndices W A Q P, (blocks (signedWeights D) p v.val j).factor s (t j.2) := by
  rw [pairPolynomial_eq, Chamber.denominator, Polynomial.eval_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  let B := blocks (signedWeights D) p v.val j
  have hn : (Ideal.absNorm v.val.asIdeal : ℂ) = (B.q : ℂ) := by
    simp [B, blocks_of_mem v.val (pair_subset W A Q P hj), block]
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hn,
    EulerBlock.argument_mul]
  rfl

/-- Evaluate the finite product directly on the Lie algebra intersections. -/
def finiteValue (h : Disjoint T V) (s : ℂ) : ℂ :=
  ∏ v ∈ T.attach, ((pairPolynomial Z hi N t ⟨v.val, Finset.disjoint_left.mp h v.property⟩).eval
    ((Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)))⁻¹

theorem finiteValue_eq (h : Disjoint T V) (hs : StarCompatible D p) (hu : Unitary p) (s : ℂ) :
    finiteValue Z hi N t h s = pairL W A Q P (finiteProducts T D p) t s := by
  unfold finiteValue pairL value
  trans ∏ v ∈ T.attach, ∏ j ∈ pairIndices W A Q P,
    (blocks (signedWeights D) p v.val j).factor s (t j.2)
  · exact Finset.prod_congr rfl fun v _ =>
      pairPolynomial_factor Z hi N t ⟨v.val, Finset.disjoint_left.mp h v.property⟩ s
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := pair_subset W A Q P hj
  simp only [blocks_of_mem _ hj']
  exact (T.prod_attach (fun v => (block (signedWeights D ⟨j,hj'⟩) p v).factor s (t j.2))).trans
    (signedL_finite h hs hu ⟨j,hj'⟩ s (t j.2)).symm

def finiteRatio (h : Disjoint T V) := finiteValue Z hi N t h 0 / finiteValue Z hi N t h 1

theorem finiteRatio_eq (h : Disjoint T V) (hs : StarCompatible D p) (hu : Unitary p) :
    finiteRatio Z hi N t h = pairRatio W A Q P (finiteProducts T D p) t := by
  rw [finiteRatio, finiteValue_eq Z hi N t h hs hu, finiteValue_eq Z hi N t h hs hu, pairRatio]

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
