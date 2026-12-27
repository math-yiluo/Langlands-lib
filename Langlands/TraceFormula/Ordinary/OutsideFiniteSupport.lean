import Langlands.TraceFormula.Ordinary.OutsideRepresentatives
import Langlands.TraceFormula.Ordinary.OutsideFinitePairs
import Langlands.TraceFormula.Ordinary.OutsideConvergence

/-! # Finite corrections as Satake coefficients supported at finitely many places -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

theorem EulerBlock.right_nonzero (B : EulerBlock) :
    ∀ᶠ z in comap Complex.re atTop, B.factor z 0 ≠ 0 := by
  have hr : Tendsto Complex.re (comap Complex.re atTop) atTop := tendsto_comap
  have ht : Tendsto (fun z => B.argument z 0) (comap Complex.re atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_argument, Real.rpow_def_of_pos (zero_lt_one.trans B.hq), mul_neg, ← neg_mul]
    exact Real.tendsto_exp_atBot.comp (hr.const_mul_atTop_of_neg (neg_lt_zero.mpr (Real.log_pos B.hq)))
  have he : Tendsto (fun z => B.denominator z 0) (comap Complex.re atTop) (𝓝 1) := by
    rw [← B.h0]
    exact (B.poly.continuous.tendsto _).comp ht
  exact (he.eventually_ne one_ne_zero).mono fun _ h => inv_ne_zero h

namespace Satake
open OutsideEstimate Chamber
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} (T : Finset (FinitePlace F))

/-- Keep the original weight on `T` and use a zero weight space at every other place. -/
def Weight.onPlaces (d : Weight U) (T : Finset (FinitePlace F)) : Weight U where
  test v hv := if v ∈ T then d.test v hv else d.onLevi.test v hv
  scale := d.scale
  nonzero := d.nonzero

theorem denominator_onPlaces (d : Weight U) (p : U.Family V) (v : FinitePlace F) :
    denominator (d.onPlaces T) p v = if v ∈ T then denominator d p v else 1 := by
  by_cases h : v ∈ T
  · simp [denominator, Weight.onPlaces, h]
  · rw [ite_eq_right h, ← denominator_onLevi d p v]
    simp [denominator, Weight.onPlaces, h]

theorem hasL_onPlaces (d : Weight U) (p : U.Family V) :
    HasL (d.onPlaces T) p (PartialL.finiteEuler T (block d p) d.scale d.nonzero) := by
  have he : ∀ᶠ z in comap Complex.re atTop, ∀ v ∈ T, (block d p v).factor z 0 ≠ 0 :=
    (eventually_all_finset T).mpr fun v _ => (block d p v).right_nonzero
  obtain ⟨σ, hσ⟩ := eventually_atTop.1 (eventually_comap.mp he)
  refine ⟨rfl, σ, fun z hz => ?_⟩
  rw [PartialL.finiteEuler_value]
  refine ⟨?_, Finset.prod_ne_zero_iff.mpr (hσ _ hz.le z rfl)⟩
  let g := (T : Set (FinitePlace F)).mulIndicator fun v => (block d p v).factor z 0
  have hg : HasProd g (∏ v ∈ T, (block d p v).factor z 0) := by
    rw [← show (∏ v ∈ T, g v) = ∏ v ∈ T, (block d p v).factor z 0 from Finset.prod_congr rfl fun v hv =>
      Set.mulIndicator_of_mem (show v ∈ (T : Set _) from hv) _]
    exact hasProd_prod_of_ne_finset_one fun v hv => Set.mulIndicator_of_notMem hv _
  apply hg.congr_fun
  intro v
  by_cases hv : v ∈ V
  · by_cases h : v ∈ T <;>
      simp [g, h, hv, EulerBlock.factor, EulerBlock.denominator, block, denominator]
  · by_cases h : v ∈ T <;>
      simp [g, h, hv, EulerBlock.factor, EulerBlock.denominator, block, denominator_onPlaces,
        EulerBlock.argument, EulerBlock.frequency]

variable {J : Type*} {S : Finset J} (D : S → Weight U) (p : U.Family V)

def testScale (j : J) : ℝ := if h : j ∈ S then (D ⟨j, h⟩).scale else 1

theorem testScale_ne (j : J) : testScale D j ≠ 0 := by
  unfold testScale
  split
  · exact (D _).nonzero
  · exact one_ne_zero

def finiteProducts (j : J) : PartialL :=
  PartialL.finiteEuler T (fun v => blocks D p v j) (testScale D j) (testScale_ne D j)

theorem finiteProducts_eq (j : S) : finiteProducts T D p j.val =
    PartialL.finiteEuler T (block (D j) p) (D j).scale (D j).nonzero := by
  simp [finiteProducts, testScale, j.property, blocks_of_mem]

theorem products_onPlaces : Products (fun j => (D j).onPlaces T) p (finiteProducts T D p) := by
  intro j
  rw [finiteProducts_eq]
  exact hasL_onPlaces T (D j) p

theorem order_onPlaces : FiniteOrder (fun j => (D j).onPlaces T) p :=
  ⟨_, products_onPlaces T D p, fun _ _ => PartialL.finiteEuler_order _ _ _ _⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a L : Submodule ℝ E} {R P : Finset E} {k : E → ℝ}

theorem r_onPlaces (D : P → Weight U) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hL : L ∈ leviSpaces R a) :
    r R a _ p (order_onPlaces T D p) L = finiteCoefficient T (blocks D p) R a P L := by
  rw [r_eq hR ha hP _ hL (products_onPlaces T D p)]
  symm
  exact finiteCoefficient_eq_partial T (blocks D p) (testScale D) (testScale_ne D) hR ha hP hL
    (fun β hβ v _ => by rw [blocks_of_mem v hβ, testScale, dite_eq_left hβ]; rfl)

omit [MeasurableSpace E] [BorelSpace E] in
theorem distinctWeights_onPlaces (hk : ∀ β, 0 < k β) (D : ↥(P.image (scaledRoot a k)) → Weight U) :
    distinctWeights hk (fun j => (D j).onPlaces T) = fun β => (distinctWeights hk D β).onPlaces T := by
  funext β
  unfold distinctWeights supported
  split
  · rfl
  · simp only [Weight.onLevi, Weight.onPlaces, pullWeights, Adjoint.onLevi]
    congr 1
    funext v hv
    split <;> rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem r_same {D D' : P → Weight U} (h : D = D') (hp : FiniteOrder D p)
    (hp' : FiniteOrder D' p) : r R a D p hp = r R a D' p hp' := by subst D'; rfl

theorem distinct_onPlaces (hk : ∀ β, 0 < k β) (D : ↥(P.image (scaledRoot a k)) → Weight U)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a) (hL : L ∈ leviSpaces R a) :
    distinct R hk _ p (order_onPlaces T D p) L =
      finiteCoefficient T (blocks (distinctWeights hk D) p) R a P L := by
  unfold distinct
  rw [r_same p (distinctWeights_onPlaces T hk D) _ (order_onPlaces T _ p)]
  exact r_onPlaces T p _ hR ha hP hL

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
