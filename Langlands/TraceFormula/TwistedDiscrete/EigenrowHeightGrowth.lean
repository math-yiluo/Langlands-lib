import Langlands.TraceFormula.TwistedDiscrete.RankOneHeightCriterion
import Langlands.Global.CanonicalSmoothingGrowth
import Langlands.Global.AdelicReproducingKernelProof
import Langlands.Global.AdelicParabolicConstantTermGrowth
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding

/-! # A common polynomial degree for eigenrows and their constant terms -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Topology
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open scoped CompactlySupported
open RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {N n : ℕ} {rho : MatrixRepresentation G (Fin N)} {r : ℕ}
local notation "A" => AdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "S" => FinitePlotSmoothRationalFunctions F G

/-- A matrix-height bound with specified integral degree, allowing the leading
constant to depend on the function. -/
def HasPolynomialHeightBound (rho : MatrixRepresentation G (Fin N)) (r : ℕ) (f : A → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖f g‖ ≤ C * adelicHeight F G rho g ^ r

section ConstantTerm
open AdelicSubgroupPoints
variable (fam : StandardParabolicFamily F G)
local notation "rad(" J ")" => SubgroupFunctor.range (fam.iU J ≫ fam.p J)
local notation "μ(" J ")" => normalizedRationalQuotientHaarMeasure F G (rad(J))

/-- Averaging along the adelic radical preserves the same degree. -/
theorem HasPolynomialHeightBound.constantTerm (hN : 0 < N) (Q : StandardIndex F G fam.i fam.ν)
    {f : A → ℂ} (hf : HasPolynomialHeightBound rho r f)
    (hInv : IsLeftInvariantUnder F G (rationalImage F (fam.p Q)) f) :
    HasPolynomialHeightBound rho r (fam.constantTerm Q f) := by
  let j := fam.iU Q ≫ fam.p Q
  let V := adelicPoints F G (rad(Q))
  let Δ := AdelicSubgroupPoints.rationalSubgroup F G (rad(Q))
  let : IsClosed (V : Set A) := isClosed_adelicPoints_range F G j
  let : CompactSpace (RationalQuotient F G (rad(Q))) := fam.compactSpace_radicalRationalQuotient Q
  let : IsProbabilityMeasure (μ(Q)) := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G (rad(Q))
  let H := adelicHeight F G rho
  have hH (x : A) : 0 ≤ H x := zero_le_one.trans (one_le_adelicHeight F G rho hN x)
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨B, hB⟩ := exists_le_of_compactSpace_leftCosetSpace Δ (fun n : V => H n.val)
    ((continuous_adelicHeight F G rho hN).comp continuous_subtype_val)
  have hB0 : 0 ≤ B := by
    obtain ⟨δ, _, hd⟩ := hB 1
    exact (hH (δ * (1 : V)).val).trans hd
  refine ⟨C * B ^ r, mul_nonneg hC (pow_nonneg hB0 _), fun g => ?_⟩
  change ‖∫ q : RationalQuotient F G (rad(Q)), f ((Quotient.out q : V).val * g) ∂μ(Q)‖ ≤
    C * B ^ r * H g ^ r
  refine (norm_integral_le_of_norm_le_const (C := C * B ^ r * H g ^ r)
    (Filter.Eventually.of_forall fun q => ?_)).trans_eq (by simp)
  let v : V := Quotient.out q
  obtain ⟨δ, hδ, hδB⟩ := hB v
  let w : V := δ * v
  have hδQ : δ.val ∈ rationalImage F (fam.p Q) :=
    rationalImage_comp_le _ _ ((mem_rationalSubgroup_range_iff j δ).mp hδ)
  have heq : f (w.val * g) = f (v.val * g) := by
    change f ((δ.val * v.val) * g) = f (v.val * g)
    rw [mul_assoc, hInv _ hδQ]
  change ‖f (v.val * g)‖ ≤ _
  rw [← heq]
  have hw : H (w.val * g) ≤ B * H g :=
    (adelicHeight_mul_le F G rho hN _ _).trans (mul_le_mul_of_nonneg_right hδB (hH g))
  calc
    ‖f (w.val * g)‖ ≤ C * H (w.val * g) ^ r := hf _
    _ ≤ C * (B * H g) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hH _) hw r) hC
    _ = C * B ^ r * H g ^ r := by rw [mul_pow, mul_assoc]

end ConstantTerm

open Langlands.Stabilization.Spectral
variable (𝓓 : ProperLevi.InductionData F G)

/-- A single degree works for every represented eigenrow, independently of the
level, differential operator and eigenvalue. -/
theorem exists_eigenrow_heightBound (hN : 0 < N) (hrho : IsClosedSubgroup rho) :
    ∃ m : ℕ, ∀ {n : ℕ} {X : Fin n → smoothModel F 𝓓.d}
      {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {x : E} {s : ℝ} {f : S},
      RepresentsEigenrow 𝓓 X U x s f → HasPolynomialHeightBound rho m (evaluate F G f.val) := by
  obtain ⟨m, hm⟩ := exists_uniform_canonicalL2Smoothing_bound 𝓓.hG rho hN hrho
  refine ⟨m, ?_⟩
  intro n X U x s f hf
  let φ := evaluate F G f.val
  obtain ⟨k, hk, hkc, hrep⟩ := adelicReproducingKernel F G 𝓓.hG 𝓓.K 𝓓.hsmooth 𝓓.hcalc
    𝓓.hmax φ hf.1.1 hf.1.2.1 hf.1.2.2.1 hf.1.2.2.2.1
  let u : C_c(A, ℂ) := ⟨⟨k, hk⟩, hkc⟩
  obtain ⟨C, hC, hku⟩ := hm u
  have he : canonicalL2Smoothing u x = φ := by
    rw [canonicalL2Smoothing_eq_rightConvolution 𝓓.hG hf.2.1 hf.2.2.1]
    funext g
    refine Eq.trans ?_ (hrep g).symm
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun a => mul_comm (k a) (φ (g * a))
  refine ⟨C * ‖x‖, mul_nonneg hC (norm_nonneg _), fun g => ?_⟩
  have h := hku x g
  rw [he, mul_right_comm] at h
  exact h

/-- The same uniform estimate for the minimal constant terms. -/
theorem exists_eigenrow_constantTerm_heightBound (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
    {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) :
    ∃ m : ℕ, ∀ {n : ℕ} {X : Fin n → smoothModel F 𝓓.d}
      {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {x : E} {s : ℝ} {f : S},
      RepresentsEigenrow 𝓓 X U x s f →
        HasPolynomialHeightBound rho m (constantTerm F i ν ∅ (evaluate F G f.val)) := by
  obtain ⟨m, hm⟩ := exists_eigenrow_heightBound 𝓓 hN hrho
  refine ⟨m, ?_⟩
  intro n X U x s f hf
  let fam := StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
  let φ := evaluate F G f.val
  have hcomp : fam.iU fam.bot ≫ fam.p fam.bot = Standard.unipotentHom i ν ∅ :=
    Standard.unipotentToParabolic_comp i ν ∅
  have he : fam.constantTerm fam.bot φ = constantTerm F i ν ∅ φ :=
    congrFun (Idempotence.subgroupConstantTerm_congr_hom (F := F) hcomp) φ
  rw [← he]
  exact (hm hf).constantTerm fam hN fam.bot fun a ha =>
    hf.1.1 a (rationalImage_le_rationalSubgroup _ ha)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
