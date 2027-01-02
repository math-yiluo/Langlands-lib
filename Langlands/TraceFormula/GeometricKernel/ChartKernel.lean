import Langlands.TraceFormula.GeometricKernel.CompactLift
import Langlands.TraceFormula.GeometricKernel.ComparisonProof
import Langlands.TraceFormula.GeometricKernel.FamilyComparison
import Langlands.TraceFormula.GeometricKernel.FixedExpansion
import Langlands.TraceFormula.Ordinary.Evaluation

/-! # The modified kernel for a test on the norm-one chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "X" => NormOneRationalQuotient F G
local notation "μ" => normOneRationalQuotientHaarMeasure F G
local notation "π₁" => RestrictionSplitCentre.canonicalNormOneProjection D.reductive
local notation "τ" => adelicPointsIso F θ
local notation "R" => roots b.perm
local notation "L" => fun I => GeometricKernel.Adelic.levi D.i D.ν (R I)
local notation "N" => fun I => unipotent D.i D.ν (R I)
local notation "K" => fun I => kernel D.i D.ν D.reductive (R I) θ
local notation "kQ" => quotientDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction

/-- The test evaluated at the twisted translate with radical on the right
of the rational twisted Levi element. -/
def chartRow (f : H → ℂ) (I : Index b.perm) (x y : A) (m : L I) (n : N I) : ℂ :=
  f (π₁ (x⁻¹ * m.val * (τ) (n.val * y)))

/-- Full radical Haar measure normalized by the rational lattice. -/
def chartRadicalMeasure (I : Index b.perm) : Measure (N I) :=
  haveI : IsClosed (N I : Set (A)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (Standard.unipotentHom D.i D.ν (R I))
  AdelicSubgroupPoints.normalizedHaarMeasure F G (radical D.i D.ν (R I))

/-- The standard twisted parabolic kernel in the chart with trivial character. -/
def chartKernel (f : H → ℂ) (I : Index b.perm) (x y : A) : ℂ :=
  ∫ n, ∑' m, D.chartRow b f I x y m n ∂D.chartRadicalMeasure b I

/-- The signed sum of the chart kernels on the norm-one rational quotient. -/
def chartDiagonal (f : H → ℂ) (p : V D.torus) : X → ℂ :=
  normOneFamily D.reductive D.maximal D.reflections b D.iwasawa D.restriction p (D.chartKernel b f)

/-- Integral of the modified kernel before specialization to the Weyl origin. -/
def chartIntegral (f : H → ℂ) (p : V D.torus) : ℂ :=
  ∫ q, D.chartDiagonal b f p q ∂μ

variable (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)

local notation "dν" => D.chartRadicalMeasure b
local notation "ρ" => D.chartRow b

include hθ in
set_option maxHeartbeats 1000000 in
/-- Both orders of integration in the parabolic kernel, with absolute
convergence, and comparison to the full adelic kernel. -/
theorem chartKernel_comparison (g : tests F G) (f : H → ℂ)
    (he : canonicalNormOneAverage F G D.reductive g.val = f) (I : Index b.perm) (x y : A) :
    (∀ n, Summable (fun m => ρ f I x y m n)) ∧
    (∀ m, Integrable (ρ f I x y m) (dν I)) ∧
    Summable (fun m => ∫ n, ‖ρ f I x y m n‖ ∂dν I) ∧
    Integrable (fun n => ∑' m, ρ f I x y m n) (dν I) ∧
    HasSum (fun m => ∫ n, ρ f I x y m n ∂dν I) (D.chartKernel b f I x y) ∧
    D.chartKernel b f I x y = K I 1 g.val Set.univ x y := by
  have hr := (((comparison F G D.reductive D.torus D.i D.maximal D.ν D.generic θ hθ b).2
    g.val g.property.1.1 g.property.2.1).2.2 1 I).2 x y
  simp only [average_eq_comp_projection,he,MonoidHom.one_apply,Circle.coe_one,one_mul,
    Function.comp_apply] at hr
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hr
  have hK : K I 1 g.val Set.univ x y = D.chartKernel b f I x y := h₆
  refine ⟨h₁,h₂,h₃,h₄,?_,hK.symm⟩
  rw [← hK]
  exact h₅

include hθ in
theorem chartRow_normOne (f : H → ℂ) (I : Index b.perm) (x y : H) (m : L I) (n : N I) :
    ∃ z : H, z.val = x.val⁻¹ * m.val * (τ) (n.val * y.val) ∧
      ρ f I x.val y.val m n = f z := by
  have hm := (((comparison F G D.reductive D.torus D.i D.maximal D.ν D.generic θ hθ b).2
    (0 : tests F G).val (0 : tests F G).property.1.1 (0 : tests F G).property.2.1).2.2 1 I).1 x y m n
  exact ⟨⟨_,hm⟩,rfl,congrArg f (canonicalNormOneProjection_coe D.reductive ⟨_,hm⟩)⟩

include hθ hb

set_option maxHeartbeats 1100000 in
theorem chartDiagonal_eq (g : tests F G) (f : H → ℂ)
    (he : canonicalNormOneAverage F G D.reductive g.val = f) (p : V D.torus) :
    D.chartDiagonal b f p = kQ p 1 g.val Set.univ ∘
      canonicalNormOneQuotientHomeomorph F G D.reductive := by
  have hk : D.chartKernel b f = fun I => K I 1 g.val Set.univ := by
    funext I x y
    exact (D.chartKernel_comparison b hθ g f he I x y).2.2.2.2.2
  funext q
  have hx : canonicalNormOneQuotientHomeomorph F G D.reductive q =
      LeftCosetSpace.mk (canonicalRationalSubgroup F G) q.out.val := by
    rw [coe_canonicalNormOneQuotientHomeomorph]
    exact (congrArg (normOneToQuotient F G (canonicalRestrictionTorus F G)
      (canonicalRestrictionComponent F G)) (Quotient.out_eq q)).symm
  rw [chartDiagonal,hk,Function.comp_apply,hx,D.quotientDiagonal_mk b hθ hb
    (ω := 1) continuous_const (fun _ _ => rfl) (fun _ _ => rfl) (.inl rfl) g]
  rfl

set_option maxHeartbeats 1000000 in
theorem chartIntegral_eq (g : tests F G) (f : H → ℂ)
    (he : canonicalNormOneAverage F G D.reductive g.val = f) :
    (∀ p, Integrable (D.chartDiagonal b f p) (μ)) ∧
    D.chartIntegral b f = D.integrated b 1 Set.univ g.val := by
  let : BorelSpace (CanonicalQuotient F G) :=
    canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.reductive
  let e := (canonicalNormOneQuotientHomeomorph F G D.reductive).toMeasurableEquiv
  have hm : MeasurePreserving e (μ) (canonicalMeasure F G) :=
    measurePreserving_canonicalNormOneQuotientHomeomorph F G D.reductive
  constructor
  · intro p
    rw [D.chartDiagonal_eq b hθ hb g f he]
    exact (hm.integrable_comp_emb e.measurableEmbedding).mpr
      ((D.integrated_polynomial b hθ hb (ω := 1) continuous_const (fun _ _ => rfl)
        (fun _ _ => rfl) (.inl rfl) g).1 p)
  · funext p
    rw [chartIntegral,D.chartDiagonal_eq b hθ hb g f he]
    exact hm.integral_comp e.measurableEmbedding (kQ p 1 g.val Set.univ)

theorem chartIntegral_polynomial (f : restrictions F G) :
    (∀ p, Integrable (D.chartDiagonal b f.val p) (μ)) ∧
    D.chartIntegral b f.val ∈ polynomialFunctions (V D.torus) (Nat.card (Orbit b.perm)) ∧
    ∀ z : V D.torus, (∀ a, D.chamber.root a z = 0) → ∀ u,
      D.chartIntegral b f.val (u + z) = D.chartIntegral b f.val u := by
  obtain ⟨hi,he⟩ := D.chartIntegral_eq b hθ hb (liftTest D.reductive f) f.val
    (canonicalNormOneAverage_compactLift D.reductive f.val)
  rw [he]
  exact ⟨hi,(D.integrated_polynomial b hθ hb (ω := 1) continuous_const (fun _ _ => rfl)
    (fun _ _ => rfl) (.inl rfl) (liftTest D.reductive f)).2⟩

/-- The compact-domain geometric distribution at the chosen Weyl origin. -/
def chartValue : restrictions F G →ₗ[ℂ] ℂ :=
  (D.integralFunctional b hθ hb (ω := 1) continuous_const (fun _ _ => rfl) (fun _ _ => rfl)
    (.inl rfl) D.origin).comp (liftTest D.reductive)

theorem chartValue_apply (f : restrictions F G) :
    D.chartValue b hθ hb f = D.chartIntegral b f.val D.origin := by
  refine (D.integralFunctional_apply b hθ hb (ω := 1) continuous_const
    (fun _ _ => rfl) (fun _ _ => rfl) (.inl rfl) D.origin (liftTest D.reductive f)).trans ?_
  exact congrFun (D.chartIntegral_eq b hθ hb (liftTest D.reductive f) f.val
    (canonicalNormOneAverage_compactLift D.reductive f.val)).2.symm D.origin

omit hθ hb in
theorem chartValue_ordinary (hfix : FixesPair D.i D.ν (Iso.refl G))
    (htr : D.identityAction.Transports) (f : restrictions F G) :
    D.chartValue D.identityAction hfix htr f =
      normOneEvaluation D.ordinaryExpansion (.inl rfl) f := by
  change D.continued D.identityAction 1 (Nat.card (Orbit D.identityAction.perm)) Set.univ
    (liftTest D.reductive f).val D.origin = D.continued D.identityAction 1 D.degree Set.univ
      (liftTest D.reductive f).val D.origin
  rw [D.identityOrbit_card]

omit hθ hb in
theorem chartIntegral_ordinary (g : tests F G) :
    D.chartIntegral D.identityAction (restrictTest F G g) D.origin = D.value g.val := by
  have hfix : FixesPair D.i D.ν (Iso.refl G) := by
    simp [FixesPair, Preserves, SubgroupFunctor.comap_id]
  have htr := (based F G D.reductive D.torus D.i D.maximal D.ν D.generic _ hfix).2 D.identityAction
  exact (D.chartValue_apply D.identityAction hfix htr ((restrictTest F G).rangeRestrict g)).symm.trans
    ((D.chartValue_ordinary hfix htr _).trans (normOneEvaluation_total D.ordinaryExpansion g))

end Langlands.TraceFormula.Ordinary.Truncation.Data
