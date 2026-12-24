import Langlands.TraceFormula.GeometricKernel.WeightedSum
import Langlands.TraceFormula.GeometricKernel.ParameterFiber

/-! # Polynomial dependence of the geometric integral at all truncation parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
open ArthurParabolicSpaces TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones
open scoped NNReal

local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "dr" => fiberMeasure D b
local notation "d₀" => fiberDiagonal D b

variable (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)

local notation "H" => canonicalRationalSubgroup F G
local notation "Q" => CanonicalQuotient F G
local notation "dm" => canonicalMeasure F G
local notation "Q₁" => NormOneRationalQuotient F G
local notation "dm₁" => normOneRationalQuotientHaarMeasure F G
local notation "k₀" => GeometricKernel.Adelic.diagonal D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction
local notation "kQ" => quotientDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction

local notation "u₀" => parameterIntegrand D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction
local notation "w₀" => displacementWeight D b

/-- Coefficient of the displacement weight at a fixed base point. -/
def parameterCoefficient (ω : A →* Circle) (s : Set A) (f : A → ℂ) (J : Index b.perm)
    (t : V D.torus) : ℂ :=
  (D.parameterFactor b J : ℂ) * ∫ r, d₀ J t ω f s 0 r ∂(dr J)

local notation "a₀" => parameterCoefficient D b

variable {ω : AdelicGroupPoints F G →* Circle} {s : Set (AdelicGroupPoints F G)}
  (hω : Continuous ω) (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hs : s = Set.univ ∨ ∃ O : Classes θ, s = O.val)

include hθ hb hω hωΓ hωZ hs

set_option maxHeartbeats 1000000 in
private theorem parameter_unfold (f : tests F G) (J : Index b.perm) (t X : V D.torus)
    (hint : Integrable (d₀ J t ω f.val s 0) (dr J)) :
    let v := fun x : A => ∑' c : Cosets b.perm J, u₀ J t X ω f.val s (c.out.val * x)
    Integrable (fun q : Q₁ => v q.out.val) dm₁ ∧
      ∫ q : Q₁, v q.out.val ∂dm₁ = a₀ ω s f.val J t * w₀ J X := by
  obtain ⟨hr,htw⟩ := D.coarse_stability b hθ hb hs
  have hk := parabolic_kernel_invariance D.reductive D.maximal D.generic b hb hω hωΓ hωZ
    f.property.1.1 f.property.2.1 hr htw
  have hm := continuous_kernel D.reductive D.maximal D.generic b hb hω hωΓ hωZ
    f.property.1.1 f.property.2.1 hr
  obtain ⟨hi,he⟩ := D.integral_parameterIntegrand b hb hω hωΓ hωZ f.property.1.1
    f.property.2.1 hr htw J t X hint
  let v := fun x : A => ∑' c : Cosets b.perm J, u₀ J t X ω f.val s (c.out.val * x)
  have hp := unfold_parabolicNormOne b J (u := u₀ J t X ω f.val s) (v := v)
    (measurable_parameterIntegrand D.reductive D.maximal D.generic D.reflections b D.iwasawa
      D.restriction hm J t X) (by
      intro a ha x
      have hP := (kernelStructure F G D.reductive D.torus D.i D.maximal D.ν D.generic θ b hb J).2.2.2.1
      exact parameterIntegrand_mul D.reductive D.maximal D.generic D.reflections b D.iwasawa
        D.restriction hk J t X (a := ⟨a,hP ha⟩) ha x) (fun _ => rfl) hi
  refine ⟨hp.1, hp.2.trans (he.trans ?_)⟩
  rw [parameterCoefficient, mul_comm (w₀ J X), mul_assoc]

set_option maxHeartbeats 1200000 in
/-- A single integrable family of profiles suffices for the entire parameter space. -/
theorem integrated_add (f : tests F G) (t X : V D.torus)
    (hint : ∀ J : Index b.perm, Integrable (d₀ J t ω f.val s 0) (dr J)) :
    let := indices D.reductive D.maximal b.perm
    Integrable (kQ (t + X) ω f.val s) dm ∧
      D.integrated b ω s f.val (t + X) = ∑ J, a₀ ω s f.val J t * w₀ J X := by
  let := indices D.reductive D.maximal b.perm
  let : BorelSpace Q := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.reductive
  let e := (canonicalNormOneQuotientHomeomorph F G D.reductive).toMeasurableEquiv
  have he : MeasurePreserving e dm₁ dm :=
    measurePreserving_canonicalNormOneQuotientHomeomorph F G D.reductive
  obtain ⟨hr,htw⟩ := D.coarse_stability b hθ hb hs
  have hk := parabolic_kernel_invariance D.reductive D.maximal D.generic b hb hω hωΓ hωZ
    f.property.1.1 f.property.2.1 hr htw
  let v := fun (J : Index b.perm) (q : Q₁) =>
    ∑' c : Cosets b.perm J, u₀ J t X ω f.val s (c.out.val * q.out.val)
  have hu (J) : Integrable (v J) dm₁ ∧ ∫ q, v J q ∂dm₁ = a₀ ω s f.val J t * w₀ J X :=
    D.parameter_unfold b hθ hb hω hωΓ hωZ hs f J t X (hint J)
  have hcomp : kQ (t + X) ω f.val s ∘ e = fun q => ∑ J, v J q := by
    funext q
    have hx : e q = LeftCosetSpace.mk H q.out.val := by
      change canonicalNormOneQuotientHomeomorph F G D.reductive q = _
      rw [coe_canonicalNormOneQuotientHomeomorph]
      exact (congrArg (normOneToQuotient F G (canonicalRestrictionTorus F G)
        (canonicalRestrictionComponent F G)) (Quotient.out_eq q)).symm
    rw [Function.comp_apply, hx, D.quotientDiagonal_mk b hθ hb hω hωΓ hωZ hs f]
    exact diagonal_add D.reductive D.maximal D.generic D.reflections b D.iwasawa D.restriction
      hk cutoffBounds t X q.out.val
  constructor
  · apply (he.integrable_comp_emb e.measurableEmbedding).mp
    rw [hcomp]
    exact integrable_finsetSum _ (fun J _ => (hu J).1)
  · change (∫ q, kQ (t + X) ω f.val s q ∂dm) = _
    rw [← he.integral_comp' (kQ (t + X) ω f.val s)]
    change ∫ q, (kQ (t + X) ω f.val s ∘ e) q ∂dm₁ = _
    rw [hcomp, integral_finsetSum _ (fun J _ => (hu J).1)]
    exact Finset.sum_congr rfl fun J _ => (hu J).2

set_option maxHeartbeats 1200000 in
/-- Absolute convergence, polynomiality and invariance along the common kernel
of the simple roots on the full parameter space, for the total diagonal or any class. -/
theorem integrated_polynomial (f : tests F G) :
    (∀ u, Integrable (kQ u ω f.val s) dm) ∧
    D.integrated b ω s f.val ∈ polynomialFunctions (V D.torus) (Nat.card (Orbit b.perm)) ∧
    ∀ z : V D.torus, (∀ a, D.chamber.root a z = 0) → ∀ u,
      D.integrated b ω s f.val (u + z) = D.integrated b ω s f.val u := by
  let := indices D.reductive D.maximal b.perm
  obtain ⟨c,hc⟩ := D.weightedRelative b hθ hb
  obtain ⟨h,hh⟩ := D.chamber.exists_step c 0
  let t : V D.torus := 0 + (0 + 1 : ℕ) • h
  have hint (J) := (hc t (hh 0) ω s hω hωΓ hωZ hs f J).1
  have hu (u) := D.integrated_add b hθ hb hω hωΓ hωZ hs f t (u - t) hint
  simp only [add_sub_cancel] at hu
  refine ⟨fun u => (hu u).1, ?_, ?_⟩
  · have he : D.integrated b ω s f.val = ∑ J, a₀ ω s f.val J t • (fun u => w₀ J (u - t)) := by
      funext u
      rw [Finset.sum_apply]
      exact (hu u).2
    rw [he]
    exact Submodule.sum_mem _ (fun J _ => Submodule.smul_mem _ _ (D.displacementWeight_sub_mem b J t))
  · intro z hz u
    rw [(hu (u + z)).2, (hu u).2]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [add_sub_right_comm, D.displacementWeight_add_central b J _ z hz]

end Langlands.TraceFormula.Ordinary.Truncation.Data
