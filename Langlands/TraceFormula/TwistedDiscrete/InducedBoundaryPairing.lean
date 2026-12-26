import Langlands.TraceFormula.TwistedDiscrete.InducedLeviSection
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedSectionModel
import Langlands.Global.EisensteinConstantTerm.UnfoldingAdelic

/-! # Boundary pairings of continuous normalized inducing sections -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InducedInnerProductIntegrable

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X : InducingParabolic D M)

local notation "A" => AdelicGroupPoints F G
local notation "M₁" => normOneSubgroup F M
local notation "Γ" => rationalNormOneSubgroup F M
local notation "hΓ" => isDiscrete_rationalNormOneSubgroup F M
local notation "dm" => Measure.restrict (Measure.haar : Measure M₁) (LeftCosetSpace.fundamentalDomain Γ hΓ)
local notation "dk" => compactHaarProbability F G D.K X.hK.isCompact
local notation "dY" => Measure.prod dm dk
local notation "j" => (fun m => map F X.P G X.p (map F M X.P X.l m))

/-- Restriction to norm-one Levi points and the compact subgroup, with Levi variable first. -/
def boundaryRestriction (φ : A → ℂ) (y : M₁ × D.K) : ℂ := φ (j y.1.val * y.2.val)

private theorem inner_boundaryRestriction {φ ψ : A → ℂ} {x z : X.Space}
    (hφ : X.IsSection x φ) (hψ : X.IsSection z ψ) {b c : Lp ℂ 2 dY}
    (hb : ⇑b =ᵐ[dY] X.boundaryRestriction φ) (hc : ⇑c =ᵐ[dY] X.boundaryRestriction ψ) :
    ⟪b, c⟫_ℂ = normOneInducedInnerProduct D.K X.hK.isCompact X.p X.l ψ φ := by
  let w (m : M₁) (k : D.K) := ψ (j m.val * k.val) * conj (φ (j m.val * k.val))
  have he : (fun y => ⟪b y, c y⟫_ℂ) =ᵐ[dY] Function.uncurry w := by
    filter_upwards [hb, hc] with y h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply]
    rfl
  rw [MeasureTheory.L2.inner_def, integral_congr_ae he,
    integral_prod_symm _ ((MeasureTheory.L2.integrable_inner (𝕜 := ℂ) b c).congr he)]
  symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have hj : Continuous (fun m : M₁ => j m.val * k.val) :=
    ((map F X.P G X.p).continuous.comp ((map F M X.P X.l).continuous.comp
      continuous_subtype_val)).mul_const _
  have hw : Continuous (fun m : M₁ => w m k) :=
    (hψ.1.comp hj).mul (Complex.continuous_conj.comp (hφ.1.comp hj))
  refine integral_discreteQuotientMeasure_out Γ hΓ Measure.haar (fun m => w m k) hw.measurable ?_
  intro r hr m
  have hr' : r.val ∈ AdelicGroupPoints.rationalSubgroup F M := by
    obtain ⟨u, hu⟩ := hr
    exact ⟨u, congrArg Subtype.val hu⟩
  simp only [w, Subgroup.coe_mul, form_rational_mul hψ.2.1 hr', form_rational_mul hφ.2.1 hr']

/-- The positive scalar comparing the weighted induced pairing and the boundary pairing
is common to all continuous sections admitting the indicated boundary classes. -/
theorem exists_boundaryPairing :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ ψ : A → ℂ} {x z : X.Space} {b c : Lp ℂ 2 dY},
      X.IsSection x φ → X.IsSection z ψ →
      ⇑b =ᵐ[dY] X.boundaryRestriction φ → ⇑c =ᵐ[dY] X.boundaryRestriction ψ →
      ⟪x, z⟫_ℂ = (C : ℂ) * ⟪b, c⟫_ℂ := by
  obtain ⟨C, hC, he⟩ := exists_inducedInnerProduct_eq_mul_normOneInducedInnerProduct D.K
    X.hK.isCompact (p := X.p) X.r.isCompatible.levi X.μM X.e X.hβ.1 X.hβ.2.2.2
  refine ⟨C, hC, ?_⟩
  intro φ ψ x z b c hφ hψ hb hc
  change ⟪(x : Lp ℂ 2 X.measure), (z : Lp ℂ 2 X.measure)⟫_ℂ = _
  rw [inner_eq_inducedInnerProduct D.K X.hK.isCompact X.p X.l X.μM X.e X.β X.hβ.1 X.hβ.2.2.1
    _ _ _ _ hφ.2.2.2 hψ.2.2.2, X.inner_boundaryRestriction hφ hψ hb hc]
  exact he hψ.1 hφ.1 (fun g hg => hψ.2.1 g (Subgroup.mem_sup_right hg))
    (fun g hg => hφ.2.1 g (Subgroup.mem_sup_right hg)) hψ.2.2.1 hφ.2.2.1

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
