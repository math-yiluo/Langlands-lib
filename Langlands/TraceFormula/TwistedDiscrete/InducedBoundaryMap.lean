import Langlands.TraceFormula.TwistedDiscrete.InducedBoundaryPairing
import Langlands.Global.AdelicSquareIntegrableInducedNormOne
import Langlands.Global.LeftCosetSemidirectFiniteVolume
import Langlands.Analysis.InnerProductGraphExtension

/-! # Boundary restriction on a compact norm-one Levi quotient -/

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
open Langlands.Analysis
local notation "B" => Lp ℂ 2 dY
local notation "Q" => NormOneRationalQuotient F M

/-- Agreement with restriction to norm-one Levi points and the maximal compact
on all continuous normalized sections. -/
def IsBoundaryRestriction (T : X.Space →L[ℂ] B) : Prop :=
  ∀ {x : X.Space} {φ : A → ℂ}, X.IsSection x φ → ⇑(T x) =ᵐ[dY] X.boundaryRestriction φ

/-- Compactness on the quotient gives a uniform bound on the full slice,
even for a fundamental domain that is not relatively compact. -/
theorem memLp_boundaryRestriction [CompactSpace Q] {x : X.Space} {φ : A → ℂ}
    (hφ : X.IsSection x φ) : MemLp (X.boundaryRestriction φ) 2 dY := by
  let f (k : D.K) (m : M₁) := φ (j m.val * k.val)
  have hf : Continuous (fun z : D.K × M₁ => f z.1 z.2) :=
    hφ.1.comp (((map F X.P G X.p).continuous.comp ((map F M X.P X.l).continuous.comp
      (continuous_subtype_val.comp continuous_snd))).mul (continuous_subtype_val.comp continuous_fst))
  have hinv (k : D.K) : ∀ g ∈ Γ, ∀ m, f k (g * m) = f k m := by
    intro g hg m
    have hg' : g.val ∈ rationalSubgroup F M := by
      obtain ⟨q, hq⟩ := hg
      exact ⟨q, congrArg Subtype.val hq⟩
    dsimp only [f]
    rw [Subgroup.coe_mul, form_rational_mul hφ.2.1 hg']
  let : CompactSpace D.K := isCompact_iff_compactSpace.mp X.hK.isCompact
  have hc := LeftCosetSpace.continuous_out_of_invariant Γ f hf hinv
  obtain ⟨C, hC⟩ := (isCompact_range hc.norm).bddAbove
  let : IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure Γ hΓ) :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive
      F M X.r.isCompatible.levi.isConnectedReductive
  let : IsFiniteMeasure dm := isFiniteMeasure_restrict.mpr
    (LeftCosetSpace.haar_fundamentalDomain_ne_top Γ hΓ)
  refine MemLp.of_bound (hf.comp continuous_swap).aestronglyMeasurable C ?_
  refine Filter.Eventually.of_forall fun z => hC ?_
  refine ⟨(z.2, LeftCosetSpace.mk Γ z.1), ?_⟩
  exact congrArg norm (LeftCosetSpace.out_mk_of_invariant Γ (f z.2) (hinv z.2) z.1)

/-- Restriction of sections extends to a continuous linear map on the entire
induced space. The normalization is fixed by the boundary measure. -/
theorem exists_boundaryRestriction [CompactSpace Q] :
    ∃ T : X.Space →L[ℂ] B, X.IsBoundaryRestriction T := by
  obtain ⟨C, hC, hpair⟩ := X.exists_boundaryPairing
  let a := Real.sqrt C
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  let S : Set (X.Space × B) := {p | ∃ (φ : A → ℂ) (b : B), X.IsSection p.1 φ ∧
    ⇑b =ᵐ[dY] X.boundaryRestriction φ ∧ p.2 = (a : ℂ) • b}
  have hS : ∀ p ∈ S, ∀ q ∈ S, ⟪p.2, q.2⟫_ℂ = ⟪p.1, q.1⟫_ℂ := by
    rintro p ⟨φ, b, hφ, hb, hp⟩ q ⟨ψ, c, hψ, hc, hq⟩
    rw [hp, hq, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, hpair hφ hψ hb hc, show a * a = C from Real.mul_self_sqrt hC.le]
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_of_inner_eq S hS
  refine ⟨(a : ℂ)⁻¹ • T, ?_⟩
  intro x φ hφ
  have hm := X.memLp_boundaryRestriction hφ
  let b := hm.toLp _
  have hb : ⇑b =ᵐ[dY] X.boundaryRestriction φ := hm.coeFn_toLp
  have he : T x = (a : ℂ) • b := hT (x, (a : ℂ) • b) ⟨φ, b, hφ, hb, rfl⟩
  rw [smul_apply, he, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha)]
  exact hb

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
