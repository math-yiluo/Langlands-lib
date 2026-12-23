import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
import Langlands.Global.AdelicNormalizedLeviSliceBasis
import Langlands.Global.AdelicInducedL2Inner
import Langlands.Global.AdelicInducedInnerProductNormOne
import Langlands.Global.AdelicPrincipalQuotientProduct

/-! # Normalized Levi sections and the compact-picture pairing -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X : InducingParabolic D M)

local notation "A" => AdelicGroupPoints F G
local notation "dk" => compactHaarProbability F G D.K X.hK.isCompact
local notation "red" => X.r.isCompatible.levi.isConnectedReductive
local notation "L²" => Lp ℂ 2 (canonicalMeasure F M)
local notation "Q" => CanonicalQuotient F M
local notation "Q₁" => NormOneRationalQuotient F M
local notation "ν" => canonicalMeasure F M
local notation "ν₁" => normOneRationalQuotientHaarMeasure F M
local notation "j" => (fun m => map F X.P G X.p (map F M X.P X.l m))


/-- The normalized Levi restriction of an inducing form, as a family of
classes in the canonical Levi quotient. -/
def leviSection {φ : A → ℂ} (hφ : X.IsForm φ) (k : D.K) : L² :=
  (memLp_normalizedLeviValue_slice D.hmax red hφ k).toLp _

theorem leviSection_ae {φ : A → ℂ} (hφ : X.IsForm φ) (k : D.K) :
    ⇑(X.leviSection hφ k) =ᵐ[ν] fun q : Q => normalizedLeviValue X.p X.l φ q.out k.val :=
  (memLp_normalizedLeviValue_slice D.hmax red hφ k).coeFn_toLp

/-- Compact finiteness gives continuity in the Hilbert norm. -/
theorem continuous_leviSection {φ : A → ℂ} (hφ : X.IsForm φ) : Continuous (X.leviSection hφ) := by
  obtain ⟨n, t, c, hc, he⟩ := normalizedLeviSliceBasis X.p X.l D.hmax φ hφ.1.2.1 hφ.1.2.2.1
  have heq : X.leviSection hφ = fun k => ∑ i, c k i • X.leviSection hφ (t i) := by
    funext k
    apply Lp.ext
    let v (a : D.K) (q : Q) := normalizedLeviValue X.p X.l φ q.out a.val
    have hs : ⇑(∑ i, c k i • X.leviSection hφ (t i)) =ᵐ[ν] ∑ i, c k i • v (t i) := by
      refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => ?_)
      exact (Lp.coeFn_smul _ _).trans ((X.leviSection_ae hφ (t i)).const_smul (c k i))
    refine (X.leviSection_ae hφ k).trans (Filter.EventuallyEq.trans ?_ hs.symm)
    exact Filter.Eventually.of_forall fun q => by
      simpa only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he k q.out
  rw [heq]
  exact continuous_finsetSum _ fun i _ => (hc i).smul continuous_const

/-- A normalized restriction evaluated on the norm-one quotient is the
unweighted restriction, also at arguments outside the compact subgroup. -/
theorem normalizedLevi_ae_normOne {φ : A → ℂ} (hφ : X.IsForm φ) (g : A) {v : L²}
    (hv : ⇑v =ᵐ[ν] fun q : Q => normalizedLeviValue X.p X.l φ q.out g) :
    ∀ᵐ q : Q₁ ∂ν₁, v (canonicalNormOneQuotientHomeomorph F M red q) = φ (j q.out.val * g) := by
  let e := canonicalNormOneQuotientHomeomorph F M red
  have he : MeasurePreserving e ν₁ ν := measurePreserving_canonicalNormOneQuotientHomeomorph F M red
  filter_upwards [he.quasiMeasurePreserving.ae_eq_comp hv] with q hq
  let m : normOneSubgroup F M := q.out
  have hm : e q = LeftCosetSpace.mk (canonicalRationalSubgroup F M) m.val := by
    refine (congrArg e (Quotient.out_eq q).symm).trans ?_
    change canonicalNormOneQuotientHomeomorph F M red
      (LeftCosetSpace.mk (rationalNormOneSubgroup F M) m) = _
    rw [coe_canonicalNormOneQuotientHomeomorph, normOneToQuotient_mk]
  change v (e q) = normalizedLeviValue X.p X.l φ (e q).out g at hq
  refine hq.trans ?_
  rw [hm]
  refine (LeftCosetSpace.out_mk_of_invariant (canonicalRationalSubgroup F M)
    (fun t => normalizedLeviValue X.p X.l φ t g)
    (normalizedLeviValue_invariant X.p X.l hφ.1.1 hφ.2.1 g) m.val).trans ?_
  unfold normalizedLeviValue
  rw [InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne _ X.l m.property, one_mul]

/-- The same positive normalization constant compares the weighted induced
pairing and the compact-picture pairing for all translated forms. The two
families only need to represent the indicated normalized slices. -/
theorem exists_leviSection_pairing :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ ψ : A → ℂ}, X.IsForm φ → X.IsForm ψ →
      ∀ (a b : A) (x y : X.Space), X.Represents x (fun g => φ (g * a)) →
      X.Represents y (fun g => ψ (g * b)) → ∀ u v : D.K → L²,
      (∀ k, ⇑(u k) =ᵐ[ν] fun q : Q => normalizedLeviValue X.p X.l φ q.out (k.val * a)) →
      (∀ k, ⇑(v k) =ᵐ[ν] fun q : Q => normalizedLeviValue X.p X.l ψ q.out (k.val * b)) →
      ⟪x, y⟫_ℂ = (C : ℂ) * ∫ k, ⟪u k, v k⟫_ℂ ∂dk := by
  obtain ⟨C, hC, he⟩ := exists_inducedInnerProduct_eq_mul_normOneInducedInnerProduct D.K
    X.hK.isCompact (p := X.p) X.r.isCompatible.levi X.μM X.e X.hβ.1 X.hβ.2.2.2
  refine ⟨C, hC, ?_⟩
  intro φ ψ hφ hψ a b x y hx hy u v hu hv
  have hi {f : A → ℂ} (hf : X.IsForm f) (z : A) :
      IsLeftInvariantUnder F G (parabolicLeviRationalImage F X.p X.l) (fun g => f (g * z)) := by
    intro r hr g
    dsimp only
    rw [mul_assoc]
    exact hf.1.1 r ((show parabolicLeviRationalImage F X.p X.l ≤
      parabolicQuotientSubgroup F X.p X.iU X.l from le_sup_right) hr) _
  have hc {f : A → ℂ} (hf : X.IsForm f) (z : A) :
      IsSplitComponentEquivariant X.p X.l (fun g => f (g * z)) := by
    intro r hr g
    dsimp only
    rw [mul_assoc, hf.2.1 r hr]
  change ⟪(x : Lp ℂ 2 X.measure), (y : Lp ℂ 2 X.measure)⟫_ℂ = _
  rw [inner_eq_inducedInnerProduct D.K X.hK.isCompact X.p X.l X.μM X.e X.β X.hβ.1 X.hβ.2.2.1
    _ _ _ _ hx hy, he (φ := fun g => ψ (g * b)) (ψ := fun g => φ (g * a)) (hψ.1.2.1.1.comp (continuous_id.mul continuous_const))
    (hφ.1.2.1.1.comp (continuous_id.mul continuous_const)) (hi hψ b) (hi hφ a) (hc hψ b) (hc hφ a)]
  congr 1
  unfold normOneInducedInnerProduct
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  let := canonicalQuotient_borelSpace F M centralSplitTorusCharacter red
  let e := (canonicalNormOneQuotientHomeomorph F M red).toMeasurableEquiv
  have hm : MeasurePreserving e ν₁ ν := measurePreserving_canonicalNormOneQuotientHomeomorph F M red
  dsimp only
  rw [MeasureTheory.L2.inner_def, ← hm.integral_comp' (fun q => ⟪u k q, v k q⟫_ℂ)]
  refine integral_congr_ae ?_
  filter_upwards [X.normalizedLevi_ae_normOne hφ _ (hu k),
    X.normalizedLevi_ae_normOne hψ _ (hv k)] with q h₁ h₂
  change u k (e q) = _ at h₁
  change v k (e q) = _ at h₂
  simp only [h₁, h₂, RCLike.inner_apply, mul_assoc]

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
