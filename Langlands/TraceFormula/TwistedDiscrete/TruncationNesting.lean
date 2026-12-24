import Langlands.TraceFormula.TwistedDiscrete.TruncationCompression
import Langlands.Global.ArthurTruncationIdempotenceProof

/-! # Nesting of the translated ranges of Arthur projections -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "μ" => canonicalMeasure F G
local notation "E" => Lp ℂ 2 μ
local notation "U" => canonicalNormOnePullback hG
local notation "eQ" => canonicalNormOneQuotientHomeomorph F G hG
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Λ" => truncation hG hi D hK hρ
local notation "Δ" => simpleRelativeRoots i ν
local notation "ht" => height hi hK hρ
local notation "pr" => canonicalNormOneProjection hG
local notation "LI" => IsLocallyBoundedInvariant (AdelicGroupPoints.rationalSubgroup F G)

/-- Each fundamental weight of the shift of truncation parameters dominates
its loss in the Iwasawa height under right translation. -/
def HasTruncationShift (T₁ T₂ : V T) (u : H) : Prop :=
  ∀ β ∈ Δ, ∀ x : A, ArthurRelative.weight hG hi ν D Δ β (ht x - ht (x * u.val)) ≤
    ArthurRelative.weight hG hi ν D Δ β (T₂ - T₁)

variable {hG hi D hK hρ} {T₁ T₂ : V T} {S S' : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))}
  [CompleteSpace S] [CompleteSpace S']

include hν in
/-- Realize the projection directly on ambient representatives. -/
theorem IsCanonicalTruncation.apply_restriction
    (hS : IsCanonicalTruncation hG hi D hK hρ T₁ S) {v : E} {f : A → ℂ}
    (hf : LI f) (hv : (U v : Q → ℂ) =ᵐ[m] normOneRationalRestriction f) :
    (U (S.starProjection v) : Q → ℂ) =ᵐ[m] normOneRationalRestriction (Λ T₁ f) := by
  have hinv : ∀ g ∈ Γ, ∀ x : H, f (g * x).val = f x.val :=
    fun g hg x => hf.2.2 _ (mem_rationalSubgroup_of_mem_rationalNormOne hg) x
  have hb : ∀ C : Set H, IsCompact C → ∃ B : ℝ, ∀ x ∈ C, ‖f x.val‖ ≤ B := by
    intro C hC
    obtain ⟨B, hB⟩ := hf.2.1 _ (hC.image continuous_subtype_val)
    exact ⟨B, fun x hx => hB _ ⟨x, hx, rfl⟩⟩
  have hm : Measurable (fun x : H => f x.val) := hf.1.comp measurable_subtype_coe
  refine (hS v _ (LeftCosetSpace.measurable_out_of_invariant_complex Γ hm hinv)
    (LeftCosetSpace.bounded_out_of_invariant Γ hb hinv) hv).trans ?_
  have hh : (fun x : H => f (LeftCosetSpace.mk Γ x).out.val) = fun x : H => f x.val :=
    funext (LeftCosetSpace.apply_out_mk Γ (f := fun x : H => f x.val) hinv)
  rw [hh]
  exact Eventually.of_forall fun q => normOneTruncation_restrict hG hi D hK hρ hν T₁ f q.out

omit [IsAffineHom G.X.hom] in
private theorem induction_restriction (P : E → Prop)
    (hc : IsClosed {v | P v}) (ha : ∀ v w, P v → P w → P (v + w))
    (hf : ∀ (v : E) (f : A → ℂ), LI f → (U v : Q → ℂ) =ᵐ[m] normOneRationalRestriction f → P v) :
    ∀ v, P v := by
  apply Lp.induction (by norm_num) P _ (fun _ _ _ _ _ => ha _ _) hc
  intro z C hC hm
  let f : Q → ℂ := (eQ ⁻¹' C).indicator fun _ => z
  have hfm : Measurable f := measurable_const.indicator
    ((measurePreserving_canonicalNormOneQuotientHomeomorph F G hG).measurable hC)
  have hb : ∀ B : Set Q, IsCompact B → ∃ b : ℝ, ∀ q ∈ B, ‖f q‖ ≤ b := by
    refine fun B _ => ⟨‖z‖, fun q _ => ?_⟩
    simp only [f, Set.indicator]
    split <;> simp
  let φ := fun x : H => f (LeftCosetSpace.mk Γ x)
  apply hf _ (normOneExtend φ) (isLocallyBoundedInvariant_normOneExtend
    (hfm.comp (LeftCosetSpace.measurable_mk Γ)) (LeftCosetSpace.bounded_comp_mk Γ hb)
    (fun g hg x => congrArg f (LeftCosetSpace.mk_subgroup_mul Γ ⟨g, hg⟩ x)))
  rw [Lp.simpleFunc.coe_indicatorConst]
  refine (canonicalNormOnePullback_ae hG _).trans ?_
  refine ((measurePreserving_canonicalNormOneQuotientHomeomorph F G hG).quasiMeasurePreserving.ae_eq_comp
    indicatorConstLp_coeFn).trans ?_
  filter_upwards with q
  change C.indicator (fun _ => z) (eQ q) = normOneExtend φ q.out.val
  rw [normOneExtend_coe]
  dsimp only [φ]
  rw [show LeftCosetSpace.mk Γ q.out = q from Quotient.out_eq q]
  rfl

variable (hG hi D hK hρ)

include hν in
/-- After one uniform regularity threshold on the first parameter, an
admissible shift sends the translated range into the second range. -/
theorem exists_truncationNesting :
    ∃ c : ℝ, ∀ T₁ : V T, (∀ β ∈ Δ, c < eval T β T₁) →
      ∀ (S : Submodule ℂ E) [CompleteSpace S], IsCanonicalTruncation hG hi D hK hρ T₁ S →
      ∀ (T₂ : V T) (S' : Submodule ℂ E) [CompleteSpace S'], IsCanonicalTruncation hG hi D hK hρ T₂ S' →
      ∀ g : A, HasTruncationShift hG hi D hK hρ T₁ T₂ (pr g) → ∀ v ∈ S, π₀ g v ∈ S' := by
  obtain ⟨cI, hidem⟩ := iwasawaTruncationIdempotent F G T i ν hG hi hν D K hK hρ
  obtain ⟨cA, hadj⟩ := truncationSelfAdjoint F G T i ν hG hi hν D K hK hρ
  refine ⟨max cI cA, fun T₁ hT S _ hS T₂ S' _ hS' g hg v hv => ?_⟩
  have hI := hidem T₁ (fun β hβ => (le_max_left _ _).trans_lt (hT β hβ))
  have hA := hadj T₁ (fun β hβ => (le_max_right _ _).trans_lt (hT β hβ))
  have hc : Continuous (π₀ g) := (LinearMap.mkContinuous (π₀ g) 1
    (fun w => by rw [norm_canonicalL2RightAction hG, one_mul])).continuous
  have h (w : E) : π₀ g (S.starProjection w) ∈ S' := by
    refine induction_restriction (hG := hG) (fun y => π₀ g (S.starProjection y) ∈ S')
      ((completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace S')).isClosed.preimage (hc.comp S.starProjection.continuous))
      (fun y z hy hz => by rw [map_add, map_add]; exact S'.add_mem hy hz) ?_ w
    intro y f hf hy
    let ψ := fun x : A => Λ T₁ f (x * (pr g).val)
    have hl := (hA.1 f hf).1
    have hψ : LI ψ := by
      refine ⟨hl.1.comp (measurable_id.mul_const _), fun C hC => ?_, fun r hr x => ?_⟩
      · obtain ⟨B, hB⟩ := hl.2.1 _ (hC.image (continuous_id.mul_const (pr g).val))
        exact ⟨B, fun x hx => hB _ ⟨x, hx, rfl⟩⟩
      · dsimp only [ψ]
        rw [mul_assoc, hl.2.2 r hr]
    have he : Λ T₂ ψ = ψ := by
      apply Idempotence.truncation_eq_self_of_constantTerm_vanishing hG hi hν D hK hρ T₂ ψ hψ.2.2
      intro J hJ x hx
      obtain ⟨β, hβ, hnot, hpos⟩ := hx
      have hb := hg β hβ x
      rw [map_sub, map_sub] at hb
      rw [map_sub] at hpos
      have hvan := (hI f hf).1 J hJ (x * (pr g).val)
        ⟨β, hβ, hnot, by rw [map_sub]; linarith⟩
      rw [← hvan]
      unfold ArthurTruncation.constantTerm AdelicGroupPoints.subgroupConstantTerm
      congr 1
      funext u
      simp only [ψ, mul_assoc]
    have hy' : (U (π₀ g (S.starProjection y)) : Q → ℂ) =ᵐ[m] normOneRationalRestriction ψ := by
      rw [canonicalNormOnePullback_rightAction]
      exact normOneL2RightTranslate_ae_of_invariant hG (pr g) _ (f := Λ T₁ f) hl.2.2
        (hS.apply_restriction hν hf hy)
    have hp := hS'.apply_restriction hν hψ hy'
    rw [he] at hp
    exact (Submodule.starProjection_eq_self_iff.mp ((U).injective (Lp.ext (hp.trans hy'.symm))))
  simpa only [Submodule.starProjection_eq_self_iff.mpr hv] using h v

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
