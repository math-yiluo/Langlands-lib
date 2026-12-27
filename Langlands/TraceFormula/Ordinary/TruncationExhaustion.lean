import Langlands.TraceFormula.TwistedDiscrete.ArthurProjectionRay
import Langlands.Global.ArthurTruncationFinitenessProof
import Langlands.Global.ArthurTruncationRay
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Strong convergence of Arthur truncations on the canonical quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "H" => normOneSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "U" => canonicalNormOnePullback hG
local notation "eQ" => canonicalNormOneQuotientHomeomorph F G hG
local notation "Δ" => simpleRelativeRoots i ν

/-- Increasing canonical truncation spaces at consecutive integral multiples
of a strictly positive direction, starting sufficiently far out for projected
smooth tests to have essentially bounded values. -/
def IsTruncationExhaustion (v : V T) (N : ℕ) (S : ℕ → Submodule ℂ E)
    [∀ n, CompleteSpace (S n)] : Prop :=
  (∀ β ∈ Δ, 0 < eval T β v) ∧ Monotone S ∧ ∀ n : ℕ,
    IsCanonicalTruncation hG hi D hK hρ (((n + N : ℕ) : ℝ) • v) (S n) ∧
    HasBoundedProjectedTests hG (S n)

include hν in
theorem exists_truncationExhaustion (v : V T) (hv : ∀ β ∈ Δ, 0 < eval T β v) :
    ∃ (N : ℕ) (S : ℕ → Submodule ℂ E) (_ : ∀ n, CompleteSpace (S n)),
      IsTruncationExhaustion hG hi D hK hρ v N S := by
  obtain ⟨c, hc⟩ := exists_arthurProjectionRay hG hi hν D hK hρ
  obtain ⟨b, hb⟩ := exists_boundedProjectedTests_of_truncation hG hi hν D hK hρ
  have hdeep (β : characterLattice T) (hβ : β ∈ simpleFinset ν hG hi) :
      ∀ᶠ j : ℕ in atTop, max c b < eval T β ((j : ℝ) • v) := by
    have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (hv β ((mem_simpleFinset hG hi).mp hβ))
    simpa only [map_smul, smul_eq_mul, mul_comm] using ht.eventually (eventually_gt_atTop (max c b))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_all_finset (simpleFinset ν hG hi)).mpr hdeep)
  have hreg (j : ℕ) (hj : N ≤ j) (β) (hβ : β ∈ Δ) :=
    hN j hj β ((mem_simpleFinset hG hi).mpr hβ)
  obtain ⟨R, hR, hr⟩ := hc ((N : ℝ) • v)
    (fun β hβ => (le_max_left _ _).trans_lt (hreg N le_rfl β hβ)) v hv
  refine ⟨N, fun n => R n, fun n => hR n, hv, ?_, fun n => ?_⟩
  · intro a b hab
    exact hr.mono hν (Nat.cast_nonneg a) (Nat.cast_le.mpr hab)
  · have heq : truncationAlong ((N : ℝ) • v) v (n : ℝ) = ((n + N : ℕ) : ℝ) • v := by
      rw [truncationAlong, Nat.cast_add, add_smul, add_comm]
    have htr := (hr.2.1 n (Nat.cast_nonneg n)).1
    rw [heq] at htr
    exact ⟨htr, hb _ (fun β hβ => (le_max_right _ _).trans_lt
      (hreg _ (Nat.le_add_left N n) β hβ)) _ htr⟩

variable {hG hi D hK hρ} {v : V T} {N : ℕ}
  {S : ℕ → Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} [∀ n, CompleteSpace (S n)]

include hν in
/-- For every vector the projections along the integer ray converge in norm. -/
theorem IsTruncationExhaustion.tendsto (h : IsTruncationExhaustion hG hi D hK hρ v N S)
    (x : E) : Tendsto (fun n => (S n).starProjection x) atTop (𝓝 x) := by
  let W := (⨆ n, S n).topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hlim (y : E) : Tendsto (fun n => (S n).starProjection y) atTop (𝓝 (W.starProjection y)) :=
    Submodule.starProjection_tendsto_closure_iSup S h.2.1 y
  suffices hfix : ∀ y : E, W.starProjection y = y by
    simpa only [hfix x] using hlim x
  apply Lp.induction (by norm_num) (fun y : E => W.starProjection y = y) _
    (fun y z _ _ _ hy hz => by rw [map_add, hy, hz])
    (isClosed_eq W.starProjection.continuous continuous_id)
  intro z C hC hm
  let y : E := indicatorConstLp 2 hC hm.ne z
  let f : Q → ℂ := (eQ ⁻¹' C).indicator fun _ => z
  have hfm : Measurable f := measurable_const.indicator
    ((measurePreserving_canonicalNormOneQuotientHomeomorph F G hG).measurable hC)
  have hb : ∀ B : Set Q, IsCompact B → ∃ b : ℝ, ∀ q ∈ B, ‖f q‖ ≤ b := by
    refine fun _ _ => ⟨‖z‖, fun q _ => ?_⟩
    simp only [f, Set.indicator]
    split <;> simp
  have he : (U y : Q → ℂ) =ᵐ[m] f := by
    refine (canonicalNormOnePullback_ae hG _).trans ?_
    exact (measurePreserving_canonicalNormOneQuotientHomeomorph F G hG).quasiMeasurePreserving.ae_eq_comp
      indicatorConstLp_coeFn
  let φ := fun a : H => f (LeftCosetSpace.mk Γ a)
  have hφ := isLocallyBoundedInvariant_normOneExtend (φ := φ)
    (hfm.comp (LeftCosetSpace.measurable_mk Γ)) (LeftCosetSpace.bounded_comp_mk Γ hb)
    (fun g hg a => congrArg f (LeftCosetSpace.mk_subgroup_mul Γ ⟨g, hg⟩ a))
  have hpoint (q : Q) : ∀ᶠ n : ℕ in atTop,
      normOneTruncation hG hi D hK hρ (((n + N : ℕ) : ℝ) • v) φ q.out = f q := by
    have ht := truncationRay truncationFiniteness F G T i ν hG hi hν D K hK hρ v h.1
      (normOneExtend φ) hφ.2.2 q.out.val
    filter_upwards [(tendsto_add_atTop_nat N).eventually ht] with n hn
    rw [normOneTruncation, hn, normOneExtend_coe]
    exact congrArg f (show LeftCosetSpace.mk Γ q.out = q from Quotient.out_eq q)
  have hproj := ae_all_iff.mpr fun n => (h.2.2 n).1 y f hfm hb he
  have ht := ((U).continuous.tendsto _).comp (hlim y)
  obtain ⟨a, ha, hconv⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  rw [Lp.simpleFunc.coe_indicatorConst]
  change W.starProjection y = y
  apply (U).injective
  apply Lp.ext
  filter_upwards [hconv, he, hproj] with q hq heq hp
  rw [heq]
  refine tendsto_nhds_unique hq (tendsto_const_nhds.congr' ?_)
  filter_upwards [ha.tendsto_atTop.eventually (hpoint q)] with j hj
  exact ((hp (a j)).trans hj).symm

end Langlands.TraceFormula.Ordinary
