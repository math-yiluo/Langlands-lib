import Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
import Langlands.TraceFormula.CanonicalTwistedIsotypicTrace
import Langlands.TraceFormula.AdelicRestrictedTrace

/-! # Discrete class traces for the canonical right regular action -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

open SelectedTrace

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]

local notation "Place" => Langlands.Global.FinitePlace F
local notation "Gₚ" => fun p : Place => PlaceGroupPoints F G (Sum.inr p)
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "H" => AdelicGroupPoints F G
local notation "μ" => (Measure.haar : Measure H)

section Outside

variable (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (V : Finset (Langlands.Global.FinitePlace F))

/-- The subgroup with trivial coordinates at infinity and in `V`, and level `L` elsewhere. -/
def outside : Subgroup H where
  carrier := {x | infinite F G x = 1 ∧ (∀ p ∈ V, atPlace F G (.inr p) x = 1) ∧
    ∀ p ∉ V, atPlace F G (.inr p) x ∈ L p}
  one_mem' := ⟨map_one _, fun _ _ => map_one _, fun p _ => by rw [map_one]; exact (L p).one_mem⟩
  mul_mem' := by
    rintro x y ⟨hx, hx', hx''⟩ ⟨hy, hy', hy''⟩
    exact ⟨by rw [map_mul, hx, hy, one_mul], fun p hp => by
      rw [map_mul, hx' p hp, hy' p hp, one_mul], fun p hp => by
      rw [map_mul]; exact (L p).mul_mem (hx'' p hp) (hy'' p hp)⟩
  inv_mem' := by
    rintro x ⟨hx, hx', hx''⟩
    exact ⟨by rw [map_inv, hx, inv_one], fun p hp => by rw [map_inv, hx' p hp, inv_one],
      fun p hp => by rw [map_inv]; exact (L p).inv_mem (hx'' p hp)⟩

/-- The omitted subgroup indicators make the restricted adelic test left invariant. -/
theorem leftInvariant (finf : G∞ → ℂ) (fs : ∀ p : Place, SchwartzBruhat (Gₚ p))
    (k : H) (hk : k ∈ outside (G := G) L V) (y : H) :
    restrictedAdelicTest L V finf fs (k * y) = restrictedAdelicTest L V finf fs y := by
  rcases hk with ⟨hi, hv, ho⟩
  let A : Set H := {x | ∀ p ∉ V, atPlace F G (.inr p) x ∈ L p}
  have hm : k * y ∈ A ↔ y ∈ A := by
    refine forall_congr' fun p => imp_congr_right fun hp => ?_
    rw [map_mul]
    exact (L p).toSubgroup.mul_mem_cancel_left (ho p hp)
  unfold restrictedAdelicTest
  by_cases hy : y ∈ A
  · rw [Set.indicator_of_mem (hm.mpr hy), Set.indicator_of_mem hy, map_mul, hi, one_mul]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp => by rw [map_mul, hv p hp, one_mul])
  · rw [Set.indicator_of_notMem (mt hm.mp hy), Set.indicator_of_notMem hy]

end Outside

variable [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "L2" => Lp ℂ 2 (canonicalMeasure F G)
local notation "ρ" => canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG
local notation "hρ" => norm_canonicalL2RightAction hG
local notation "X" => canonicalIntegratedAction F G hG

/-- Strong measurability of orbits in the canonical quotient realization. -/
theorem orbit (x : L2) : AEStronglyMeasurable (fun g => ρ g x) μ :=
  (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable

theorem action_eq (f : H → ℂ) (hf : Integrable f μ) :
    action ρ hρ μ (orbit hG) f hf = X f hf :=
  ContinuousLinearMap.ext fun _ => rfl

variable (U : Lp ℂ 2 (canonicalMeasure F G) ≃ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G))
  (S : Set (isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
    (norm_canonicalL2RightAction hG))) (K : Subgroup (AdelicGroupPoints F G))

local notation "U'" => U.toContinuousLinearEquiv.toContinuousLinearMap

/-- The contribution of the twist-fixed classes evaluated on their `K`-fixed vectors. -/
def term (f : H → ℂ) (hf : Integrable f μ) : ℂ :=
  ∑' E : {E : S // twistImage U E.1.1 = E.1.1},
    fixedTrace ρ hρ E.val.val.val K (X f hf ∘L U')

theorem trace_eq (f : H → ℂ) (hf : Integrable f μ)
    (hK : ∀ k ∈ K, ∀ y, f (k * y) = f y) (he : HasTranslateEstimate ρ μ (space S) f) :
    IsTraceClass (summandCompression (space S) (X f hf ∘L U')) ∧
    fixedTrace ρ hρ (space S) K (X f hf ∘L U') =
      operatorTrace (summandCompression (space S) (X f hf ∘L U')) := by
  rw [← action_eq hG f hf]
  exact SelectedTrace.trace_eq μ (orbit hG) U S K f hf hK he

/-- Every term on a fixed class is the trace of a restriction to its fixed vectors. -/
theorem maps_fixed (E : S) (hE : twistImage U E.1.1 = E.1.1)
    (f : H → ℂ) (hf : Integrable f μ) (hK : ∀ k ∈ K, ∀ y, f (k * y) = f y)
    (x : L2) (hx : x ∈ E.val.val) : X f hf (U x) ∈ fixedIn ρ E.val.val (K : Set H) := by
  rw [← action_eq hG f hf]
  refine SelectedTrace.maps_fixed ρ hρ μ (orbit hG) E.val.val (invariant_part E.val) U
    (fun y hy => ?_) K f hf hK x hx
  rw [← hE]
  exact (mem_twistImage U).mpr ⟨y, hy, rfl⟩

variable (hdisc : DiscreteTwistedTraceStatement.{0,0})
  {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G} {ω : AdelicGroupPoints F G →* Circle}
  (hU : TwistCovariant (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) θ ω U)

include hdisc hU in
theorem hasSum_fixed (f : H → ℂ) (hf : Integrable f μ)
    (hK : ∀ k ∈ K, ∀ y, f (k * y) = f y) (he : HasTranslateEstimate ρ μ (space S) f) :
    HasSum (fun E : {E : S // twistImage U E.1.1 = E.1.1} =>
      fixedTrace ρ hρ E.val.val.val K (X f hf ∘L U'))
      (operatorTrace (summandCompression (space S) (X f hf ∘L U'))) := by
  rw [← action_eq hG f hf]
  exact SelectedTrace.hasSum_fixed μ (orbit hG) U S hdisc hU K f hf hK he

include hdisc hU in
theorem term_eq (f : H → ℂ) (hf : Integrable f μ)
    (hK : ∀ k ∈ K, ∀ y, f (k * y) = f y) (he : HasTranslateEstimate ρ μ (space S) f) :
    IsTraceClass (summandCompression (space S) (X f hf ∘L U')) ∧
    term hG U S K f hf = operatorTrace (summandCompression (space S) (X f hf ∘L U')) :=
  ⟨(trace_eq hG U S K f hf hK he).1, (hasSum_fixed hG U S K hdisc hU f hf hK he).tsum_eq⟩

include hdisc hU in
/-- A class expansion with an independent remainder gives the required separation. -/
theorem separation {J : Type*} (I R : J → ℂ) (f : J → H → ℂ)
    (hf : ∀ i, Integrable (f i) μ) (hK : ∀ i, ∀ k ∈ K, ∀ y, f i (k * y) = f i y)
    (he : ∀ i, HasTranslateEstimate ρ μ (space S) (f i))
    (hI : ∀ i, I i = term hG U S K (f i) (hf i) + R i) :
    DiscreteTermSeparation I R (fun i => X (f i) (hf i)) U S := by
  intro i
  obtain ⟨ht, h⟩ := term_eq hG U S K hdisc hU (f i) (hf i) (hK i) (he i)
  exact ⟨ht, (hI i).trans (congrArg (· + R i) h)⟩

include hdisc hU in
/-- At the omitted places the test is the bare subgroup indicator. -/
theorem term_eq_restricted (L : ∀ p : Place, OpenSubgroup (Gₚ p)) (V : Finset Place)
    (finf : G∞ → ℂ) (fs : ∀ p : Place, SchwartzBruhat (Gₚ p))
    (hf : Integrable (restrictedAdelicTest L V finf fs) μ)
    (he : HasTranslateEstimate ρ μ (space S) (restrictedAdelicTest L V finf fs)) :
    IsTraceClass (summandCompression (space S) (X _ hf ∘L U')) ∧
    term hG U S (outside (G := G) L V) _ hf =
      operatorTrace (summandCompression (space S) (X _ hf ∘L U')) :=
  term_eq hG U S _ hdisc hU _ hf (leftInvariant L V finf fs) he

section Ordinary

local notation "IdL" => LinearIsometryEquiv.refl ℂ L2

theorem ordinaryCovariant : TwistCovariant ρ (MulEquiv.refl H) 1 IdL := by
  intro g x
  change ρ g x = ((1 : Circle) : ℂ) • ρ g x
  simp

include hdisc in
/-- For the ordinary trace every selected isotypic class contributes. -/
theorem ordinary (f : H → ℂ) (hf : Integrable f μ)
    (hK : ∀ k ∈ K, ∀ y, f (k * y) = f y) (he : HasTranslateEstimate ρ μ (space S) f) :
    IsTraceClass (summandCompression (space S) (X f hf)) ∧
    HasSum (fun E : S => fixedTrace ρ hρ E.val.val K (X f hf))
      (operatorTrace (summandCompression (space S) (X f hf))) := by
  have h (E : S) : twistImage IdL E.1.1 = E.1.1 := by
    ext x
    rw [mem_twistImage]
    change (∃ y ∈ E.val.val, y = x) ↔ x ∈ E.val.val
    simp
  refine ⟨(trace_eq hG IdL S K f hf hK he).1, (Equiv.subtypeUnivEquiv h).hasSum_iff.mp ?_⟩
  exact hasSum_fixed hG IdL S K hdisc (ordinaryCovariant hG) f hf hK he

end Ordinary

section Pullback

variable (σ : AdelicGroupPoints F G ≃ₜ* AdelicGroupPoints F G)
  (hN : ∀ x : AdelicGroupPoints F G, σ x ∈ normOneSubgroup F G ↔ x ∈ normOneSubgroup F G)
  (hC : ∀ x : AdelicGroupPoints F G,
    σ x ∈ canonicalRationalSubgroup F G ↔ x ∈ canonicalRationalSubgroup F G)
  (hR : ∀ x : normOneSubgroup F G,
    subgroupAutomorphism (normOneSubgroup F G) σ hN x ∈ rationalNormOneSubgroup F G ↔
      x ∈ rationalNormOneSubgroup F G)
  (hν : MeasurePreserving
    (quotientAutomorphism (rationalNormOneSubgroup F G)
      (subgroupAutomorphism (normOneSubgroup F G) σ hN) hR).symm
    (normOneRationalQuotientHaarMeasure F G) (normOneRationalQuotientHaarMeasure F G))

local notation "Tσ" => canonicalTwistIsometry F G hG σ hN hC hR hν
local notation "Xσ" => canonicalTwistedIntegratedAction F G hG σ hN hC hR hν

theorem pullbackCovariant : TwistCovariant ρ σ.toMulEquiv 1 Tσ := by
  intro g x
  change ρ (σ g) (Tσ x) = ((1 : Circle) : ℂ) • Tσ (ρ g x)
  rw [Circle.coe_one, one_smul]
  exact (canonicalTwistIsometry_rightAction F G hG σ hN hC hR hν g x).symm

include hdisc in
/-- The class term for the canonical quotient pullback, with trivial twisting character. -/
theorem pullback (f : H → ℂ) (hf : Integrable f μ)
    (hK : ∀ k ∈ K, ∀ y, f (k * y) = f y) (he : HasTranslateEstimate ρ μ (space S) f) :
    IsTraceClass (summandCompression (space S) (Xσ f hf)) ∧
    term hG Tσ S K f hf = operatorTrace (summandCompression (space S) (Xσ f hf)) := by
  rw [canonicalTwistedIntegratedAction_eq]
  exact term_eq hG Tσ S K hdisc (pullbackCovariant hG σ hN hC hR hν) f hf hK he

end Pullback

end Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace
