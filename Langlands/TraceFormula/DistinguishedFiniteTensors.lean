import Langlands.TraceFormula.GeneralLinearTensorSmoothingMoments
import Langlands.TraceFormula.AdelicFiniteSchwartzTensor

/-! # Finite tensor tests with one varying local factor -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Hecke.TestFunction Langlands.Unramified

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false

section Pullback

variable {H : Type u} {M : Type v} [Group H] [Group M]
  [TopologicalSpace H] [TopologicalSpace M] (e : H ≃ₜ* M)

/-- The inverse image of a compact open level under a topological group
isomorphism is compact. -/
theorem isCompact_comapLevel (J : OpenSubgroup M) (hJ : IsCompact (J : Set M)) :
    IsCompact (J.comap e.toMonoidHom e.continuous : Set H) :=
  e.toHomeomorph.isCompact_preimage.mpr hJ

/-- Pullback of a Schwartz test transports two-sided level invariance. -/
theorem pullback_mem_biInvariant_comap (J : OpenSubgroup M)
    {f : SchwartzBruhat M} (hf : f ∈ biInvariant J.toSubgroup J.toSubgroup) :
    let I := J.comap e.toMonoidHom e.continuous
    pullback e.toHomeomorph f ∈ biInvariant I.toSubgroup I.toSubgroup := by
  intro I
  constructor
  · intro k x
    change f (e ((k : H) * x)) = f (e x)
    rw [map_mul]
    exact hf.1 ⟨e k, k.property⟩ (e x)
  · intro k x
    change f (e (x * (k : H))) = f (e x)
    rw [map_mul]
    exact hf.2 ⟨e k, k.property⟩ (e x)

end Pullback

section Ordinary

attribute [local instance] heckeFieldTopology heckeGeneralLinearTopology

private local instance (K : Type u) [Field K] [NumberField K] :
    DecidableEq (FinitePlace K) := Classical.decEq _

variable (K : Type u) [Field K] [NumberField K]

private theorem finiteTest_mul_left_of_mem (n : ℕ) (s : Finset (FinitePlace K))
    (f : ∀ w : s, SchwartzBruhat (FiniteLocalGL K n w))
    (U : ∀ w : s, OpenSubgroup (FiniteLocalGL K n w))
    (hf : ∀ w : s, f w ∈ biInvariant (U w).toSubgroup (U w).toSubgroup)
    (k x : FiniteAdelicGL K n) (hk : k ∈ GlobalizationTensor.finiteLevel K n s U) :
    GlobalizationTensor.finiteSchwartzTest K n s f (k * x) =
      GlobalizationTensor.finiteSchwartzTest K n s f x := by
  rw [GlobalizationTensor.finiteSchwartzTest_apply, GlobalizationTensor.finiteSchwartzTest_apply]
  obtain ⟨hLocal, hTail⟩ := (GlobalizationTensor.mem_finiteLevel K n s U k).mp hk
  congr 1
  · apply Finset.prod_congr rfl
    intro w _
    rw [map_mul]
    exact (hf w).1 ⟨_, hLocal w⟩ _
  · rw [map_mul]
    let J := FiniteAdelicGL.awayIntegral K n (· ∈ s)
    let a := GlobalizationTensor.finiteAway K n s k
    let b := GlobalizationTensor.finiteAway K n s x
    have ha : a ∈ J.toSubgroup := hTail
    have h : a * b ∈ (J : Set _) ↔ b ∈ (J : Set _) := J.toSubgroup.mul_mem_cancel_left ha
    change (J : Set _).indicator (fun _ => (1 : ℂ)) (a * b) =
      (J : Set _).indicator (fun _ => (1 : ℂ)) b
    by_cases hb : b ∈ (J : Set _)
    · rw [Set.indicator_of_mem (h.mpr hb), Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem (h.not.mpr hb), Set.indicator_of_notMem hb]

set_option hygiene false in
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

/-- With fixed tests off the distinguished place, the ordinary finite tensor
is fixed on both sides by the prescribed finite level as long as the new
local factor is fixed by the level at the distinguished place. -/
def OrdinaryPlaceTensorLevelStatement : Prop :=
  ∀ (r : ℕ) (s : Finset (FinitePlace K)) (place : s)
    (p : ℕ) [Fact p.Prime] (F : PadicField.{v} p)
    (eF : FiniteCompletion K place ≃+* F.Carrier) (hF : Continuous eF) (hF' : Continuous eF.symm)
    (f : ∀ w : s, SchwartzBruhat (FiniteLocalGL K (r + 1) w))
    (U : ∀ w : s, OpenSubgroup (FiniteLocalGL K (r + 1) w)),
    (∀ w : s, IsCompact (U w : Set (FiniteLocalGL K (r + 1) w))) →
    (∀ w : s, w ≠ place → f w ∈ biInvariant (U w).toSubgroup (U w).toSubgroup) →
    let J := placeTensorLevel K r s U
    let e := localFieldGL K r s place F eF hF hF'
    IsCompact (J : Set (FiniteAdelicGroupPoints K G)) ∧
    ∀ h : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier),
      pullback e.toHomeomorph h ∈ biInvariant (U place).toSubgroup (U place).toSubgroup →
      placeTensorTest K r s place F eF hF hF' f h ∈ biInvariant J.toSubgroup J.toSubgroup

theorem ordinaryPlaceTensorLevel : OrdinaryPlaceTensorLevelStatement.{u, v} K := by
  intro r s place p _ F eF hF hF' f U hU hFixed J e
  refine ⟨isCompact_placeTensorLevel K r s U hU, ?_⟩
  intro h hh
  let g := Function.update f place (pullback e.toHomeomorph h)
  have hg (w : s) : g w ∈ biInvariant (U w).toSubgroup (U w).toSubgroup := by
    by_cases hw : w = place
    · subst w
      simpa only [g, Function.update_self] using hh
    · dsimp only [g]
      rw [Function.update_of_ne hw]
      exact hFixed w hw
  let κ := GeneralLinearGroupPoints.finiteHomeomorph K (r + 1)
  have hMap := pullback_mem_biInvariant_comap κ (GlobalizationTensor.finiteLevel K (r + 1) s U)
    (f := GlobalizationTensor.finiteSchwartzTest K (r + 1) s g)
  apply hMap
  constructor
  · intro k x
    exact finiteTest_mul_left_of_mem K (r + 1) s g U hg k x k.property
  · intro k x
    exact GlobalizationTensor.finiteTest_mul_of_mem K (r + 1) s g U
      (fun w y a ha => (hg w).2 ⟨a, ha⟩ y) x k k.property

end Ordinary

section Exterior

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
  (s : Finset (FinitePlace K))
  (U : (v : FinitePlace K) → Subgroup (PlaceGroupPoints K G (.inr v)))

local notation "Af" => FiniteAdelicGroupPoints K G
local notation "A" => AdelicGroupPoints K G
private local instance : DecidableEq (FinitePlace K) := Classical.decEq _

/-- In a finite Schwartz tensor with one replaced factor, the exterior
depends only on the original tests away from that place. -/
theorem finiteSchwartzTensor_update_eq_local_mul_exterior
    (hTail : IsClopen (finiteTensorTail K G s U : Set Af))
    (hInt : IsCompact {x : Af | ∀ v, finiteTensorProjection K G v x ∈ U v})
    (f : ∀ v, SchwartzBruhat (PlaceGroupPoints K G (.inr v))) {place : FinitePlace K} (hv : place ∈ s)
    (h : SchwartzBruhat (PlaceGroupPoints K G (.inr place))) (x : A) :
    finiteSchwartzTensor K G s U hTail hInt (Function.update f place h) (finite K G x) =
      h (atPlace K G (.inr place) x) * finiteSchwartzTensorExterior K G s U place f (finite K G x) := by
  rw [finiteSchwartzTensor_eq_local_mul_exterior K G s U hTail hInt _ hv,
    Function.update_self, finiteTensorProjection_finite]
  congr 1
  unfold finiteSchwartzTensorExterior
  congr 1
  funext y
  apply Finset.prod_congr rfl
  intro w hw
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]

end Exterior

end Langlands.TraceFormula
