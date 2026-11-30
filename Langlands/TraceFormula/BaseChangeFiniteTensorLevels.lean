import Langlands.TraceFormula.DistinguishedFiniteTensors
import Langlands.TraceFormula.RationalLocalModelCoordinates
import Langlands.TraceFormula.FiniteBaseChangeLocalGroups
import Langlands.TraceFormula.GeneralLinearFiniteTensorFormula
import Langlands.TraceFormula.CyclicAdelicTests
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Common finite levels for base-change tensor families -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Hecke.TestFunction Langlands.HarmonicAnalysis Langlands.Unramified
open Langlands.BaseChange

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 3800
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] heckeFieldTopology heckeGeneralLinearTopology

private local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance (K : Type u) [Field K] [NumberField K] :
    DecidableEq (FinitePlace K) := Classical.decEq _

private theorem exists_level_fixes_test {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    (f : SchwartzBruhat H) :
    ∃ J : OpenSubgroup H, IsCompact (J : Set H) ∧
      f ∈ biInvariant J.toSubgroup J.toSubgroup := by
  classical
  obtain ⟨J, _, hJ, hFix⟩ := commonCompactOpenBiInvariance H {f} ⊤
  exact ⟨J, hJ, hFix f (by simp)⟩

section Ordinary

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)
  (s : Finset (FinitePlace K)) (v₀ : s) {p : ℕ} [Fact p.Prime] (F : PadicField.{v} p)
  (eF : FiniteCompletion K v₀ ≃+* F.Carrier) (hF : Continuous eF) (hF' : Continuous eF.symm)

local notation "G" => cyclicBaseGroup K (r + 1)
local notation "FG" => FiniteAdelicGroupPoints K G

/-- A fixed ordinary test at every other place and a common local level at
the distinguished place give a single compact open ordinary tensor level. -/
def OrdinaryFiniteTensorLevelsStatement : Prop :=
  ∀ (fixed : ∀ v : s, SchwartzBruhat (FiniteLocalGL K (r + 1) v))
    (J : OpenSubgroup (GeneralLinear (r + 1) F.Carrier)),
    IsCompact (J : Set (GeneralLinear (r + 1) F.Carrier)) →
    let κ := localFieldGL K r s v₀ F eF hF hF'
    ∃ U : ∀ v : s, OpenSubgroup (FiniteLocalGL K (r + 1) v),
      U v₀ = J.comap κ.toMonoidHom κ.continuous ∧
      (∀ v : s, IsCompact (U v : Set (FiniteLocalGL K (r + 1) v))) ∧
      (∀ v : s, v ≠ v₀ → fixed v ∈ biInvariant (U v).toSubgroup (U v).toSubgroup) ∧
      let level := placeTensorLevel K r s U
      IsCompact (level : Set FG) ∧
      ∀ h : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier),
        h ∈ biInvariant J.toSubgroup J.toSubgroup →
        placeTensorTest K r s v₀ F eF hF hF' fixed h ∈ biInvariant level.toSubgroup level.toSubgroup

theorem ordinaryFiniteTensorLevels : OrdinaryFiniteTensorLevelsStatement K r s v₀ F eF hF hF' := by
  intro fixed J hJ κ
  have hex (v : s) : ∃ JV : OpenSubgroup (FiniteLocalGL K (r + 1) v),
      IsCompact (JV : Set (FiniteLocalGL K (r + 1) v)) ∧ fixed v ∈ biInvariant JV.toSubgroup JV.toSubgroup := by
    let A := FiniteCompletion K v
    let : ValuativeRel A := (CompletionPadic.topologicalData v.val).valuativeRel
    let : IsNonarchimedeanLocalField A := (CompletionPadic.topologicalData v.val).localField
    let := LocalFieldTopology.generalLinear_t2Space A (r + 1)
    let := LocalFieldTopology.generalLinear_locallyCompactSpace A (r + 1)
    let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace A (r + 1)
    exact exists_level_fixes_test (fixed v)
  choose V hV hFix using hex
  let U := Function.update V v₀ (J.comap κ.toMonoidHom κ.continuous)
  have hv₀ : U v₀ = J.comap κ.toMonoidHom κ.continuous := Function.update_self _ _ _
  have hU (v : s) : IsCompact (U v : Set (FiniteLocalGL K (r + 1) v)) := by
    by_cases hv : v = v₀
    · subst v
      rw [hv₀]
      exact isCompact_comapLevel κ J hJ
    · simpa only [U, Function.update_of_ne hv] using hV v
  have hFixed (v : s) (hv : v ≠ v₀) :
      fixed v ∈ biInvariant (U v).toSubgroup (U v).toSubgroup := by
    simpa only [U, Function.update_of_ne hv] using hFix v
  obtain ⟨hLevel, hBI⟩ := ordinaryPlaceTensorLevel K r s v₀ p F eF hF hF' fixed U hU hFixed
  refine ⟨U, hv₀, hU, hFixed, hLevel, fun h hh => hBI h ?_⟩
  rw [hv₀]
  exact pullback_mem_biInvariant_comap κ J hh

/-- The ordinary finite adelic tensor evaluates as the restricted product
of the selected matrix tests after replacing the distinguished factor. -/
theorem placeTensorTest_finite_eq_product
    (fixed : ∀ v : FinitePlace K, SchwartzBruhat (FiniteLocalGL K (r + 1) v))
    (h : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier)) (x : AdelicGroupPoints K G) :
    let κ := localFieldGL K r s v₀ F eF hF hF'
    let tests := Function.update fixed v₀.val (pullback κ.toHomeomorph h)
    placeTensorTest K r s v₀ F eF hF hF' (fun v => fixed v.val) h (finite K G x) =
      {y : AdelicGroupPoints K G | ∀ v ∉ s, atPlace K G (.inr v) y ∈
        glIntegralSubgroup K (r + 1) v}.indicator
        (fun y => ∏ v ∈ s, tests v (localGLHomeomorph K (r + 1) (.inr v) (atPlace K G (.inr v) y))) x := by
  intro κ tests
  let g := Function.update (fun v : s => fixed v.val) v₀ (pullback κ.toHomeomorph h)
  change GlobalizationTensor.finiteSchwartzTest K (r + 1) s g
    (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1) (finite K G x)) = _
  apply generalLinearFiniteTensorFormula K (r + 1) s g
    (fun v y => tests v (localGLHomeomorph K (r + 1) (.inr v) y)) _ x
  intro v hv y
  by_cases heq : v = v₀.val
  · subst v
    change tests v₀.val (localGLHomeomorph K (r + 1) (.inr v₀.val) y) =
      g v₀ (localGLHomeomorph K (r + 1) (.inr v₀.val) y)
    simp only [tests, g, Function.update_self]
  · have hne : (⟨v, hv⟩ : s) ≠ v₀ := fun hh => heq (congrArg Subtype.val hh)
    simp only [tests, g, Function.update_of_ne heq, Function.update_of_ne hne]

end Ordinary

section Weil

variable (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L]
  [FiniteDimensional K L] (n : ℕ) (s : Finset (FinitePlace K)) (v₀ : FinitePlace K)

local notation "W" => cyclicWeilGroup K L n
local notation "FW" => FiniteAdelicGroupPoints K W
local notation "M" => fun v : FinitePlace K => PlaceGroupPoints K W (Sum.inr v)
local notation "B" => fun v : FinitePlace K => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "U" => fun v : FinitePlace K => localIntegralFamily K L n (Sum.inr v)

/-- The finite Weil tensor with the other factors on the actual local
matrix groups and a varying test in the supplied distinguished model. -/
def weilPlaceTensorTest {E : Type v} [CommRing E] [TopologicalSpace E]
    (eE : B v₀ ≃+* E) (hE : Continuous eE) (hE' : Continuous eE.symm)
    (hTail : IsClopen (finiteTensorTail K W s U : Set FW))
    (hInt : IsCompact {x : FW | ∀ v, finiteTensorProjection K W v x ∈ U v})
    (fixed : ∀ v, SchwartzBruhat (GeneralLinear n (B v)))
    (h : SchwartzBruhat (GeneralLinear n E)) : SchwartzBruhat FW :=
  finiteSchwartzTensor K W s U hTail hInt
    (Function.update
      (fun v => pullback (localPointsHomeomorph K L n (.inr v)).toHomeomorph (fixed v))
      v₀ (pullback (twistedLocalModelCoordinates K L n v₀ eE hE hE').toHomeomorph h))

/-- The upper finite tensor has one common compact open level whenever its
varying local factor is fixed by a prescribed compact open level. -/
def WeilFiniteTensorLevelsStatement : Prop :=
  ∀ (E : Type v) [CommRing E] [TopologicalSpace E]
    (eE : B v₀ ≃+* E) (hE : Continuous eE) (hE' : Continuous eE.symm)
    (hTail : IsClopen (finiteTensorTail K W s U : Set FW))
    (hInt : IsCompact {x : FW | ∀ v, finiteTensorProjection K W v x ∈ U v})
    (fixed : ∀ v, SchwartzBruhat (GeneralLinear n (B v)))
    (J : OpenSubgroup (GeneralLinear n E)),
    IsCompact (J : Set (GeneralLinear n E)) →
    ∃ level : OpenSubgroup FW, IsCompact (level : Set FW) ∧
      ∀ h : SchwartzBruhat (GeneralLinear n E),
        h ∈ biInvariant J.toSubgroup J.toSubgroup →
        weilPlaceTensorTest K L n s v₀ eE hE hE' hTail hInt fixed h ∈
          biInvariant level.toSubgroup level.toSubgroup

theorem weilFiniteTensorLevels : WeilFiniteTensorLevelsStatement K L n s v₀ := by
  intro E _ _ eE hE hE' hTail hInt fixed J hJ
  have hLocal (v : FinitePlace K) :
      ∃ V : OpenSubgroup (M v), IsCompact (V : Set (M v)) ∧
        pullback (localPointsHomeomorph K L n (.inr v)).toHomeomorph (fixed v) ∈
          biInvariant V.toSubgroup V.toSubgroup := by
    obtain ⟨_, _, _, hSep, hCompact, hDisconnected⟩ := finiteBaseChangeLocalGroups K L v n
    let := hSep
    let := hCompact
    let := hDisconnected
    obtain ⟨JV, hJV, hFix⟩ := exists_level_fixes_test (fixed v)
    let e := localPointsHomeomorph K L n (.inr v)
    exact ⟨JV.comap e.toMonoidHom e.continuous, isCompact_comapLevel e JV hJV,
      pullback_mem_biInvariant_comap e JV hFix⟩
  choose V hV hFix using hLocal
  let e := twistedLocalModelCoordinates K L n v₀ eE hE hE'
  let levels := Function.update V v₀ (J.comap e.toMonoidHom e.continuous)
  have hLevels (v : FinitePlace K) : IsCompact (levels v : Set (M v)) := by
    by_cases hv : v = v₀
    · subst v
      simpa only [levels, Function.update_self] using isCompact_comapLevel e J hJ
    · simpa only [levels, Function.update_of_ne hv] using hV v
  obtain ⟨hLevel, hTensor⟩ := adelicFiniteSchwartzTensor K W s U hTail hInt levels (fun v _ => hLevels v)
  refine ⟨_, hLevel, fun h hh => ?_⟩
  apply hTensor
  intro v _
  by_cases hv : v = v₀
  · subst v
    simpa only [levels, Function.update_self] using pullback_mem_biInvariant_comap e J hh
  · simpa only [levels, Function.update_of_ne hv] using hFix v

/-- Evaluating the upper finite tensor on a full adelic point reads the
updated tests in the actual completed matrix coordinates. -/
theorem weilPlaceTensorTest_finite_eq_product {E : Type v} [CommRing E] [TopologicalSpace E]
    (eE : B v₀ ≃+* E) (hE : Continuous eE) (hE' : Continuous eE.symm)
    (hTail : IsClopen (finiteTensorTail K W s U : Set FW))
    (hInt : IsCompact {x : FW | ∀ v, finiteTensorProjection K W v x ∈ U v})
    (fixed : ∀ v, SchwartzBruhat (GeneralLinear n (B v)))
    (h : SchwartzBruhat (GeneralLinear n E)) (x : AdelicGroupPoints K W) :
    let κ := generalLinearRingEquiv (n := n) eE hE hE'
    let tests := Function.update fixed v₀ (pullback κ.toHomeomorph h)
    weilPlaceTensorTest K L n s v₀ eE hE hE' hTail hInt fixed h (finite K W x) =
      {y : AdelicGroupPoints K W | ∀ v ∉ s, atPlace K W (.inr v) y ∈ U v}.indicator
        (fun y => ∏ v ∈ s, tests v (localPointsHomeomorph K L n (.inr v) (atPlace K W (.inr v) y))) x := by
  intro κ tests
  unfold weilPlaceTensorTest
  rw [finiteSchwartzTensor_apply_finite]
  congr 1
  funext y
  apply Finset.prod_congr rfl
  intro v _
  by_cases hv : v = v₀
  · subst v
    simp only [tests, Function.update_self, pullback_apply]
    rfl
  · simp only [tests, Function.update_of_ne hv, pullback_apply]
    rfl

/-- Every test on the distinguished matrix model has the same Weil exterior. -/
theorem weilPlaceTensorTest_finite_eq_local_mul_exterior {E : Type v} [CommRing E] [TopologicalSpace E]
    (eE : B v₀ ≃+* E) (hE : Continuous eE) (hE' : Continuous eE.symm)
    (hTail : IsClopen (finiteTensorTail K W s U : Set FW))
    (hInt : IsCompact {x : FW | ∀ v, finiteTensorProjection K W v x ∈ U v})
    (fixed : ∀ v, SchwartzBruhat (GeneralLinear n (B v))) (hv : v₀ ∈ s)
    (h : SchwartzBruhat (GeneralLinear n E)) (x : AdelicGroupPoints K W) :
    let e := twistedLocalModelCoordinates K L n v₀ eE hE hE'
    let fixedLocal := fun v => pullback (localPointsHomeomorph K L n (.inr v)).toHomeomorph (fixed v)
    weilPlaceTensorTest K L n s v₀ eE hE hE' hTail hInt fixed h (finite K W x) =
      h (e (atPlace K W (.inr v₀) x)) *
        finiteSchwartzTensorExterior K W s U v₀ fixedLocal (finite K W x) := by
  intro e fixedLocal
  exact finiteSchwartzTensor_update_eq_local_mul_exterior K W s U hTail hInt fixedLocal hv
    (pullback e.toHomeomorph h) x

end Weil

end Langlands.TraceFormula
