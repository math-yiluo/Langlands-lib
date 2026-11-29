import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Global.AdelicGLInverseTranspose
import Langlands.TraceFormula.AdelicFixedLevelSmoothing
import Langlands.TraceFormula.FiniteGlobalizationTensor
import Langlands.TraceFormula.GeneralLinearSummandLocalFactor
import Langlands.TraceFormula.SmoothingEigenspaceHilbertSum

/-! # Smoothing moments of finite tensor tests on cuspidal summands of `GL_n` -/

noncomputable section

set_option autoImplicit false

universe u uF

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.BaseChange Langlands.Correspondence Langlands.Unramified
open Langlands.Hecke

namespace Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalGeneralLinearLocallyCompactSpace n

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

local instance tensorMomentsIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance tensorMomentsSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local instance tensorMomentsDecEq (K : Type u) [Field K] [NumberField K] :
    DecidableEq (Langlands.Global.FinitePlace K) := Classical.decEq _

private local instance tensorMomentsFiniteMeasurable (K : Type u) [Field K] [NumberField K]
    (n : ℕ) : MeasurableSpace (FiniteAdelicGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K))) := borel _

private local instance tensorMomentsFiniteBorel (K : Type u) [Field K] [NumberField K]
    (n : ℕ) : BorelSpace (FiniteAdelicGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K))) := ⟨rfl⟩

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

section Tests

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)
  (s : Finset (Langlands.Global.FinitePlace K)) (v : s)
  {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (eF : FiniteCompletion K v ≃+* F.Carrier) (heF : Continuous eF) (heF' : Continuous eF.symm)

/-- The local entrywise identification of `GL_{r+1}(K_v)` with `GL_{r+1}(F)`. -/
abbrev localFieldGL : FiniteLocalGL K (r + 1) v ≃ₜ* GeneralLinear (r + 1) F.Carrier :=
  generalLinearRingEquiv eF heF heF'

/-- The finite tensor test with local factor `h ∘ ε` at the distinguished place `v` and the
given factors at the other places of `s`, on the actual finite adelic points. -/
def placeTensorTest (f : ∀ w : s, SchwartzBruhat (FiniteLocalGL K (r + 1) w))
    (h : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier)) :
    SchwartzBruhat (FiniteAdelicGroupPoints K GLₙ) :=
  Hecke.TestFunction.pullback (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1)).toHomeomorph
    (GlobalizationTensor.finiteSchwartzTest K (r + 1) s
      (Function.update f v (Hecke.TestFunction.pullback
        (localFieldGL K r s v F eF heF heF').toHomeomorph h)))

/-- The corresponding level subgroup of the actual finite adelic points. -/
def placeTensorLevel (U : ∀ w : s, OpenSubgroup (FiniteLocalGL K (r + 1) w)) :
    OpenSubgroup (FiniteAdelicGroupPoints K GLₙ) :=
  OpenSubgroup.comap (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1)).toMonoidHom
    (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1)).continuous
    (GlobalizationTensor.finiteLevel K (r + 1) s U)

theorem finiteComplement_update (f : ∀ w : s, SchwartzBruhat (FiniteLocalGL K (r + 1) w))
    (a : SchwartzBruhat (FiniteLocalGL K (r + 1) v)) :
    GlobalizationTensor.finiteComplement K (r + 1) s (Function.update f v a) v =
      GlobalizationTensor.finiteComplement K (r + 1) s f v := by
  funext g
  unfold GlobalizationTensor.finiteComplement
  congr 1
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]

/-- The finite tensor at the finite part of an adelic point: the complement times the local
test at the image of the `v`-component. -/
theorem placeTensorTest_finite (f : ∀ w : s, SchwartzBruhat (FiniteLocalGL K (r + 1) w))
    (h : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier)) (x : AdelicGroupPoints K GLₙ) :
    placeTensorTest K r s v F eF heF heF' f h (AdelicGroupPoints.finite K GLₙ x) =
      GlobalizationTensor.finiteComplement K (r + 1) s f v
          (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1)
            (AdelicGroupPoints.finite K GLₙ x)) *
        h (localPlaceFieldEquiv K r v F eF heF heF' (atPlace K GLₙ (.inr v) x)) := by
  unfold placeTensorTest
  rw [Hecke.TestFunction.pullback_apply, GlobalizationTensor.finiteTest_eq_complement_mul _ _ _ _ v,
    finiteComplement_update, Function.update_self, Hecke.TestFunction.pullback_apply]
  congr 1
  have h1 : FiniteAdelicGL.localProjection K (r + 1) v
      ((GeneralLinearGroupPoints.finiteHomeomorph K (r + 1)).toHomeomorph
        (AdelicGroupPoints.finite K GLₙ x)) =
      GlobalizationTensor.finiteComponent K (r + 1) v
        (GeneralLinearGroupPoints.adelicHomeomorph K (r + 1) x) := by
    change FiniteAdelicGL.localProjection K (r + 1) v
      (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1) (AdelicGroupPoints.finite K GLₙ x)) = _
    rw [GeneralLinearGroupPoints.finiteHomeomorph_finite]
    rfl
  rw [h1, GlobalizationTensor.finiteComponent_adelicHomeomorph]
  rfl

/-- Insertion of a local point at `v` leaves the complement of the finite part unchanged. -/
theorem finiteComplement_finite_mul_ofPlace
    (f : ∀ w : s, SchwartzBruhat (FiniteLocalGL K (r + 1) w)) (x : AdelicGroupPoints K GLₙ)
    (y : PlaceGroupPoints K GLₙ (.inr v)) :
    GlobalizationTensor.finiteComplement K (r + 1) s f v
        (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1)
          (AdelicGroupPoints.finite K GLₙ (x * AdelicGroupPoints.ofPlace K GLₙ (.inr v) y))) =
      GlobalizationTensor.finiteComplement K (r + 1) s f v
        (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1)
          (AdelicGroupPoints.finite K GLₙ x)) := by
  have hy : GeneralLinearGroupPoints.finiteHomeomorph K (r + 1)
      (AdelicGroupPoints.finite K GLₙ (AdelicGroupPoints.ofPlace K GLₙ (.inr v) y)) =
      FiniteAdelicGL.localInclusion K (r + 1) v
        (GroupScheme.GeneralLinear.affinePointsHomeomorph (Fin (r + 1)) (CommRingCat.of K)
          (placeCompletion K (.inr v)) y) := by
    rw [GeneralLinearGroupPoints.finiteHomeomorph_finite, GlobalizationTensor.adelicHomeomorph_ofPlace]
    exact AdelicGL.finite_ofFinite K (r + 1) _
  rw [map_mul, map_mul, hy]
  have := GlobalizationTensor.finiteComplement_insert K (r + 1) s f v
    (GroupScheme.GeneralLinear.affinePointsHomeomorph (Fin (r + 1)) (CommRingCat.of K)
      (placeCompletion K (.inr v)) y)
    (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1) (AdelicGroupPoints.finite K GLₙ x)) 1
  simpa only [mul_one] using this

/-- A finite-place insertion has trivial archimedean component. -/
theorem infinite_ofPlace (y : PlaceGroupPoints K GLₙ (.inr v)) :
    AdelicGroupPoints.infinite K GLₙ (AdelicGroupPoints.ofPlace K GLₙ (.inr v) y) = 1 := by
  apply (GeneralLinearGroupPoints.infiniteHomeomorph K (r + 1)).injective
  rw [GeneralLinearGroupPoints.infiniteHomeomorph_infinite, GlobalizationTensor.adelicHomeomorph_ofPlace,
    map_one]
  exact GlobalizationTensor.infinite_includeFinite K (r + 1) v _

/-- The level subgroup is compact when the prescribed local subgroups are. -/
theorem isCompact_placeTensorLevel (U : ∀ w : s, OpenSubgroup (FiniteLocalGL K (r + 1) w))
    (hU : ∀ w : s, IsCompact (U w : Set (FiniteLocalGL K (r + 1) w))) :
    IsCompact (placeTensorLevel K r s U : Set (FiniteAdelicGroupPoints K GLₙ)) := by
  have h := GlobalizationTensor.isCompact_finiteLevel K (r + 1) s U hU
  exact (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1)).toHomeomorph.isCompact_preimage.mpr h

/-- The finite tensor is right invariant under the level subgroup. -/
theorem placeTensorTest_mul_of_mem (f : ∀ w : s, SchwartzBruhat (FiniteLocalGL K (r + 1) w))
    (h : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier))
    (U : ∀ w : s, OpenSubgroup (FiniteLocalGL K (r + 1) w))
    (hf : ∀ (w : s), w ≠ v → ∀ (x k : FiniteLocalGL K (r + 1) w), k ∈ U w → f w (x * k) = f w x)
    (hh : ∀ (x : GeneralLinear (r + 1) F.Carrier) (k : FiniteLocalGL K (r + 1) v), k ∈ U v →
      h (x * localFieldGL K r s v F eF heF heF' k) = h x)
    (g k : FiniteAdelicGroupPoints K GLₙ) (hk : k ∈ placeTensorLevel K r s U) :
    placeTensorTest K r s v F eF heF heF' f h (g * k) =
      placeTensorTest K r s v F eF heF heF' f h g := by
  unfold placeTensorTest
  rw [Hecke.TestFunction.pullback_apply, Hecke.TestFunction.pullback_apply]
  change GlobalizationTensor.finiteSchwartzTest K (r + 1) s _
      (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1) (g * k)) =
    GlobalizationTensor.finiteSchwartzTest K (r + 1) s _
      (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1) g)
  rw [map_mul]
  refine GlobalizationTensor.finiteTest_mul_of_mem K (r + 1) s _ U ?_ _ _ hk
  intro w x k' hk'
  by_cases hw : w = v
  · subst hw
    rw [Function.update_self, Hecke.TestFunction.pullback_apply,
      Hecke.TestFunction.pullback_apply]
    change h (localFieldGL K r s w F eF heF heF' (x * k')) = h (localFieldGL K r s w F eF heF heF' x)
    rw [map_mul]
    exact hh _ k' hk'
  · rw [Function.update_of_ne hw]
    exact hf w hw x k' hk'

end Tests

section Moments

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- On every irreducible cuspidal summand of `GL_{r+1}` over a number field, the traces of the
smoothing moments of a finite tensor test split off the distribution character of one generic
irreducible admissible representation of `GL_{r+1}(F)` at the local test of the distinguished
place `v`, with a factor depending only on the power. Here `F` is a p-adic field identified
with the completion at `v`, the smoothing is the fixed-level operator at the tensor level, and
the local tests at `v` are right invariant under the image of the local level subgroup. -/
def GeneralLinearTensorSmoothingMomentsStatement : Prop :=
  GeneralLinearCuspidalSummandRealizationStatement.{u} →
  GeneralLinearCuspidalLocalComponentTraceStatement.{u, u} →
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ)
    (hPD : ParabolicDynamicStatement.{u})
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLₙ)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant]
    (mInf : Measure (InfiniteAdelicGroupPoints K GLₙ)) [mInf.IsHaarMeasure]
    (mFin : Measure (FiniteAdelicGroupPoints K GLₙ)) [mFin.IsHaarMeasure]
    (m : Measure (AdelicGroupPoints K GLₙ)) [m.IsHaarMeasure]
    (hProduct : MeasurePreserving (AdelicGroupPoints.split K GLₙ).symm (mInf.prod mFin) m)
    (fInf : InfiniteAdelicGroupPoints K GLₙ → ℂ) (hf : Continuous fInf)
    (hcs : HasCompactSupport fInf)
    (s : Finset (Langlands.Global.FinitePlace K)) (v : s) {p : ℕ} [Fact p.Prime]
    (F : PadicField.{uF} p)
    (eF : FiniteCompletion K v ≃+* F.Carrier) (heF : Continuous eF) (heF' : Continuous eF.symm)
    (f : ∀ w : s, SchwartzBruhat (FiniteLocalGL K (r + 1) w))
    (U : ∀ w : s, OpenSubgroup (FiniteLocalGL K (r + 1) w))
    (hU : ∀ w : s, IsCompact (U w : Set (FiniteLocalGL K (r + 1) w))),
    (∀ w : s, w ≠ v → ∀ (x k : FiniteLocalGL K (r + 1) w), k ∈ U w → f w (x * k) = f w x) →
    let hG := GroupScheme.isConnectedReductive_generalLinear K (Fin (r + 1))
    let S := fullAEL2CuspidalSubmodule K _ hPD hG T i hi I e hc
    let πc := fullAEL2CuspidalBoundedRightAction K _ hPD hG T i hi I e hc
    let R := adelicSmoothingAction K GLₙ mInf mFin m hProduct hf hcs hPD hG T i hi I e hc
    let T' := R (HeckeAlgebra.normalizedIndicator mFin (placeTensorLevel K r s U)
      (isCompact_placeTensorLevel K r s U hU)) 0
    IsTraceClass T' →
    ∀ (P : Submodule ℂ S) [CompleteSpace P], P ≠ ⊥ →
      (∀ a, ∀ x ∈ P, πc a x ∈ P) →
      (∀ Q : Submodule ℂ S, Q ≤ P → IsClosed (Q : Set S) →
        (∀ a, ∀ x ∈ Q, πc a x ∈ Q) → Q = ⊥ ∨ Q = P) →
      ∃ (A : AutomorphicObject.{uF, u} F r.succPNat) (C : ℕ → ℂ),
        (∃ ψ : NontrivialAdditiveCharacter F, Whittaker.IsGeneric ψ r A.obj.representation) ∧
        ∀ h : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier),
          (∀ (x : GeneralLinear (r + 1) F.Carrier) (k : FiniteLocalGL K (r + 1) v), k ∈ U v →
            h (x * localFieldGL K r s v F eF heF heF' k) = h x) →
          ∀ k : ℕ,
            operatorTrace (E := (P : Submodule ℂ S)) (summandCompression P
              (R (placeTensorTest K r s v F eF heF heF' f h) 0 * T' ^ (k + 1))) =
              Character.distribution (sphericalHaar F r) A.obj.representation A.property.2 h *
                C k

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
theorem generalLinearTensorSmoothingMoments :
    GeneralLinearTensorSmoothingMomentsStatement.{u, uF} := by
  intro hReal hLocal K _ _ _ r hPD T i hi _ I _ e hc _ mInf _ mFin _ m _ hProduct fInf hf hcs
    s v p _ F eF heF heF' f U hU hfU hG S πc R T' hT' P _ hP hInv hIrr
  let κ := localPlaceFieldEquiv K r v F eF heF heF'
  let : MeasurableSpace (PlaceGroupPoints K GLₙ (.inr v)) := borel _
  have : BorelSpace (PlaceGroupPoints K GLₙ (.inr v)) := ⟨rfl⟩
  have : LocallyCompactSpace (PlaceGroupPoints K GLₙ (.inr v)) :=
    κ.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : TotallyDisconnectedSpace (PlaceGroupPoints K GLₙ (.inr v)) :=
    ⟨isTotallyDisconnected_of_image κ.continuous.continuousOn κ.injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have h2 := generalLinearSummandLocalFactor hReal hLocal K r hPD T i hi I e hc v m F eF heF heF'
  obtain ⟨A, C0, hgen, hC0⟩ := h2 P hP hInv hIrr
  let comp : FiniteAdelicGroupPoints K GLₙ → ℂ := fun y =>
    GlobalizationTensor.finiteComplement K (r + 1) s f v
      (GeneralLinearGroupPoints.finiteHomeomorph K (r + 1) y)
  let fw (k : ℕ) : AdelicGroupPoints K GLₙ → ℂ :=
    adelicSmoothingWeight K GLₙ mInf fInf comp (k + 1)
  refine ⟨A, fun k => C0 (fw k), hgen, fun h hh k => ?_⟩
  let g : HeckeAlgebra mFin := placeTensorTest K r s v F eF heF heF' f h
  have hg : ∀ k : placeTensorLevel K r s U, ∀ x, g (x * k) = g x := fun k x =>
    placeTensorTest_mul_of_mem K r s v F eF heF heF' f h U hfU hh x k k.2
  have hpow := adelicFixedLevelSmoothingPowers K GLₙ mInf mFin m hProduct hf hcs hPD hG T i hi I e hc
    (placeTensorLevel K r s U) (isCompact_placeTensorLevel K r s U hU) g hg 1
    (Commute.one_left _) (k + 1)
  simp only [mul_one] at hpow
  have hTpow : IsTraceClass (T' ^ (k + 1)) := by
    rw [pow_succ]
    exact isTraceClass_postcomp T' (T' ^ k) hT'
  have hTC0 : IsTraceClass (R g 0 * T' ^ (k + 1)) := isTraceClass_postcomp _ _ hTpow
  have hfun : adelicSmoothingWeight K GLₙ mInf fInf g (k + 1) =
      fun x => h (κ (atPlace K GLₙ (.inr v) x)) * fw k x := by
    funext x
    change positiveConvolutionPower mInf fInf (k + 1) (AdelicGroupPoints.infinite K GLₙ x) *
        g (AdelicGroupPoints.finite K GLₙ x) =
      h (κ (atPlace K GLₙ (.inr v) x)) *
        (positiveConvolutionPower mInf fInf (k + 1) (AdelicGroupPoints.infinite K GLₙ x) *
          comp (AdelicGroupPoints.finite K GLₙ x))
    rw [placeTensorTest_finite]
    ring
  have hinv : ∀ (x : AdelicGroupPoints K GLₙ) (y : PlaceGroupPoints K GLₙ (.inr v)),
      fw k (x * AdelicGroupPoints.ofPlace K GLₙ (.inr v) y) = fw k x := by
    intro x y
    change positiveConvolutionPower mInf fInf (k + 1)
        (AdelicGroupPoints.infinite K GLₙ (x * AdelicGroupPoints.ofPlace K GLₙ (.inr v) y)) *
        comp (AdelicGroupPoints.finite K GLₙ (x * AdelicGroupPoints.ofPlace K GLₙ (.inr v) y)) =
      positiveConvolutionPower mInf fInf (k + 1) (AdelicGroupPoints.infinite K GLₙ x) *
        comp (AdelicGroupPoints.finite K GLₙ x)
    rw [map_mul (AdelicGroupPoints.infinite K GLₙ), infinite_ofPlace, mul_one]
    exact congrArg _ (finiteComplement_finite_mul_ofPlace K r s v f x y)
  have hw := adelicSmoothingWeight_integrable K GLₙ mInf mFin m hProduct hf hcs g (k + 1)
  have hint : Integrable (fun x => h (κ (atPlace K GLₙ (.inr v) x)) * fw k x) m := hfun ▸ hw
  have hcongr : ∀ (φ ψ : AdelicGroupPoints K GLₙ → ℂ) (hφ : Integrable φ m)
      (hψ : Integrable ψ m), φ = ψ →
      fullAEL2CuspidalIntegratedAction K _ hPD hG T i hi I e hc m φ hφ =
        fullAEL2CuspidalIntegratedAction K _ hPD hG T i hi I e hc m ψ hψ := by
    rintro φ ψ hφ hψ rfl
    rfl
  have key : adelicSmoothingAction K GLₙ mInf mFin m hProduct hf hcs hPD hG T i hi I e hc
      g (k + 1) =
      fullAEL2CuspidalIntegratedAction K _ hPD hG T i hi I e hc m _ hint :=
    hcongr _ _ hw hint hfun
  rw [hpow, key] at hTC0 ⊢
  exact hC0 h (fw k) hinv hint (isTraceClass_compression P _ hTC0)

end Moments

end Langlands.TraceFormula
