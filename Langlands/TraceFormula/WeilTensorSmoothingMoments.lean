import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Global.AdelicOpenIwasawaCompact
import Langlands.TraceFormula.QuotientL2FixedLevelSmoothing
import Langlands.TraceFormula.SmoothingEigenspaceHilbertSum
import Langlands.TraceFormula.WeilSummandLocalFactor

/-! # Twisted smoothing moments of factored tests on cuspidal summands of `Res_{L/K} GL_n` -/

noncomputable section

set_option autoImplicit false

universe u uF uE uX

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.BaseChange Langlands.Correspondence Langlands.Unramified
open Langlands.Hecke Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

/-- A point inserted at a finite place has trivial archimedean component. -/
theorem AdelicGroupPoints.infinite_ofPlace_inr (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (v : Langlands.Global.FinitePlace F) (z : PlaceGroupPoints F G (.inr v)) :
    AdelicGroupPoints.infinite F G (AdelicGroupPoints.ofPlace F G (.inr v) z) = 1 := by
  apply (InfiniteAdelicGroupPoints.completions F G).injective
  funext w
  rw [map_one, InfiniteAdelicGroupPoints.completions_apply,
    ← AdelicGroupPoints.atInfinitePlace_eq_atPlace_infinite, Pi.one_apply]
  exact AdelicGroupPoints.atPlace_ofPlace_of_ne F G (.inr v) (.inl w) (by simp) z

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalGeneralLinearLocallyCompactSpace n

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

local instance weilMomentsIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance weilMomentsSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

private local instance weilMomentsFiniteMeasurable (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] :
    MeasurableSpace (FiniteAdelicGroupPoints K G) := borel _

private local instance weilMomentsFiniteBorel (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] :
    BorelSpace (FiniteAdelicGroupPoints K G) := ⟨rfl⟩

private local instance weilMomentsLocalAlgebra (K L : Type u) [Field K] [Field L] [NumberField K]
    [Algebra K L] (v : Langlands.Global.FinitePlace K) :
    Algebra (v.adicCompletion K) (LocalBaseChangeAlgebra K L (Sum.inr v)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)

set_option hygiene false in
local notation "GLᵣ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

set_option hygiene false in
local notation "Wᵣ" => weilGroup K L GLᵣ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- On a twist-stable irreducible cuspidal summand of `Res_{L/K} GL_{r+1}`, the traces of the
twisted smoothing moments of finite tests factored at a finite place `v` split off the twisted
distribution of one generic irreducible admissible representation of `GL_{r+1}(E)` with a
`σ`-intertwiner, times a factor depending only on the power. Here `E` is a p-adic field
identified with the local algebra at `v` compatibly with the Galois automorphisms, the
smoothing is the fixed-level operator at a twist-stable level, and the finite tests are the
local test at `v` times one complement invariant under insertion at `v`. -/
def WeilTensorSmoothingMomentsStatement : Prop :=
  WeilGeneralLinearCuspidalSummandRealizationStatement.{u} →
  WeilGeneralLinearCuspidalLocalTwistedTraceStatement.{u, u} →
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)]
    (σK : L ≃ₐ[K] L) (r : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive Wᵣ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wᵣ)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K Wᵣ)).IsMulRightInvariant]
    (mInf : Measure (InfiniteAdelicGroupPoints K Wᵣ)) [mInf.IsHaarMeasure]
    (mFin : Measure (FiniteAdelicGroupPoints K Wᵣ)) [mFin.IsHaarMeasure]
    (m : Measure (AdelicGroupPoints K Wᵣ)) [m.IsHaarMeasure]
    (hProduct : MeasurePreserving (AdelicGroupPoints.split K Wᵣ).symm (mInf.prod mFin) m)
    (fInf : InfiniteAdelicGroupPoints K Wᵣ → ℂ) (hf : Continuous fInf)
    (hcs : HasCompactSupport fInf)
    (Kl : OpenSubgroup (FiniteAdelicGroupPoints K Wᵣ))
    (hKl : IsCompact (Kl : Set (FiniteAdelicGroupPoints K Wᵣ)))
    (v : Langlands.Global.FinitePlace K) {p : ℕ} [Fact p.Prime]
    (F : PadicField.{uF} p) (E : PadicField.{uE} p) [Algebra F.Carrier E.Carrier]
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier)
    (eE : LocalBaseChangeAlgebra K L (.inr v) ≃+* E.Carrier)
    (heE : Continuous eE) (heE' : Continuous eE.symm),
    (∀ a, eE (localGalois K L σK (.inr v) a) = σ (eE a)) →
    let S := fullAEL2CuspidalSubmodule K Wᵣ hPD hG T i hi I e hc
    let πc := fullAEL2CuspidalBoundedRightAction K Wᵣ hPD hG T i hi I e hc
    let Θ : AdelicGroupPoints K Wᵣ ≃ₜ* AdelicGroupPoints K Wᵣ :=
      adelicAut K (unitGaloisAut K L GLᵣ σK)
    let κ := generalLinearRingEquiv (n := r + 1) eE heE heE'
    let gv : AdelicGroupPoints K Wᵣ → GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (.inr v)) :=
      fun g => localPointsEquiv K L (r + 1) (.inr v) (atPlace K Wᵣ (.inr v) g)
    let R := adelicSmoothingAction K Wᵣ mInf mFin m hProduct hf hcs hPD hG T i hi I e hc
    let R2 := quotientL2SmoothingAction K Wᵣ mInf mFin m hProduct hf hcs T i hi I e hc
    let ek := HeckeAlgebra.normalizedIndicator mFin Kl hKl
    let Tsm := R ek 0
    ∀ (hΘ : ∀ x, Θ x ∈ positiveRationalSubgroup K Wᵣ T i ↔
        x ∈ positiveRationalSubgroup K Wᵣ T i)
      (hΘμ : MeasurePreserving
        (quotientAutomorphism (positiveRationalSubgroup K Wᵣ T i) Θ hΘ).symm
        (positiveRationalQuotientHaarMeasure K Wᵣ T i)
        (positiveRationalQuotientHaarMeasure K Wᵣ T i)),
      let IΘ := twistOperator (positiveRationalSubgroup K Wᵣ T i) Θ hΘ
        (positiveRationalQuotientHaarMeasure K Wᵣ T i) hΘμ
      MeasurePreserving Θ m m →
      (∀ a, adelicSmoothingWeight K Wᵣ mInf fInf ek 0 (Θ a) =
        adelicSmoothingWeight K Wᵣ mInf fInf ek 0 a) →
      IsTraceClass Tsm →
    ∀ (X : Type uX) (testE : X → SchwartzBruhat (GeneralLinear (r + 1) E.Carrier))
      (g : X → HeckeAlgebra mFin) (c : FiniteAdelicGroupPoints K Wᵣ → ℂ),
      (∀ x, ∀ k : Kl, ∀ y, g x (y * k) = g x y) →
      (∀ x a, g x (AdelicGroupPoints.finite K Wᵣ a) =
        testE x (κ (gv a)) * c (AdelicGroupPoints.finite K Wᵣ a)) →
      (∀ a z, c (AdelicGroupPoints.finite K Wᵣ (a * ofPlace K Wᵣ (.inr v) z)) =
        c (AdelicGroupPoints.finite K Wᵣ a)) →
    ∀ (P : Submodule ℂ S) [CompleteSpace P], P ≠ ⊥ →
      (∀ a, ∀ x ∈ P, πc a x ∈ P) →
      (∀ Q : Submodule ℂ S, Q ≤ P → IsClosed (Q : Set S) →
        (∀ a, ∀ x ∈ Q, πc a x ∈ Q) → Q = ⊥ ∨ Q = P) →
      (∀ x ∈ P, ∃ y ∈ P, (y : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Wᵣ T i)) =
        IΘ (x : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Wᵣ T i))) →
      ∃ (A : AutomorphicObject.{uE, u} E r.succPNat)
        (B : SigmaIntertwiner σ (r + 1) A.obj.representation) (C : ℕ → ℂ),
        (∃ ψ : NontrivialAdditiveCharacter E, Whittaker.IsGeneric ψ r A.obj.representation) ∧
        ∀ (x : X) (k : ℕ),
          set_option backward.isDefEq.respectTransparency false in
          operatorTrace (E := (P : Submodule ℂ S)) (summandCompression P
            ((S.orthogonalProjectionOnto ∘L (R2 (g x) 0 ∘L IΘ) ∘L S.subtypeL) * Tsm ^ (k + 1))) =
            twistedDistribution (sphericalHaar E r) A.obj.representation A.property.2
              B.toLinearMap (testE x) * C k

set_option maxHeartbeats 1000000 in
/-- The local factor statement of `WeilSummandLocalFactor`, elaborated in this module so that
its terms agree with those of `WeilTensorSmoothingMomentsStatement`. -/
private def WeilLocalFactorHere : Prop :=
  WeilGeneralLinearCuspidalSummandRealizationStatement.{u} →
  WeilGeneralLinearCuspidalLocalTwistedTraceStatement.{u, u} →
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)]
    (σK : L ≃ₐ[K] L) (r : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive Wᵣ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wᵣ)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K Wᵣ)).IsMulRightInvariant]
    (ν : Measure (AdelicGroupPoints K Wᵣ)) [ν.IsHaarMeasure]
    (v : Langlands.Global.FinitePlace K) {p : ℕ} [Fact p.Prime]
    (F : PadicField.{uF} p) (E : PadicField.{uE} p) [Algebra F.Carrier E.Carrier]
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier)
    (eE : LocalBaseChangeAlgebra K L (.inr v) ≃+* E.Carrier)
    (heE : Continuous eE) (heE' : Continuous eE.symm),
    (∀ a, eE (localGalois K L σK (.inr v) a) = σ (eE a)) →
    let S := fullAEL2CuspidalSubmodule K Wᵣ hPD hG T i hi I e hc
    let πc := fullAEL2CuspidalBoundedRightAction K Wᵣ hPD hG T i hi I e hc
    let Θ : AdelicGroupPoints K Wᵣ ≃ₜ* AdelicGroupPoints K Wᵣ :=
      adelicAut K (unitGaloisAut K L GLᵣ σK)
    let κ := generalLinearRingEquiv (n := r + 1) eE heE heE'
    let gv : AdelicGroupPoints K Wᵣ → GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (.inr v)) :=
      fun g => localPointsEquiv K L (r + 1) (.inr v) (atPlace K Wᵣ (.inr v) g)
    ∀ (P : Submodule ℂ S) [CompleteSpace P], P ≠ ⊥ →
      (∀ a, ∀ x ∈ P, πc a x ∈ P) →
      (∀ Q : Submodule ℂ S, Q ≤ P → IsClosed (Q : Set S) →
        (∀ a, ∀ x ∈ Q, πc a x ∈ Q) → Q = ⊥ ∨ Q = P) →
    ∀ (hΘ : ∀ x, Θ x ∈ positiveRationalSubgroup K Wᵣ T i ↔
        x ∈ positiveRationalSubgroup K Wᵣ T i)
      (hΘμ : MeasurePreserving
        (quotientAutomorphism (positiveRationalSubgroup K Wᵣ T i) Θ hΘ).symm
        (positiveRationalQuotientHaarMeasure K Wᵣ T i)
        (positiveRationalQuotientHaarMeasure K Wᵣ T i)),
      let IΘ := twistOperator (positiveRationalSubgroup K Wᵣ T i) Θ hΘ
        (positiveRationalQuotientHaarMeasure K Wᵣ T i) hΘμ
      (∀ x ∈ P, ∃ y ∈ P, (y : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Wᵣ T i)) =
        IΘ (x : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Wᵣ T i))) →
      ∃ (A : AutomorphicObject.{uE, u} E r.succPNat)
        (B : SigmaIntertwiner σ (r + 1) A.obj.representation)
        (C : (AdelicGroupPoints K Wᵣ → ℂ) → ℂ),
        (∃ ψ : NontrivialAdditiveCharacter E, Whittaker.IsGeneric ψ r A.obj.representation) ∧
        ∀ (fv : SchwartzBruhat (GeneralLinear (r + 1) E.Carrier))
          (fw : AdelicGroupPoints K Wᵣ → ℂ),
          (∀ g x, fw (g * ofPlace K Wᵣ (.inr v) x) = fw g) →
          ∀ hf : Integrable (fun g => fv (κ (gv g)) * fw g) ν,
            let Rf := haarQuotientL2IntegratedAction K Wᵣ T i hi I e hc ν _ hf
            let BP : P →L[ℂ] P := P.orthogonalProjectionOnto ∘L
              (S.orthogonalProjectionOnto ∘L (Rf ∘L IΘ) ∘L S.subtypeL) ∘L P.subtypeL
            IsTraceClass (E := (P : Submodule ℂ S)) BP →
              set_option backward.isDefEq.respectTransparency false in
              operatorTrace (E := (P : Submodule ℂ S)) BP =
                twistedDistribution (sphericalHaar E r) A.obj.representation A.property.2
                  B.toLinearMap fv * C fw

section Transfer

-- Keep the Weil group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] AdelicGroupAutomorphism.weilGroup AffineWeil.groupScheme
  AffineWeil.unitBaseChange Corepresented.groupScheme

set_option maxHeartbeats 2000000 in
private theorem weilLocalFactorHere : WeilLocalFactorHere.{u, uF, uE} :=
  weilSummandLocalFactor

end Transfer

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem weilTensorSmoothingMoments :
    WeilTensorSmoothingMomentsStatement.{u, uF, uE, uX} := by
  intro hReal hLocal K _ _ L _ _ _ _ _ σK r hPD hG T i hi _ I _ e hc _ mInf _ mFin _ m _ hProduct
    fInf hf hcs Kl hKl v p _ F E _ σ eE heE heE' hTwist S πc Θ κ gv R R2 ek Tsm hΘ hΘμ IΘ hΘm
    hInvT hT' X testE g c hgK hfac hcinv P _ hP hInv hIrr hPΘ
  have h3 := weilLocalFactorHere hReal hLocal K L σK r hPD hG T i hi I e hc m v F E σ eE
    heE heE' hTwist
  have h4 := h3 P hP hInv hIrr hΘ hΘμ hPΘ
  obtain ⟨A, B, C0, hgen, hC0⟩ := h4
  let fw (k : ℕ) := adelicSmoothingWeight K _ mInf fInf c (k + 1)
  refine ⟨A, B, fun k => C0 (fw k), hgen, fun x k => ?_⟩
  have hcomm : Commute IΘ (R2 ek 0) :=
    commute_twistOperator_quotientL2SmoothingAction K _ mInf mFin m hProduct hf hcs T i hi I e hc
      Θ hΘ hΘμ hΘm ek 0 hInvT
  have hpow := quotientL2FixedLevelSmoothingPowers K _ mInf mFin m hProduct hf hcs T i hi I e hc
    Kl hKl (g x) (hgK x) IΘ hcomm (k + 1)
  have hsub := subtypeL_comp_adelicSmoothingAction_pow K _ mInf mFin m hProduct hf hcs T i hi I e
    hc hPD hG ek 0 (k + 1)
  have hpow' : ∀ Z : S →L[ℂ] Lp ℂ 2 (positiveRationalQuotientHaarMeasure K _ T i),
      R2 (g x) 0 ∘L (IΘ ∘L ((R2 ek 0 ^ (k + 1)) ∘L Z)) = R2 (g x) (k + 1) ∘L (IΘ ∘L Z) := by
    intro Z
    have h := congrArg (fun Y => Y ∘L Z) hpow
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] at h
    exact h
  have hop : (S.orthogonalProjectionOnto ∘L (R2 (g x) 0 ∘L IΘ) ∘L S.subtypeL) * Tsm ^ (k + 1) =
      S.orthogonalProjectionOnto ∘L (R2 (g x) (k + 1) ∘L IΘ) ∘L S.subtypeL := by
    rw [ContinuousLinearMap.mul_def]
    simp only [ContinuousLinearMap.comp_assoc]
    rw [hsub, hpow']
  have hTpow : IsTraceClass (Tsm ^ (k + 1)) := by
    rw [pow_succ]
    exact isTraceClass_postcomp Tsm (Tsm ^ k) hT'
  have hTC0 : IsTraceClass ((S.orthogonalProjectionOnto ∘L (R2 (g x) 0 ∘L IΘ) ∘L S.subtypeL) *
      Tsm ^ (k + 1)) := isTraceClass_postcomp _ _ hTpow
  have hfun : adelicSmoothingWeight K _ mInf fInf (g x) (k + 1) =
      fun a => testE x (κ (gv a)) * fw k a := by
    funext a
    change positiveConvolutionPower mInf fInf (k + 1) (AdelicGroupPoints.infinite K _ a) *
        g x (AdelicGroupPoints.finite K _ a) =
      testE x (κ (gv a)) *
        (positiveConvolutionPower mInf fInf (k + 1) (AdelicGroupPoints.infinite K _ a) *
          c (AdelicGroupPoints.finite K _ a))
    rw [hfac]
    ring
  have hinvw : ∀ a z,
      fw k (a * ofPlace K _ (.inr v) z) = fw k a := by
    intro a z
    change positiveConvolutionPower mInf fInf (k + 1)
        (AdelicGroupPoints.infinite K _ (a * ofPlace K _ (.inr v) z)) *
        c (AdelicGroupPoints.finite K _ (a * ofPlace K _ (.inr v) z)) =
      positiveConvolutionPower mInf fInf (k + 1) (AdelicGroupPoints.infinite K _ a) *
        c (AdelicGroupPoints.finite K _ a)
    rw [map_mul (AdelicGroupPoints.infinite K _), AdelicGroupPoints.infinite_ofPlace_inr,
      mul_one, hcinv]
  have hw := adelicSmoothingWeight_integrable K _ mInf mFin m hProduct hf hcs (g x) (k + 1)
  have hint : Integrable (fun a => testE x (κ (gv a)) * fw k a) m := hfun ▸ hw
  have hcongr : ∀ (φ ψ : AdelicGroupPoints K _ → ℂ) (hφ : Integrable φ m)
      (hψ : Integrable ψ m), φ = ψ →
      haarQuotientL2IntegratedAction K _ T i hi I e hc m φ hφ =
        haarQuotientL2IntegratedAction K _ T i hi I e hc m ψ hψ := by
    rintro φ ψ hφ hψ rfl
    rfl
  have key : R2 (g x) (k + 1) = haarQuotientL2IntegratedAction K _ T i hi I e hc m _ hint :=
    hcongr _ _ hw hint hfun
  rw [hop, key] at hTC0 ⊢
  exact hC0 (testE x) (fw k) hinvw hint (isTraceClass_compression P _ hTC0)

end Langlands.TraceFormula
