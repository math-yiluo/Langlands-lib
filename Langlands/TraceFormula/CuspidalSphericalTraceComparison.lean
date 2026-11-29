import Langlands.Automorphic.GeneralLinearCuspidalSummandRealizationProof
import Langlands.Automorphic.GeneralLinearFullAEL2CuspidalCompactnessProof
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalDecompositionProof
import Langlands.Automorphic.GroupSchemeWeilCuspidalTransport
import Langlands.BaseChange.RegularElementaryJacquetTraceProof
import Langlands.BaseChange.UnramifiedGenericSigmaNormalization.Proof
import Langlands.BaseChange.UnramifiedWeylJacquetSupportProof
import Langlands.TraceFormula.CuspidalTwistIsometry
import Langlands.TraceFormula.GeneralLinearTensorSmoothingMoments
import Langlands.TraceFormula.HilbertSumTwistPermutation
import Langlands.TraceFormula.SphericalTraceComparisonFromSmoothing
import Langlands.TraceFormula.SymmetricIntegratedAction
import Langlands.TraceFormula.WeilTensorSmoothingMoments

/-! # Spherical replacement on the cuspidal Hilbert spaces of cyclic base change -/

noncomputable section

set_option autoImplicit false

universe u uF uE

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.BaseChange Langlands.Correspondence Langlands.Unramified
open Langlands.Hecke Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance comparisonIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance comparisonSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

private local instance comparisonFiniteMeasurable (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] :
    MeasurableSpace (FiniteAdelicGroupPoints K G) := borel _

private local instance comparisonFiniteBorel (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] :
    BorelSpace (FiniteAdelicGroupPoints K G) := ⟨rfl⟩

private local instance comparisonLocalAlgebra (K L : Type u) [Field K] [Field L] [NumberField K]
    [Algebra K L] (v : Langlands.Global.FinitePlace K) :
    Algebra (v.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr v)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)

section Smoothing

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [hAffine : IsAffine G.X.left]
  [hFiniteType : LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (Z : CommGroupScheme (Spec (CommRingCat.of K))) (i : Z.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i))
  [hIndex : (characterRestrict i).range.FiniteIndex] (I : Type u) [hFintype : Fintype I]
  (e : Z.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
  [hHaar : (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant]
  (mInf : Measure (InfiniteAdelicGroupPoints K G)) [hInfHaar : mInf.IsHaarMeasure]
  (mFin : Measure (FiniteAdelicGroupPoints K G)) [hFinHaar : mFin.IsHaarMeasure]
  (m : Measure (AdelicGroupPoints K G))
  (hProd : MeasurePreserving (AdelicGroupPoints.split K G).symm (mInf.prod mFin) m)
  {f : InfiniteAdelicGroupPoints K G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)

local notation "S" => fullAEL2CuspidalSubmodule K G hPD hG Z i hi I e hc
local notation "mQ" => positiveRationalQuotientHaarMeasure K G Z i
local notation "Γ" => positiveRationalSubgroup K G Z i
local notation "π" => fullAEL2CuspidalBoundedRightAction K G hPD hG Z i hi I e hc
local notation "R" => adelicSmoothingAction K G mInf mFin m hProd hf hs hPD hG Z i hi I e hc
local notation "R₂" => quotientL2SmoothingAction K G mInf mFin m hProd hf hs Z i hi I e hc

private def HasCompactCuspidalAction : Prop :=
  ∀ (f : C_c(AdelicGroupPoints K G, ℂ)) (hf : Integrable f Measure.haar),
    IsCompactOperator (fullAEL2CuspidalIntegratedAction K G hPD hG Z i hi I e hc
      Measure.haar f hf)

private theorem smoothing_isSymmetric [hInvMeasure : m.IsInvInvariant]
    (U : OpenSubgroup (FiniteAdelicGroupPoints K G))
    (hU : IsCompact (U : Set (FiniteAdelicGroupPoints K G)))
    (hstar : ∀ a, f a⁻¹ = conj (f a)) :
    (R (HeckeAlgebra.normalizedIndicator mFin U hU) 0).IsSymmetric := by
  apply integratedIsometricAction_isSymmetric
  intro a
  simp only [adelicSmoothingWeight, positiveConvolutionPower_zero, map_inv, hstar, map_mul]
  congr 1
  rw [HeckeAlgebra.normalizedIndicator_apply, HeckeAlgebra.normalizedIndicator_apply]
  by_cases ha : AdelicGroupPoints.finite K G a ∈ U
  · simp [ha]
  · have ha' : (AdelicGroupPoints.finite K G a)⁻¹ ∉ U :=
      fun h => ha (U.inv_mem_iff.mp h)
    simp [ha, ha']

private theorem comparisonCuspidalDecomposition [hInvMeasure : m.IsInvInvariant]
    (U : OpenSubgroup (FiniteAdelicGroupPoints K G))
    (hU : IsCompact (U : Set (FiniteAdelicGroupPoints K G)))
    (hstar : ∀ a, f a⁻¹ = conj (f a))
    (hCompact : HasCompactCuspidalAction K G hPD hG Z i hi I e hc) :
    (R (HeckeAlgebra.normalizedIndicator mFin U hU) 0).IsSymmetric ∧
    ∃ D : Set (Submodule ℂ S),
      (∀ P ∈ D, IsIrreducibleClosedSummand
        (fullAEL2CuspidalBoundedRightAction K G hPD hG Z i hi I e hc) P) ∧
      IsHilbertSum ℂ (fun P : D => (P.val : Submodule ℂ S)) (fun P => P.val.subtypeₗᵢ) ∧
      ∀ (P : D) (g : HeckeAlgebra mFin) (x : S), x ∈ P.val → R g 0 x ∈ P.val := by
  refine ⟨smoothing_isSymmetric K G hPD hG Z i hi I e hc mInf mFin m hProd hf hs U hU hstar, ?_⟩
  obtain ⟨D, hD, hSum, _⟩ :=
    groupSchemeFullAEL2CuspidalDecomposition K G hPD hG Z i hi I e hc hCompact
  refine ⟨D, hD, hSum, fun P g x hx => ?_⟩
  have hP := hD _ P.property
  let : CompleteSpace P.val := hP.2.1.completeSpace_coe
  exact adelicSmoothingAction_mem_of_invariant K G mInf mFin m hProd hf hs hPD hG Z i hi I e hc
    P.val hP.2.2.1 g 0 x hx

set_option backward.isDefEq.respectTransparency false in
private theorem compressedTwistedSmoothing_eq_mul
    (J : Lp ℂ 2 mQ →L[ℂ] Lp ℂ 2 mQ) (V : S →L[ℂ] S)
    (hV : ∀ x : S, (V x : Lp ℂ 2 mQ) = J x)
    (g : HeckeAlgebra mFin) :
    (S).orthogonalProjectionOnto ∘L (R₂ g 0 ∘L J) ∘L (S).subtypeL = R g 0 * V := by
  ext1 x
  have h := congrArg (fun A : S →L[ℂ] Lp ℂ 2 mQ => A (V x))
    (subtypeL_comp_adelicSmoothingAction K G mInf mFin m hProd hf hs
      Z i hi I e hc hPD hG g 0)
  change (R g 0 (V x) : Lp ℂ 2 mQ) = R₂ g 0 (V x : Lp ℂ 2 mQ) at h
  change (S).orthogonalProjectionOnto (R₂ g 0 (J x)) = R g 0 (V x)
  rw [← hV x, ← h]
  exact (S).orthogonalProjectionOnto_mem_subspace_eq_self _

set_option maxHeartbeats 1000000 in
private theorem comparisonTwist
    (D : Set (Submodule ℂ S)) (hD : ∀ P ∈ D, IsIrreducibleClosedSummand π P)
    (hSum : IsHilbertSum ℂ (fun P : D => (P.val : Submodule ℂ S)) (fun P => P.val.subtypeₗᵢ))
    (hOne : ∀ P Q : Submodule ℂ S, IsIrreducibleClosedSummand π P →
      IsIrreducibleClosedSummand π Q →
      ∀ (hPi : ∀ a x, x ∈ P → π a x ∈ P) (V : P ≃ₗᵢ[ℂ] Q),
        (∀ a (x : P), (V ⟨π a x, hPi a x x.2⟩ : S) = π a (V x)) → P = Q)
    (α : CategoryTheory.Aut G)
    (hΘ : ∀ x, adelicAut K α x ∈ Γ ↔ x ∈ Γ)
    (hmQ : MeasurePreserving (quotientAutomorphism Γ (adelicAut K α) hΘ).symm mQ mQ) :
    let J := twistOperator Γ (adelicAut K α) hΘ mQ hmQ
    ∃ (V : S ≃ₗᵢ[ℂ] S) (τ : D ≃ D),
      (∀ P : D, ∀ x ∈ P.val, V x ∈ (τ P).val) ∧
      (∀ x : S, (V x : Lp ℂ 2 mQ) = J x) ∧
      ∀ g : HeckeAlgebra mFin,
        (S).orthogonalProjectionOnto ∘L (R₂ g 0 ∘L J) ∘L (S).subtypeL =
          R g 0 * V.toLinearIsometry.toContinuousLinearMap := by
  intro J
  obtain ⟨V, hV, hCov⟩ := cuspidalTwistIsometry K G hPD hG Z i hi I e hc α.asIso
    (adelicAut K α) (adelicAut_apply K α) hΘ hmQ
  let : ∀ P : D, CompleteSpace (P.val : Submodule ℂ S) :=
    fun P => (hD _ P.property).2.1.completeSpace_coe
  obtain ⟨τ, hτ⟩ := hilbertSumTwistPermutation S (AdelicGroupPoints K G) π
    (norm_fullAEL2CuspidalBoundedRightAction K G hPD hG Z i hi I e hc)
    D hD hSum hOne (adelicAut K α).toMulEquiv V hCov
  refine ⟨V, τ, ?_, hV, fun g => ?_⟩
  · intro P x hx
    rw [← hτ P]
    exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  · exact compressedTwistedSmoothing_eq_mul K G hPD hG Z i hi I e hc
      mInf mFin m hProd hf hs J _ hV g

end Smoothing

/-- Compression to a moved summand vanishes after any number of applications
of a smoothing operator preserving the summands. -/
private theorem movedCompression_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Type*} (W : D → Submodule ℂ H) [∀ P, CompleteSpace (W P)]
    (hSum : IsHilbertSum ℂ (fun P => W P) (fun P => (W P).subtypeₗᵢ))
    (R T : H →L[ℂ] H) (V : H ≃ₗᵢ[ℂ] H) (τ : D → D)
    (hR : ∀ P x, x ∈ W P → R x ∈ W P) (hT : ∀ P x, x ∈ W P → T x ∈ W P)
    (hV : ∀ P x, x ∈ W P → V x ∈ W (τ P)) {A : H →L[ℂ] H}
    (hA : A = R * V.toLinearIsometry.toContinuousLinearMap)
    (P : D) (hP : τ P ≠ P) (k : ℕ) :
    summandCompression (W P) (A * T ^ k) = 0 := by
  subst A
  have hPow (Q : D) (x : H) (hx : x ∈ W Q) : (T ^ k) x ∈ W Q := by
    induction k with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hx
    | succ j ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hT Q _ ih
  apply compression_eq_zero_of_ne W hSum _ τ _ P hP
  intro Q x hx
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  exact hR (τ Q) _ (hV Q _ (hPow Q x hx))

set_option hygiene false in
local notation "GG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

set_option hygiene false in
local notation "GW" => weilGroup K L GG

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the actual cuspidal spaces for `GL_{r+1}` and its Weil restriction, equality of
the ordinary and twisted elementary smoothing moments with one scalar implies equality
for all spherical replacements of the distinguished local factors. -/
def CuspidalSphericalTraceComparisonStatement : Prop :=
  GeneralLinearCuspidalLocalComponentTraceStatement.{u, u} →
  WeilGeneralLinearCuspidalSummandRealizationStatement.{u} →
  WeilGeneralLinearCuspidalLocalTwistedTraceStatement.{u, u} →
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (L : Type u) [Field L] [NumberField L] [CompactSpace (AdeleQuotient L)]
    [Algebra K L] [FiniteDimensional K L] (σK : L ≃ₐ[K] L) (r : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive GW)
    (ZW : CommGroupScheme (Spec (CommRingCat.of K))) (iW : ZW.toGrp ⟶ GW)
    (hiW : Function.Injective (characterRestrict iW))
    [(characterRestrict iW).range.FiniteIndex]
    (IW : Type u) [Fintype IW]
    (eW : ZW.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IW) (hcW : IsCentral iW)
    [(Measure.haar : Measure (normOneSubgroup K GW)).IsMulRightInvariant]
    (ZG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : ZG.toGrp ⟶ GG)
    (hiG : Function.Injective (characterRestrict iG))
    [(characterRestrict iG).range.FiniteIndex]
    (IG : Type u) [Fintype IG]
    (eG : ZG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG) (hcG : IsCentral iG)
    [(Measure.haar : Measure (normOneSubgroup K GG)).IsMulRightInvariant]
    (mInfW : Measure (InfiniteAdelicGroupPoints K GW)) [mInfW.IsHaarMeasure]
    (mFinW : Measure (FiniteAdelicGroupPoints K GW)) [mFinW.IsHaarMeasure]
    (mW : Measure (AdelicGroupPoints K GW)) [mW.IsHaarMeasure] [mW.IsInvInvariant]
    (hProdW : MeasurePreserving (AdelicGroupPoints.split K GW).symm (mInfW.prod mFinW) mW)
    (mInfG : Measure (InfiniteAdelicGroupPoints K GG)) [mInfG.IsHaarMeasure]
    (mFinG : Measure (FiniteAdelicGroupPoints K GG)) [mFinG.IsHaarMeasure]
    (mG : Measure (AdelicGroupPoints K GG)) [mG.IsHaarMeasure] [mG.IsInvInvariant]
    (hProdG : MeasurePreserving (AdelicGroupPoints.split K GG).symm (mInfG.prod mFinG) mG)
    (fInfW : InfiniteAdelicGroupPoints K GW → ℂ)
    (hfW : Continuous fInfW) (hsW : HasCompactSupport fInfW)
    (fInfG : InfiniteAdelicGroupPoints K GG → ℂ)
    (hfG : Continuous fInfG) (hsG : HasCompactSupport fInfG),
    (∀ a, fInfW a⁻¹ = conj (fInfW a)) → (∀ a, fInfG a⁻¹ = conj (fInfG a)) →
    ∀ (KW : OpenSubgroup (FiniteAdelicGroupPoints K GW))
      (hKW : IsCompact (KW : Set (FiniteAdelicGroupPoints K GW)))
    (s : Finset (Langlands.Global.FinitePlace K)) (v : s)
    (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (E : PadicField.{uE} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (l : ℕ) (hcyc : IsCyclicAlgebra σ l)
    (he : E.canonicalTopologicalData.ramificationIndex =
      F.canonicalTopologicalData.ramificationIndex)
    (b : SphericalHeckeAlgebra E r →ₐ[ℂ] SphericalHeckeAlgebra F r),
    IsUnramifiedBaseChangeHom F E l r b →
    ∀ (eF : FiniteCompletion K v ≃+* F.Carrier) (heF : Continuous eF) (heF' : Continuous eF.symm)
      (eE : LocalBaseChangeAlgebra K L (.inr v.val) ≃+* E.Carrier)
      (heE : Continuous eE) (heE' : Continuous eE.symm),
    (∀ a, eE (localGalois K L σK (.inr v.val) a) = σ (eE a)) →
    ∀ (fG : ∀ w : s, SchwartzBruhat (FiniteLocalGL K (r + 1) w))
      (UG : ∀ w : s, OpenSubgroup (FiniteLocalGL K (r + 1) w))
      (hUG : ∀ w : s, IsCompact (UG w : Set (FiniteLocalGL K (r + 1) w))),
    (∀ w : s, w ≠ v → ∀ x k, k ∈ UG w → fG w (x * k) = fG w x) →
    let hG := GroupScheme.isConnectedReductive_generalLinear K (Fin (r + 1))
    let SW := fullAEL2CuspidalSubmodule K GW hPD hW ZW iW hiW IW eW hcW
    let _SG := fullAEL2CuspidalSubmodule K GG hPD hG ZG iG hiG IG eG hcG
    let πW := fullAEL2CuspidalBoundedRightAction K GW hPD hW ZW iW hiW IW eW hcW
    let RW := adelicSmoothingAction K GW mInfW mFinW mW hProdW hfW hsW hPD hW ZW iW hiW IW eW hcW
    let RG := adelicSmoothingAction K GG mInfG mFinG mG hProdG hfG hsG hPD hG ZG iG hiG IG eG hcG
    let R₂ := quotientL2SmoothingAction K GW mInfW mFinW mW hProdW hfW hsW ZW iW hiW IW eW hcW
    let ekW := HeckeAlgebra.normalizedIndicator mFinW KW hKW
    let ekG := HeckeAlgebra.normalizedIndicator mFinG (placeTensorLevel K r s UG)
      (isCompact_placeTensorLevel K r s UG hUG)
    let TW := RW ekW 0
    let TG := RG ekG 0
    IsTraceClass TW → IsTraceClass TG →
    HasCompactCuspidalAction K GW hPD hW ZW iW hiW IW eW hcW →
    (∀ P Q : Submodule ℂ SW, IsIrreducibleClosedSummand πW P →
      IsIrreducibleClosedSummand πW Q →
      ∀ (hPi : ∀ a x, x ∈ P → πW a x ∈ P) (V : P ≃ₗᵢ[ℂ] Q),
        (∀ a (x : P), (V ⟨πW a x, hPi a x x.2⟩ : SW) = πW a (V x)) → P = Q) →
    let Θ := adelicAut K (unitGaloisAut K L GG σK)
    let Γ := positiveRationalSubgroup K GW ZW iW
    let mQ := positiveRationalQuotientHaarMeasure K GW ZW iW
    ∀ (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
      (hΘQ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm mQ mQ),
    MeasurePreserving Θ mW mW →
    (∀ a, adelicSmoothingWeight K GW mInfW fInfW ekW 0 (Θ a) =
      adelicSmoothingWeight K GW mInfW fInfW ekW 0 a) →
    let X := StrictWeight (r + 1) ⊕ SphericalHeckeAlgebra E r
    let tests (w : StrictWeight (r + 1)) :=
      regularElementaryBaseChangeTests F E σ l hcyc he w.val w.property
    let testE : X → SchwartzBruhat (GeneralLinear (r + 1) E.Carrier) :=
      Sum.elim (fun w => (tests w).1) (fun φ => φ.val)
    let testF : X → SchwartzBruhat (GeneralLinear (r + 1) F.Carrier) :=
      Sum.elim (fun w => (tests w).2) (fun φ => (b φ).val)
    (∀ z (x : GeneralLinear (r + 1) F.Carrier) (k : FiniteLocalGL K (r + 1) v), k ∈ UG v →
      testF z (x * localFieldGL K r s v F eF heF heF' k) = testF z x) →
    let κ := generalLinearRingEquiv (n := r + 1) eE heE heE'
    let gv := fun a => localPointsEquiv K L (r + 1) (.inr v.val) (atPlace K GW (.inr v.val) a)
    ∀ (gW : X → HeckeAlgebra mFinW) (cW : FiniteAdelicGroupPoints K GW → ℂ),
    (∀ x, ∀ k : KW, ∀ y, gW x (y * k) = gW x y) →
    (∀ x a, gW x (AdelicGroupPoints.finite K GW a) =
      testE x (κ (gv a)) * cW (AdelicGroupPoints.finite K GW a)) →
    (∀ a z, cW (AdelicGroupPoints.finite K GW (a * ofPlace K GW (.inr v.val) z)) =
      cW (AdelicGroupPoints.finite K GW a)) →
    let J := twistOperator Γ Θ hΘ mQ hΘQ
    let A (x : X) := SW.orthogonalProjectionOnto ∘L (R₂ (gW x) 0 ∘L J) ∘L SW.subtypeL
    let A' (x : X) := RG (placeTensorTest K r s v F eF heF heF' fG (testF x)) 0
    ∀ d : ℂ,
    (∀ w k, operatorTrace (A (Sum.inl w) * TW ^ (k + 1)) =
      d * operatorTrace (A' (Sum.inl w) * TG ^ (k + 1))) →
    ∀ φ, operatorTrace (A (Sum.inr φ) * TW) = d * operatorTrace (A' (Sum.inr φ) * TG)

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
theorem cuspidalSphericalTraceComparison : CuspidalSphericalTraceComparisonStatement.{u, uF, uE} := by
  classical
  intro hLocG hRealW hLocW K _ _ _ L _ _ _ _ _ σK r hPD hW ZW iW hiW hIndexW IW hIW eW hcW hHaarW
    ZG iG hiG hIndexG IG _ eG hcG hHaarG mInfW hInfHaarW mFinW hFinHaarW mW _ hInvW hProdW
    mInfG _ mFinG _ mG _ hInvG
    hProdG fInfW hfW hsW fInfG hfG hsG hstarW hstarG KW hKW s v p _ F E _ _ σ l hcyc he
    b hb eF heF heF' eE heE heE' hTwist fG UG hUG hfGU hG SW SG πW RW RG R₂ ekW ekG TW TG
    hTW hTG hCompactW hOneW Θ Γ mQ hΘ hΘQ hΘm hΘT X tests testE testF hTestF κ gv
    gW cW hgWK hfacW hcinvW J A A' d hMom φ
  have hDecompW := comparisonCuspidalDecomposition K GW
    hPD hW ZW iW hiW (hIndex := hIndexW) IW eW hcW (hHaar := hHaarW)
    mInfW mFinW mW hProdW hfW hsW (hInvMeasure := hInvW) KW hKW hstarW hCompactW
  obtain ⟨hSymW, DW, hDW, hSumW, hRW⟩ := hDecompW
  have hCompactG := @generalLinearFullAEL2CuspidalCompactness K _ _ (r + 1) hPD hG
    ZG iG hiG hIndexG IG _ eG hcG hHaarG
  have hDecompG := comparisonCuspidalDecomposition K GG
    hPD hG ZG iG hiG (hIndex := hIndexG) IG eG hcG (hHaar := hHaarG)
    mInfG mFinG mG hProdG hfG hsG (hInvMeasure := hInvG)
    (placeTensorLevel K r s UG) (isCompact_placeTensorLevel K r s UG hUG) hstarG hCompactG
  obtain ⟨hSymG, DG, hDG, hSumG, hRG⟩ := hDecompG
  let W (P : DW) : Submodule ℂ SW := P.val
  let W' (P : DG) : Submodule ℂ SG := P.val
  have : ∀ P : DW, CompleteSpace (W P) := fun P => (hDW _ P.property).2.1.completeSpace_coe
  have : ∀ P : DG, CompleteSpace (W' P) := fun P => (hDG _ P.property).2.1.completeSpace_coe
  let affineW : IsAffine (GW).X.left := inferInstance
  let finiteTypeW : LocallyOfFiniteType (GW).X.hom := inferInstance
  with_reducible
    have hUnitary := @comparisonTwist K _ _ GW affineW finiteTypeW hPD hW ZW iW hiW
      hIndexW IW hIW eW hcW hHaarW mInfW hInfHaarW mFinW hFinHaarW mW hProdW fInfW hfW hsW
      DW hDW hSumW hOneW (unitGaloisAut K L GG σK) hΘ hΘQ
  obtain ⟨V, τ, hMove, hV, hA⟩ := hUnitary
  have hUpper := @weilTensorSmoothingMoments hRealW hLocW K _ _ L _ _ _ _ _ σK r
    hPD hW ZW iW hiW hIndexW IW _ eW hcW hHaarW
    mInfW _ mFinW _ mW _ hProdW fInfW hfW hsW KW hKW v.val p _ F E _ σ eE heE heE' hTwist
    hΘ hΘQ hΘm hΘT hTW X testE gW cW hgWK hfacW hcinvW
  with_reducible
    have hFixed (P : {P : DW // τ P = P}) :=
      @hUpper (W P.val) (‹∀ Q : DW, CompleteSpace (W Q)› P.val) (hDW _ P.val.property).1
        (hDW _ P.val.property).2.2.1 (hDW _ P.val.property).2.2.2
        (fun x hx => ⟨V x, by simpa only [P.property] using hMove P.val x hx, hV x⟩)
  choose upper B CW hGenW hCW using hFixed
  have hLower := generalLinearTensorSmoothingMoments generalLinearCuspidalSummandRealization
    hLocG K r hPD ZG iG hiG IG eG hcG mInfG mFinG mG hProdG fInfG hfG hsG
    s v F eF heF heF' fG UG hUG hfGU hTG
  have hOrdinary (P : DG) := hLower (W' P) (hDG _ P.property).1
    (hDG _ P.property).2.2.1 (hDG _ P.property).2.2.2
  choose lower CG hGenG hCG using hOrdinary
  have hCompare := @sphericalTraceComparisonFromSmoothing.{uF, uE, u, u, u, u, u, u}
    regularElementaryJacquetTrace regularElementaryJacquetTrace
    unramifiedWeylJacquetSupport unramifiedWeylJacquetSupport
    unramifiedGenericSigmaNormalization p _ F E _ _ σ l r hcyc he b hb
  with_reducible
    have hCompareOnSums := @hCompare SW _ _ _ SG _ _ _ DW DG W W'
      ‹∀ P : DW, CompleteSpace (W P)› ‹∀ P : DG, CompleteSpace (W' P)›
      hSumW hSumG TW TG hTW hTG hSymW hSymG (fun P => hRW P ekW) (fun P => hRG P ekG)
  with_reducible
    refine hCompareOnSums τ upper lower B hGenW hGenG A A' d ?_ ?_ hMom φ
  · intro P
    constructor
    · intro h
      with_reducible exact ⟨CW ⟨P, h⟩, hCW ⟨P, h⟩⟩
    intro hn x k
    with_reducible
      exact @movedCompression_eq_zero SW _ _ _ DW W (‹∀ Q : DW, CompleteSpace (W Q)›)
        hSumW (RW (gW x) 0) TW V τ
        (fun Q => hRW Q (gW x)) (fun Q => hRW Q ekW) hMove (A x) (hA (gW x)) P hn (k + 1)
  · with_reducible exact fun P => ⟨CG P, fun x k => hCG P (testF x) (hTestF x) k⟩

end Langlands.TraceFormula
