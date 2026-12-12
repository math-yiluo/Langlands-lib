import Langlands.TraceFormula.CyclicInductionIsolatedFactoredTrace
import Langlands.TraceFormula.CyclicInductionFactoredOrbitIsolation
import Langlands.TraceFormula.CyclicInductionRationalTestNonvanishing
import Langlands.TraceFormula.WeilFiniteTensorExpansionVaryingPlace
import Langlands.TraceFormula.GeneralLinearGlobalizationTensorTrace
import Langlands.TraceFormula.CyclicInductionGroupedTensorMatching
import Langlands.BaseChange.CyclicInductionAlgebraFactorScalar

/-! # The nonzero selecting trace with common away factors -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.BaseChange Langlands.GeneralLinear Langlands.JacquetLanglands Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.BaseChange.SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic.GroupSchemeFunctions
open scoped CategoryTheory.MonObj CompactlySupported Classical Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

open GlobalizationTensor

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4600

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth
  generalLinearInductionMatchingPlaceMeasurable generalLinearInductionMatchingPlaceBorel
  generalLinearInductionMatchingLocalMeasurable generalLinearInductionMatchingLocalBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r d : ℕ) (b : Module.Basis (Fin d) K L)

set_option hygiene false in local notation "rank" => (r + 1)
set_option hygiene false in local notation "N" => ((r + 1) * d)
set_option hygiene false in local notation "V" => Langlands.Global.FinitePlace K
set_option hygiene false in local notation "GLₘ" => cyclicBaseGroup L rank
set_option hygiene false in local notation "GLₙ" => cyclicBaseGroup K N
set_option hygiene false in local notation "Wₘ" => cyclicWeilGroup K L rank
set_option hygiene false in local notation "AH" => AdelicGroupPoints L GLₘ
set_option hygiene false in local notation "AG" => AdelicGroupPoints K GLₙ
set_option hygiene false in local notation "AW" => AdelicGroupPoints K Wₘ
set_option hygiene false in local notation "H" => normOneSubgroup L GLₘ
set_option hygiene false in local notation "G" => normOneSubgroup K GLₙ
set_option hygiene false in local notation "P" => weilAdelicComparison K L rank
set_option hygiene false in local notation "EH" => GeneralLinearGroupPoints.adelicHomeomorph L rank
set_option hygiene false in local notation "EG" => GeneralLinearGroupPoints.adelicHomeomorph K N
set_option hygiene false in local notation "U" => localIntegralFamily K L rank
set_option hygiene false in local notation "D[" i "]" => LocalBaseChangeAlgebra K L i
set_option hygiene false in local notation "M[" i "]" => GeneralLinear rank D[i]
set_option hygiene false in local notation "emb[" i "]" => algebraRestrictionEmbedding (localBasis K L b i) rank
set_option hygiene false in local notation "rW[" x "]" => (P).symm ((EH).symm (AdelicGL.rational L rank x))

variable (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ GLₘ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH) [(Measure.haar : Measure H).IsMulRightInvariant]
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ GLₙ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG] (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG)
  (hcG : IsCentral iG) [(Measure.haar : Measure G).IsMulRightInvariant]
  (σ : L ≃ₐ[K] L) (ε : L) (detChar : HeckeCharacter K) (hdetChar : detChar.IsUnitary)
  (μG : ∀ i : Place K, Measure (GeneralLinear N (placeCompletion K i)))
  (μH : ∀ i : Place K, Measure M[i])

set_option hygiene false in local notation "Δ" => cyclicInductionPlaceFactor (m := rank) b detChar hdetChar σ ε
set_option hygiene false in local notation "ω" => cyclicInductionAdelicDetCharacter K N detChar hdetChar
set_option hygiene false in local notation "wt[" i "]" =>
  (cyclicInductionPlaceCharacter detChar hdetChar i).comp GeneralLinear.determinant
set_option hygiene false in local notation "om[" i "]" =>
  (ω).comp ((ofPlace K GLₙ i).comp (localGLEquiv K N i).symm.toMonoidHom)
set_option hygiene false in local notation "matchAt[" i "]" => AreWeightedTransferMatching
  emb[i] wt[i] (Δ i) (μG i) (μH i)

variable (s : Finset V) (R : Finset s) (p₀ p₁ p₂ : R) (w : ∀ p : R, FinitePlacesAbove L p.1.1)
  (hw : ∀ (p : R) (q : FinitePlacesAbove L p.1.1), q = w p)

set_option hygiene false in local notation "SU" => numberFieldExceptionalPreimage (L := L) s
set_option hygiene false in local notation "S" => numberFieldLevelPlaces K s
set_option hygiene false in local notation "q[" p "]" => finitePreimagePlace K L s p.1 (w p)
set_option hygiene false in local notation "c[" p "]" => finiteTensorUniqueMatrixEquiv p.1.1 (w p) (hw p) rank
set_option hygiene false in local notation "pull[" p "]" => TestFunction.pullback (c[p]).toHomeomorph
set_option hygiene false in local notation "push[" p "]" => TestFunction.pullback (c[p]).symm.toHomeomorph
set_option hygiene false in local notation "i[" p "]" => (Sum.inr p.1.1 : Place K)
set_option hygiene false in local notation "Test[" p "]" => SchwartzBruhat (FiniteLocalGL L rank (w p).1)
set_option hygiene false in local notation "α" => normalizedPositiveHaarMeasure L GLₘ TH iH hiH IH eH hcH
set_option hygiene false in local notation "tensor" => pullbackCompactAdelicTensor L rank (EH).toHomeomorph
set_option hygiene false in local notation "selectedTest" a:max f:max aU:max =>
  tensor a (finiteTestSum L rank aU (fun k => compactFiniteGlobalizationTest L rank SU (f k)))

set_option maxHeartbeats 6500000 in
/-- Isolate the chosen lower rational polynomial by cutting at the auxiliary
elliptic place. The resulting selecting trace is nonzero and the same finite
expansion works when the distinguished test is replaced. -/
def CyclicInductionIsolatedSelectingTestStatement : Prop :=
  have := ‹(Measure.haar : Measure G).IsMulRightInvariant›;
  IsCyclicAlgebra σ d → ε ≠ 0 → σ ε = (-1) ^ (rank * (d - 1)) * ε → detChar.HasNormKernel L →
  (∀ i ∈ S, (μG i).IsHaarMeasure ∧ (μH i).IsHaarMeasure) →
  (∀ p : V, (Sum.inr p : Place K) ∉ S →
    ∀ (ν₁ : Measure (GeneralLinear N (placeCompletion K (.inr p)))) (ν₂ : Measure M[.inr p]),
      ν₁.IsHaarMeasure → ν₂.IsHaarMeasure →
      ν₁ (glUnitSet K N (.inr p)) = 1 → ν₂ (localUnitSet K L rank (.inr p)) = 1 →
      AreWeightedTransferMatching emb[.inr p] wt[.inr p] (Δ (.inr p)) ν₁ ν₂
        ((glUnitSet K N (.inr p)).indicator 1) ((localUnitSet K L rank (.inr p)).indicator 1)) →
  p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
  ∀ (x : GeneralLinear rank L), IsRegularElliptic x → IsRegularElliptic (restrictionEmbedding b rank x) →
    IsRegularElliptic (emb[i[p₂]] (localRational K L rank i[p₂] x)) →
    IsRegularElliptic (Matrix.GeneralLinearGroup.map (algebraMap L ((w p₂).1.adicCompletion L)) x) →
    (∀ i ∉ S, atPlace K Wₘ i rW[x] ∈ U i ∧ IsTwistedCosetCondition (MonoidHom.id _)
      (atPlace K Wₘ i rW[x]) (U i : Set _)) →
  ∀ (aL : ArchimedeanGL.SmoothCompactKernel L rank)
    (bL : ∀ a : Langlands.Global.InfinitePlace K, C_c(M[.inl a], ℂ))
    (bK : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin N) a.Completion, ℂ)),
    (∀ g, aL.val.val g = ∏ a, bL a (infiniteLocalGL K L rank a g)) →
    (∀ g, 0 ≤ (aL.val.val g).re) → 0 < (aL.val.val (AdelicGL.infinite L rank (AdelicGL.rational L rank x))).re →
    (∀ a, matchAt[.inl a] (bK a) (bL a)) →
  ∀ (F : ∀ p : s, SchwartzBruhat M[.inr p.1]) (B : ∀ p : s, SchwartzBruhat (FiniteLocalGL K N p.1))
    (f₀ : Test[p₀]), F p₀.1 = pull[p₀] f₀ →
    (∀ p : s, HasNonzeroRationalTensorOrbitalIntegral p.1 x (μH (.inr p.1)) (F p)) →
    (∀ p : s, p ≠ p₀.1 → matchAt[.inr p.1] (B p) (F p)) →
    HasVanishingConstantTerms (B p₁.1 : FiniteLocalGL K N p₁.1.1 → ℂ) →
    HasVanishingConstantTerms (push[p₁] (F p₁.1) : FiniteLocalGL L rank (w p₁).1 → ℂ) →
    (∀ g, B p₂.1 g ≠ 0 → IsRegularElliptic g) →
    (∀ g, F p₂.1 g ≠ 0 → IsRegularElliptic (c[p₂] g)) →
  ∀ (Φ₀ : SchwartzBruhat (FiniteLocalGL K N p₀.1.1)) (F₀ : SchwartzBruhat M[i[p₀]]),
    IsRegularSupported Φ₀ → (∀ g, F₀ g ≠ 0 → IsRegularSemisimple (emb[i[p₀]] g)) →
    matchAt[i[p₀]] Φ₀ F₀ →
    (∀ g y, emb[i[p₀]] g = y⁻¹ * emb[i[p₀]] (localRational K L rank i[p₀] x) * y → F₀ g = F p₀.1 g) →
  ∃ (F' : ∀ p : s, SchwartzBruhat M[.inr p.1]) (B' : ∀ p : s, SchwartzBruhat (FiniteLocalGL K N p.1))
    (kDim : s → ℕ) (aU : (∀ p : s, Fin (kDim p)) → ℂ)
    (fL : Test[p₀] → (∀ p : s, Fin (kDim p)) → ∀ q : SU, SchwartzBruhat (FiniteLocalGL L rank q.1)),
    (∀ p : s, p ≠ p₀.1 → matchAt[.inr p.1] (B' p) (F' p)) ∧
    HasVanishingConstantTerms (B' p₁.1 : FiniteLocalGL K N p₁.1.1 → ℂ) ∧
    (∀ g, B' p₂.1 g ≠ 0 → IsRegularElliptic g) ∧
    (∀ f k, fL f k q[p₀] = f) ∧
    (∀ f f' k (q : SU), q ≠ q[p₀] → fL f k q = fL f' k q) ∧
    (∀ f k, HasVanishingConstantTerms (fL f k q[p₁] : FiniteLocalGL L rank (w p₁).1 → ℂ)) ∧
    (∀ f k g, fL f k q[p₂] g ≠ 0 → IsRegularElliptic g) ∧
    (∀ f (x : ∀ p : s, M[.inr p.1]),
      ∑ k, aU k * ∏ p, finiteWeilLocalTensorTest K L rank s (fL f k) p (x p) =
        ∏ p, (Function.update F' p₀.1 (pull[p₀] f) p) (x p)) ∧
    ∀ hf : Integrable (selectedTest aL (fL f₀) aU) (Measure.haar : Measure AH),
      operatorTrace (haarQuotientL2IntegratedAction L GLₘ TH iH hiH IH eH hcH Measure.haar _ hf) ≠ 0

set_option maxHeartbeats 3500000 in
omit [(Measure.haar : Measure H).IsMulRightInvariant] [(Measure.haar : Measure G).IsMulRightInvariant] in
private theorem rationalOrbitalNonzero_cutoff (p : V) (x : GeneralLinear rank L)
    (f : SchwartzBruhat M[.inr p]) (h : HasNonzeroRationalTensorOrbitalIntegral p x (μH (.inr p)) f)
    {B : Set (Fin N → placeCompletion K (.inr p))} (hB : IsClopen B)
    (hx : coefficients (emb[.inr p] (localRational K L rank (.inr p) x)) ∈ B) :
    HasNonzeroRationalTensorOrbitalIntegral p x (μH (.inr p))
      (ConcordanceLocalization.cutoff (hB.preimage
        (continuous_coefficients.comp (continuous_localRestriction K L b rank (.inr p)))) f) := by
  classical
  intro μT _ _ ν hν
  let E := M[.inr p]
  let q : E → Fin N → placeCompletion K (.inr p) := coefficients ∘ emb[.inr p]
  have hq : Continuous q := continuous_coefficients.comp (continuous_localRestriction K L b rank (.inr p))
  have hInv (g y : E) : q (g⁻¹ * y * MonoidHom.id E g) = q y := by
    simp only [q, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv, coefficients_conj]
  let δ := localRational K L rank (.inr p) x
  have he := ConcordanceLocalization.orbital_cutoff (MonoidHom.id E) q hq hB hInv δ ν f
  rw [ite_eq_left (show q δ ∈ B from hx)] at he
  exact fun hz => h μT ν hν (he.symm.trans hz)

set_option maxHeartbeats 42000000 in
set_option synthInstance.maxHeartbeats 700000 in
include TG iG hiG IG eG hcG in
theorem cyclicInductionIsolatedSelectingTest (hPD : ParabolicDynamicStatement.{u}) :
    CyclicInductionIsolatedSelectingTestStatement r d b TH iH hiH IH eH hcH
      σ ε detChar hdetChar μG μH s R p₀ p₁ p₂ w hw := by
  classical
  intro hσ hε hSign hNorm hHaar hUnit h01 h02 h12 x hx hxR hxLoc hx₂ hTail aL bL bK haL hArchNN hArchPos
    hArchMatch F B f₀ hF₀ hOrb hM hCuspK hCuspL hEllK hEllL Φ₀ F₀ hRegK hRegL hM₀ hKeep
  have hS := infinite_mem_numberFieldLevelPlaces K s
  let M := weilHaarFactors K L rank S hS generalLinearIntegralFamilyTopology μH (fun i hi => (hHaar i hi).2)
  let loc : ∀ i : Place K, M[i] → ℂ
    | .inl a => bL a
    | .inr p => if h : p ∈ s then F ⟨p, h⟩ else 0
  have hLocInf (a : Langlands.Global.InfinitePlace K) : loc (.inl a) = bL a := rfl
  have hLocFin (p : s) : loc (.inr p.1) = F p := by simp only [loc, dite_eq_left p.2]
  have hcc (i : Place K) (hi : i ∈ S) : Continuous (loc i) ∧ HasCompactSupport (loc i) := by
    cases i with
    | inl a => exact ⟨(bL a).continuous, (bL a).hasCompactSupport⟩
    | inr p =>
      let q : s := ⟨p, (finite_mem_numberFieldLevelPlaces K s p).mp hi⟩
      rw [show loc (.inr p) = F q from hLocFin q]
      exact ⟨(F q).continuous, (F q).hasCompactSupport⟩
  let provisional := adelicRestrictedProductTest M (fun i y => loc i (localPointsEquiv K L rank i y))
    (fun i hi => (hcc i hi).1.comp (localPointsHomeomorph K L rank i).continuous)
    (fun i hi => (hcc i hi).2.comp_homeomorph (localPointsHomeomorph K L rank i).toHomeomorph)
  have hProv : IsAdelicFactorization K S (fun i y => loc i (localPointsEquiv K L rank i y)) U
      ((⇑provisional ∘ (P).symm) ∘ P) := by
    intro y
    change provisional ((P).symm (P y)) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
    rfl
  obtain ⟨C, hComp, hClopen, hMem, hIso⟩ :=
    cyclicInductionFactoredOrbitIsolation (d := d) TH iH hiH IH eH σ hσ (Nat.succ_pos r)
      b p₂.1.1 (w p₂) (hw p₂) S ((finite_mem_numberFieldLevelPlaces K s _).mpr p₂.1.2)
      loc (F p₂.1) (hLocFin p₂.1) hEllL (⇑provisional ∘ (P).symm)
      (provisional.hasCompactSupport.comp_homeomorph (P).symm.toHomeomorph) hProv x hx hxR.1
  let cutU := ConcordanceLocalization.cutoff (hClopen.preimage
    (continuous_coefficients.comp (continuous_localRestriction K L b rank i[p₂]))) (F p₂.1)
  let cutG := ConcordanceLocalization.cutoff (hClopen.preimage continuous_coefficients) (B p₂.1)
  let F' := Function.update F p₂.1 cutU
  let B' := Function.update B p₂.1 cutG
  have h02' : p₀.1 ≠ p₂.1 := fun h => h02 (Subtype.ext h)
  have h12' : p₁.1 ≠ p₂.1 := fun h => h12 (Subtype.ext h)
  have h01' : p₀.1 ≠ p₁.1 := fun h => h01 (Subtype.ext h)
  have h02'' : i[p₀] ≠ i[p₂] := fun h => h02' (Subtype.ext (Sum.inr_injective h))
  let locF := Function.update loc i[p₂] (⇑cutU)
  have hLocFInf (a : Langlands.Global.InfinitePlace K) : locF (.inl a) = bL a := by
    dsimp only [locF]
    rw [Function.update_of_ne (by simp)]
  have hLocFFin (p : s) : locF (.inr p.1) = F' p := by
    by_cases hp : p = p₂.1
    · subst p
      simp only [locF, F', Function.update_self]
    · have hne : (Sum.inr p.1 : Place K) ≠ i[p₂] := fun h => hp (Subtype.ext (Sum.inr_injective h))
      dsimp only [locF, F']
      rw [Function.update_of_ne hne, Function.update_of_ne hp, hLocFin]
  have hFFin₀ : F' p₀.1 = pull[p₀] f₀ := (Function.update_of_ne h02' ..).trans hF₀
  have hMLoc (p : s) (hp : p ≠ p₀.1) : matchAt[.inr p.1] (B' p) (F' p) := by
    by_cases hp' : p = p₂.1
    · subst p
      simp only [B', F', Function.update_self]
      exact areWeightedTransferMatching_cutoff_coefficients emb[i[p₂]] (continuous_localRestriction K L b rank i[p₂])
        wt[i[p₂]] (Δ i[p₂]) (μG i[p₂]) (μH i[p₂]) (B p₂.1) (F p₂.1) (hM p₂.1 h02'.symm) hClopen
    · simp only [B', F', Function.update_of_ne hp']
      exact hM p hp
  have hCTK : HasVanishingConstantTerms (B' p₁.1 : FiniteLocalGL K N p₁.1.1 → ℂ) := by
    simpa only [B', Function.update_of_ne h12'] using hCuspK
  have hCTu : HasVanishingConstantTerms (push[p₁] (F' p₁.1) : FiniteLocalGL L rank (w p₁).1 → ℂ) := by
    simpa only [F', Function.update_of_ne h12'] using hCuspL
  have hEllK' (g : FiniteLocalGL K N p₂.1.1) (hg : B' p₂.1 g ≠ 0) : IsRegularElliptic g := by
    apply hEllK g
    have Hs : g ∈ Function.support cutG := by simpa only [B', Function.update_self, Function.mem_support] using hg
    change g ∈ Function.support (ConcordanceLocalization.cutoff _ (B p₂.1)) at Hs
    rw [ConcordanceLocalization.support_cutoff] at Hs
    exact Hs.1
  have hEllL' (g : FiniteLocalGL L rank (w p₂).1) (hg : push[p₂] (F' p₂.1) g ≠ 0) : IsRegularElliptic g := by
    have Hs : (c[p₂]).symm g ∈ Function.support cutU := by
      change cutU ((c[p₂]).symm g) ≠ 0
      have hg' : (push[p₂] cutU) g ≠ 0 := by simpa only [F', Function.update_self] using hg
      exact hg'
    change (c[p₂]).symm g ∈ Function.support (ConcordanceLocalization.cutoff _ (F p₂.1)) at Hs
    rw [ConcordanceLocalization.support_cutoff] at Hs
    have he := hEllL ((c[p₂]).symm g) Hs.1
    rwa [(c[p₂]).apply_symm_apply] at he
  obtain ⟨kDim, aU, fL, hAt, hAway, hFixed, hExpand⟩ :=
    weilFiniteTensorExpansionVaryingPlace K L rank s R p₀ w hw F'
  have hCTf (f : Test[p₀]) (k : ∀ p : s, Fin (kDim p)) :
      HasVanishingConstantTerms (fL f k q[p₁] : FiniteLocalGL L rank (w p₁).1 → ℂ) := by
    rw [hFixed f k p₁ h01.symm]
    exact hCTu
  have hEllf (f : Test[p₀]) (k : ∀ p : s, Fin (kDim p)) (g : FiniteLocalGL L rank (w p₂).1)
      (hg : fL f k q[p₂] g ≠ 0) : IsRegularElliptic g := hEllL' g (hFixed f k p₂ h02.symm ▸ hg)
  refine ⟨F', B', kDim, aU, fL, hMLoc, hCTK, hEllK', hAt, hAway, hCTf, hEllf, hExpand, ?_⟩
  intro hf
  let f := selectedTest aL (fL f₀) aU
  have hfSum (y : ∀ p : s, M[.inr p.1]) := hExpand f₀ y
  have hU₀ : Function.update F' p₀.1 (pull[p₀] f₀) = F' := by
    rw [← hFFin₀, Function.update_eq_self]
  have hF : IsAdelicFactorization K S (fun i y => locF i (localPointsEquiv K L rank i y)) U (f ∘ P) := by
    have h := weilGroupedTensorFactorization K L rank s (kernelTest L rank aL) bL aU (fL f₀) F' haL
      (fun y => (hfSum y).trans (congrArg (fun T : ∀ p : s, SchwartzBruhat M[.inr p.1] =>
        ∏ p : s, T p (y p)) hU₀)) locF hLocFInf hLocFFin
    have he : f ∘ P = fun g => ∑ k, aU k * test L rank SU (kernelTest L rank aL) (fL f₀ k)
        (cyclicWeilAdelicMap K L rank g) := by
      funext y
      exact congrFun (pullbackCompactAdelicTensor_globalizationSum L rank SU aU (fL f₀) aL) (P y)
    rw [he]
    exact h
  have hccF (i : Place K) (hi : i ∈ S) : Continuous (locF i) ∧ HasCompactSupport (locF i) := by
    by_cases he : i = i[p₂]
    · subst i
      simp only [locF, Function.update_self]
      exact ⟨cutU.continuous, cutU.hasCompactSupport⟩
    · dsimp only [locF]
      rw [Function.update_of_ne he]
      exact hcc i hi
  have hPos (y : AW) :
      (∏ a : Langlands.Global.InfinitePlace K, locF (.inl a)
        (localPointsEquiv K L rank (.inl a) (atPlace K Wₘ (.inl a) y))) =
        aL.val.val (AdelicGL.infinite L rank (cyclicWeilAdelicMap K L rank y)) := by
    rw [haL]
    simp only [hLocFInf, infiniteLocalGL_cyclicWeilAdelicMap]
  have hOrb' (p : V) (hp : (.inr p : Place K) ∈ S) :
      HasNonzeroRationalTensorOrbitalIntegral p x (μH (.inr p)) (locF (.inr p)) := by
    let q : s := ⟨p, (finite_mem_numberFieldLevelPlaces K s p).mp hp⟩
    rw [show locF (.inr p) = F' q from hLocFFin q]
    by_cases he : q = p₂.1
    · change HasNonzeroRationalTensorOrbitalIntegral q.1 x (μH (.inr q.1)) (F' q)
      dsimp only [F']
      rw [he, Function.update_self]
      exact rationalOrbitalNonzero_cutoff r d b μH p₂.1.1 x (F p₂.1) (hOrb p₂.1) hClopen hMem
    · dsimp only [F']
      rw [Function.update_of_ne he]
      exact hOrb q
  have hNV := cyclicInductionRationalTestNonvanishing b TH iH hiH IH eH hcH S hS μH
    (fun i hi => (hHaar i hi).2) x (w p₂).1 hxR.1
    (by simpa only [localProjection_finite_rational] using hx₂) hTail f locF hF
    (fun i hi => (hccF i hi).1) (fun i hi => (hccF i hi).2)
    (fun y => by
      change 0 ≤ (∏ a : Langlands.Global.InfinitePlace K, locF (.inl a)
        (localPointsEquiv K L rank (.inl a) (atPlace K Wₘ (.inl a) y))).re
      rw [hPos y]
      exact hArchNN _) (by
      change 0 < (∏ a : Langlands.Global.InfinitePlace K, locF (.inl a)
        (localPointsEquiv K L rank (.inl a) (atPlace K Wₘ (.inl a) rW[x]))).re
      rw [hPos rW[x]]
      change 0 < (aL.val.val (AdelicGL.infinite L rank
        (EH (P ((P).symm ((EH).symm (AdelicGL.rational L rank x))))))).re
      rw [ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
      exact hArchPos) hOrb'
  let Bc := Function.update B' p₀.1 Φ₀
  let φloc := baseMatrixTensorFactors K N s bK Bc
  let locG := Function.update locF i[p₀] (⇑F₀)
  let g := adelicRestrictedProductFunction S U (fun i y => locG i (localPointsEquiv K L rank i y)) ∘ (P).symm
  let φ : AG → ℂ := fun z => test K N s (archimedeanTensorTest K N bK) Bc (EG z)
  have hGfac : IsAdelicFactorization K S (fun i y => locG i (localPointsEquiv K L rank i y)) U (g ∘ P) := by
    intro y
    simp only [g, Function.comp_apply, ContinuousMulEquiv.symm_apply_apply]
    rfl
  have hφloc (i : Place K) (hi : i ∈ S) : Continuous (φloc i) ∧ HasCompactSupport (φloc i) :=
    (baseChangeLocalTensorTest K L N s bK Bc 0 0 i hi).1
  have hlocG (i : Place K) (hi : i ∈ S) : Continuous (locG i) ∧ HasCompactSupport (locG i) := by
    by_cases he : i = i[p₀]
    · subst i
      simpa only [locG, Function.update_self] using And.intro F₀.continuous F₀.hasCompactSupport
    · simpa only [locG, Function.update_of_ne he] using hccF i hi
  have hLocMatchFin (q : s) : matchAt[.inr q.1] (φloc (.inr q.1)) (locG (.inr q.1)) := by
    rw [show φloc (.inr q.1) = Bc q from baseMatrixTensorFactors_finite K N s bK Bc q]
    by_cases he : q = p₀.1
    · subst q
      simpa only [Bc, locG, Function.update_self] using hM₀
    · have hn : (Sum.inr q.1 : Place K) ≠ i[p₀] := fun h => he (Subtype.ext (Sum.inr_injective h))
      simpa only [Bc, Function.update_of_ne he, locG, Function.update_of_ne hn, hLocFFin q] using hMLoc q he
  have hLocMatch (i : Place K) (hi : i ∈ S) : matchAt[i] (φloc i) (locG i) := by
    cases i with
    | inl a =>
      have h₁ : φloc (.inl a) = bK a := baseMatrixTensorFactors_infinite K N s bK Bc a
      have h₂ : locG (.inl a) = bL a := (Function.update_of_ne (by simp) ..).trans (hLocFInf a)
      exact h₁.symm ▸ h₂.symm ▸ hArchMatch a
    | inr p => exact hLocMatchFin ⟨p, (finite_mem_numberFieldLevelPlaces K s p).mp hi⟩
  have hφZero : φloc i[p₀] = Φ₀ := (baseMatrixTensorFactors_finite K N s bK Bc p₀.1).trans
    (congrArg (fun F : SchwartzBruhat (FiniteLocalGL K N p₀.1.1) => ⇑F) (Function.update_self ..))
  have hGZero : locG i[p₀] = F₀ := Function.update_self ..
  have hFZero : locF i[p₀] = F p₀.1 := (Function.update_of_ne h02'' ..).trans (hLocFin p₀.1)
  have hEllLower : IsRegularElliptic (FiniteAdelicGL.localProjection K N p₂.1.1
      (AdelicGL.finite K N (AdelicGL.rational K N (restrictionEmbedding b rank x)))) := by
    rw [localProjection_finite_rational]
    exact (algebraRestrictionEmbedding_localRational K L b rank i[p₂] x) ▸ hxLoc
  obtain ⟨_, hTC, _, hExpansion⟩ := generalLinearGlobalizationTensorSumTrace L rank SU aU (fL f₀)
    hPD (isConnectedReductive_generalLinear L (Fin rank)) TH iH hiH IH eH hcH
    (Nat.succ_pos r) aL q[p₁] q[p₂] (hCTf f₀) (hEllf f₀)
  have hExp : GeneralLinearSimpleTraceExpansion L rank TH iH hiH IH eH hcH (w p₂).1 f hf :=
    ⟨hTC, hExpansion⟩
  have hIso' := (hIso f hF).2
  have hWeight (i : Place K) : om[i] = wt[i] := MonoidHom.ext fun y =>
    cyclicInductionAdelicDetCharacter_ofPlace K N detChar hdetChar i y
  refine cyclicInductionIsolatedFactoredTrace b TH iH hiH IH eH hcH TG iG hiG IG eG hcG σ hσ detChar hNorm ω
    (fun _ => rfl) S hS μG μH hHaar Δ
    (cyclicInductionAlgebraFactorProduct K L d rank b detChar hdetChar σ hσ ε hε hSign)
    (fun a => cyclicInductionPlaceFactor_infinite_square_mul b detChar hdetChar hNorm.hasFiniteOrder σ ε a)
    (fun p hp νG νH hG hH nG nH => by rw [hWeight]; exact hUnit p hp νG νH hG hH nG nH)
    p₀.1.1 (w p₂).1 p₂.1.1 (restrictionEmbedding b rank x) hEllLower φloc locF locG hφloc hlocG
    (fun i hi => by rw [hWeight]; exact hLocMatch i hi)
    ⟨p₀.1.1, (finite_mem_numberFieldLevelPlaces K s _).mpr p₀.1.2,
      by rw [hφZero]; exact hRegK, by rw [hGZero]; exact hRegL⟩
    (fun i _ hi => (Function.update_of_ne hi ..).symm) ?_ φ f g
    ?_ hF hGfac hf hExp (fun r' y hr hy => hIso' α r'.val y hr hy) hNV
  · intro y z hz
    rw [hFZero, hGZero]
    exact (hKeep y z ((algebraRestrictionEmbedding_localRational K L b rank i[p₀] x).symm ▸ hz)).symm
  · simpa only [φ, φloc, baseMatrixTensorFactors, Function.comp_apply, MulEquiv.symm_apply_apply]
      using baseTensor_isAdelicFactorization K N s bK Bc

end Langlands.TraceFormula
