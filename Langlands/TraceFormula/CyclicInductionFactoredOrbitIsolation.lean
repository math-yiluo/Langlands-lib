import Langlands.TraceFormula.CyclicInductionAdelicOrbitIsolation
import Langlands.TraceFormula.CyclicInductionRationalData
import Langlands.BaseChange.CyclicInductionInertAuxiliaryCompletionTest
import Langlands.TraceFormula.WeilAdelicLocalCoordinates

/-! # The restriction polynomial cutoff of a factored induction test -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.AdelicFunctoriality Langlands.GroupScheme Langlands.BaseChange
open Langlands.JacquetLanglands Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.TraceFormula.AdelicGroupAutomorphism
open SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)

universe u

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m d : ℕ}

set_option hygiene false in local notation "GLₘ" =>
  GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in local notation "Wₘ" =>
  weilGroup K L (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K))
set_option hygiene false in local notation "A" => AdelicGroupPoints L GLₘ
set_option hygiene false in local notation "H" => normOneSubgroup L GLₘ
set_option hygiene false in local notation "P" => weilAdelicComparison K L m
set_option hygiene false in local notation "E" => GeneralLinearGroupPoints.adelicHomeomorph L m
set_option hygiene false in local notation "F[" p "]" => (placeCompletion K (.inr p))
set_option hygiene false in local notation "D[" p "]" => LocalBaseChangeAlgebra K L (.inr p)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1300000 in
/-- The factor over a unique finite place agrees with the corresponding
completion coordinate of an adelic upper point. -/
theorem uniquePlaceTensorGeneralLinearEquiv_atPlace (p : FinitePlace K) (w : FinitePlacesAbove L p)
    (hw : ∀ q, q = w) (g : A) :
    uniquePlaceTensorGeneralLinearEquiv p w hw m
      (localPointsEquiv K L m (.inr p) (atPlace K Wₘ (.inr p) ((P).symm g))) =
        FiniteAdelicGL.localProjection L m w.1 (AdelicGL.finite L m (E g)) := by
  have h := cyclicWeilAdelicMap_finiteProjection K L m p w ((P).symm g)
  change FiniteAdelicGL.localProjection L m w.1 (AdelicGL.finite L m (E (P ((P).symm g)))) = _ at h
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  rw [h]
  apply Units.ext
  apply Matrix.ext
  intro j k
  exact uniquePlaceTensorEquiv_apply w hw _

variable (T : CommGroupScheme (Spec (CommRingCat.of L))) (i : T.toGrp ⟶ GLₘ)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) I)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
open Classical in
/-- For a compactly supported tensor whose retained factor at a unique
finite place is elliptically supported, cutting this factor by lower
characteristic coefficients singles out the selected rational restriction class. -/
def CyclicInductionFactoredOrbitIsolationStatement
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] {m d : ℕ} (T : CommGroupScheme (Spec (CommRingCat.of L)))
    (i : T.toGrp ⟶ GLₘ) [(characterRestrict i).range.FiniteIndex] : Prop :=
  ∀ (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ d → 0 < m →
  ∀ (b : Module.Basis (Fin d) K L) (p : FinitePlace K) (w : FinitePlacesAbove L p)
    (hw : ∀ q, q = w) (S : Finset (Place K)), (Sum.inr p : Place K) ∈ S →
  let C := uniquePlaceTensorGeneralLinearEquiv p w hw m
  let emb := algebraRestrictionEmbedding (localBasis K L b (.inr p)) m
  ∀ (loc : (v : Place K) → GeneralLinear m (LocalBaseChangeAlgebra K L v) → ℂ)
    (fₚ : SchwartzBruhat (GeneralLinear m D[p])), loc (.inr p) = fₚ →
    (∀ g, fₚ g ≠ 0 → IsRegularElliptic (C g)) →
  ∀ (f : A → ℂ), HasCompactSupport f →
    IsAdelicFactorization (K := K) (G := Wₘ) S (fun v z => loc v (localPointsEquiv K L m v z))
      (localIntegralFamily K L m) (f ∘ P) →
  ∀ (q₀ : GeneralLinear m L), IsRegularElliptic q₀ → IsRegularSemisimple (restrictionEmbedding b m q₀) →
  ∃ (B : Set (Fin (m * d) → F[p])) (_ : IsCompact B) (hB : IsClopen B),
    coefficients (emb (localRational K L m (.inr p) q₀)) ∈ B ∧
    let loc' := Function.update loc (.inr p)
      (⇑(ConcordanceLocalization.cutoff (hB.preimage
        ((continuous_coefficients (R := F[p])).comp (continuous_localRestriction K L b m (.inr p)))) fₚ))
    ∀ (g : A → ℂ),
      IsAdelicFactorization (K := K) (G := Wₘ) S (fun v z => loc' v (localPointsEquiv K L m v z))
        (localIntegralFamily K L m) (g ∘ P) →
    (∀ x, g x ≠ 0 → f x ≠ 0) ∧
    ∀ (ρ : Measure (intrinsicSubgroup L T)) (r : H) (q : GeneralLinear m L),
      E r.val = AdelicGL.rational L m q →
      (∃ x : H, (∫ a, g (positivePointMap L GLₘ T i a * (x⁻¹ * r * x : H).val) ∂ρ) ≠ 0) →
      (restrictionEmbedding b m q).val.charpoly = (restrictionEmbedding b m q₀).val.charpoly

include hi e in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Bound the support using the locally constant factor, then transfer
the rational isolation cutoff to the tensor coordinates of that factor. -/
theorem cyclicInductionFactoredOrbitIsolation :
    CyclicInductionFactoredOrbitIsolationStatement (K := K) (m := m) (d := d) T i := by
  intro σ hσ hm b p w hw S hp C emb loc fₚ hfₚ hEll f hfc hfac q₀ hq₀ hqreg
  classical
  let : ValuativeRel (FiniteCompletion K p) := FiniteCompletion.valuativeRel p
  have : IsNonarchimedeanLocalField (FiniteCompletion K p) := FiniteCompletion.isNonarchimedeanLocalField p
  let j := algebraMap K F[p]
  let embed := emb.comp C.symm.toMonoidHom
  have hEmbed (q : GeneralLinear m L) :
      embed (Matrix.GeneralLinearGroup.map (algebraMap L (FiniteCompletion L w.1)) q) =
        Matrix.GeneralLinearGroup.map j (restrictionEmbedding b m q) := by
    change emb (C.symm (Matrix.GeneralLinearGroup.map (algebraMap L (FiniteCompletion L w.1)) q)) = _
    let a := (E).symm (AdelicGL.rational L m q)
    have ha : E a = AdelicGL.rational L m q := (E).apply_symm_apply _
    have h := uniquePlaceTensorGeneralLinearEquiv_atPlace p w hw a
    change C (localPointsHomeomorph K L m (.inr p) (atPlace K Wₘ (.inr p) ((P).symm a))) = _ at h
    rw [weilLocalComponent_of_rational K L m a q ha, ha, localProjection_finite_rational] at h
    rw [← h]
    change emb (C.symm (C (localRational K L m (.inr p) q))) = _
    rw [C.symm_apply_apply]
    exact algebraRestrictionEmbedding_localRational K L b m (.inr p) q
  let localize (x : A) := localPointsEquiv K L m (.inr p) (atPlace K Wₘ (.inr p) ((P).symm x))
  have hloc (x : A) : C (localize x) =
      FiniteAdelicGL.localProjection L m w.1 (AdelicGL.finite L m (E x)) :=
    uniquePlaceTensorGeneralLinearEquiv_atPlace p w hw x
  let tail : Set (AdelicGroupPoints K Wₘ) :=
    {x | ∀ v ∉ S, atPlace K Wₘ v x ∈ localIntegralFamily K L m v}
  have hsupport (x : A) (hx : f x ≠ 0) : fₚ (localize x) ≠ 0 := by
    have h := hfac ((P).symm x)
    change f (P ((P).symm x)) = _ at h
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    by_contra hfzero
    have hpzero : loc (.inr p) (localize x) = 0 := by rwa [hfₚ]
    by_cases hmem : (P).symm x ∈ tail
    · rw [Set.indicator_of_mem hmem, Finset.prod_eq_zero hp hpzero] at h
      exact hx h
    · rw [Set.indicator_of_notMem hmem] at h
      exact hx h
  have hcl : IsClosed {x | fₚ (localize x) ≠ 0} :=
    ((fₚ.locallyConstant.isClopen_fiber 0).compl.isClosed).preimage
      ((localPointsHomeomorph K L m (.inr p)).continuous.comp
        ((atPlace K Wₘ (.inr p)).continuous.comp (P).symm.continuous))
  have hC (x : A) (hx : x ∈ tsupport f) :
      IsRegularElliptic (FiniteAdelicGL.localProjection L m w.1 (AdelicGL.finite L m (E x))) := by
    rw [← hloc]
    exact hEll _ (closure_minimal (fun z hz => hsupport z hz) hcl hx)
  obtain ⟨B, hBc, hBcl, hBq, hIso⟩ := cyclicInductionAdelicOrbitIsolation T i hi I e
    σ hσ hm b (FiniteCompletion K p) w.1 j embed hEmbed (tsupport f) hfc hC q₀ hq₀ hqreg
  refine ⟨B, hBc, hBcl, ?_, ?_⟩
  · rwa [algebraRestrictionEmbedding_localRational]
  intro loc' g hg
  let cut := ConcordanceLocalization.cutoff (hBcl.preimage
        ((continuous_coefficients (R := F[p])).comp (continuous_localRestriction K L b m (.inr p)))) fₚ
  have hcut (z : GeneralLinear m D[p]) : cut z = if coefficients (emb z) ∈ B then fₚ z else 0 :=
    ConcordanceLocalization.cutoff_apply _ _ _
  have hup : loc' (.inr p) = (cut : GeneralLinear m D[p] → ℂ) := Function.update_self _ _ _
  have hne (v : Place K) (hv : v ≠ .inr p) : loc' v = loc v := Function.update_of_ne hv _ _
  have hvalues (x : A) (hx : g x ≠ 0) : f x ≠ 0 ∧ coefficients (emb (localize x)) ∈ B := by
    have hgx := hg ((P).symm x)
    have hfx := hfac ((P).symm x)
    change g (P ((P).symm x)) = _ at hgx
    change f (P ((P).symm x)) = _ at hfx
    rw [ContinuousMulEquiv.apply_symm_apply] at hgx hfx
    have htail : (P).symm x ∈ tail := by
      by_contra hn
      rw [Set.indicator_of_notMem hn] at hgx
      exact hx hgx
    rw [Set.indicator_of_mem htail] at hgx hfx
    have hcne : cut (localize x) ≠ 0 := by
      intro hzero
      have hpzero : loc' (.inr p) (localize x) = 0 := by rwa [hup]
      rw [Finset.prod_eq_zero hp hpzero] at hgx
      exact hx hgx
    have hm : coefficients (emb (localize x)) ∈ B := by
      by_contra hn
      apply hcne
      rw [hcut, ite_eq_right hn]
    have heq : g x = f x := by
      rw [hgx, hfx]
      apply Finset.prod_congr rfl
      intro v _
      by_cases hv : v = .inr p
      · subst v
        change loc' (.inr p) (localize x) = loc (.inr p) (localize x)
        rw [hup, hfₚ]
        rw [hcut, ite_eq_left hm]
      · dsimp only
        rw [hne v hv]
    exact ⟨heq ▸ hx, hm⟩
  refine ⟨fun x hx => (hvalues x hx).1, fun ρ r q hq ho => hIso ρ g ?_ ?_ r q hq ho⟩
  · intro x hx
    exact subset_tsupport f (hvalues x hx).1
  · intro x hx
    change coefficients (embed (FiniteAdelicGL.localProjection L m w.1
      (AdelicGL.finite L m (E x)))) ∈ B
    rw [← hloc x]
    change coefficients (emb (C.symm (C (localize x)))) ∈ B
    rw [C.symm_apply_apply]
    exact (hvalues x hx).2

end Langlands.TraceFormula
