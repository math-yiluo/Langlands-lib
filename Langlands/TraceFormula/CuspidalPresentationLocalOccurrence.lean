import Langlands.TraceFormula.WeilFiniteLocalInclusion
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.GeneralLinearCuspidalSummandRealizationStatement
import Langlands.TraceFormula.WeilGeneralLinearCuspidalSummandRealizationStatement
import Langlands.Global.GeneralLinearLocalInclusionComparison

/-! # Local occurrence of an arithmetic cuspidal presentation in its Hilbert summand -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.Global hiding FinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

universe u uV

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

private local instance presentationOccurrenceRationalGroup (L : Type u) [Field L] [NumberField L]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions L n) :=
  Submodule.addCommGroup _
private local instance presentationOccurrenceContinuousGroup (L : Type u) [Field L] [NumberField L]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions L n) :=
  Submodule.addCommGroup _
private local instance presentationOccurrenceSmoothGroup (L : Type u) [Field L] [NumberField L]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions L n) :=
  Submodule.addCommGroup _
private local instance presentationOccurrenceFormsGroup (L : Type u) [Field L] [NumberField L]
    (n : ℕ) : AddCommGroup (AutomorphicForms L n) :=
  Submodule.addCommGroup _
private local instance presentationOccurrenceRealizationGroup (L : Type u) [Field L] [NumberField L]
    (n : ℕ) (R : OperatorRealization L n) : AddCommGroup R.Space :=
  Submodule.addCommGroup _
private local instance presentationOccurrenceLocalGroup {L : Type u} [Field L] [NumberField L]
    {n : ℕ} {p : Langlands.Global.FinitePlace L} (A : LocalRealization L n p) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

section Matrix

variable (K : Type u) [Field K] [NumberField K] (G : GroupScheme (Spec (CommRingCat.of K)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant]
  (L : Type u) [Field L] [NumberField L] [CompactSpace (AdeleQuotient L)] (r : ℕ)

set_option hygiene false in
local notation "Q" => PositiveRationalQuotient K G T i
set_option hygiene false in
local notation "Γ" => positiveRationalSubgroup K G T i
set_option hygiene false in
local notation "mQ" => positiveRationalQuotientHaarMeasure K G T i
set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule K G hPD hG T i hi I e hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction K G hPD hG T i hi I e hc

variable (d : AdelicGroupPoints K G ≃ₜ* AdelicGL L (r + 1))
  (R : CuspidalOperatorRealization L r)
  (Φ : R.Space →ₗ[ℂ] S)

/-- The continuous representative of each vector is its arithmetic form in the
given adelic matrix coordinates. -/
def HasCuspidalMatrixClassMap : Prop :=
  ∀ f : R.Space, ∃ a : C(Q, ℂ),
    (∀ g : AdelicGroupPoints K G, a (LeftCosetSpace.mk Γ g) =
      ContinuousRationalFunctions.evaluate L (r + 1) (R.realization.toContinuous f) (d g)) ∧
    ((Φ f).val : Q → ℂ) =ᵐ[mQ] a

variable (P : Submodule ℂ S) (D : CuspidalSpectralPresentation.{u, uV} R)
  (p : Langlands.Global.FinitePlace L) {J : Type u} [Group J]
  (α : J →* AdelicGroupPoints K G) (β : J →* FiniteLocalGL L (r + 1) p)

set_option maxHeartbeats 4300000 in
/-- A local component of a cuspidal presentation embeds in the Hilbert summand,
with covariance for any group inclusion corresponding to its local matrix action. -/
def CuspidalPresentationLocalOccurrenceStatement : Prop :=
  HasCuspidalMatrixClassMap K G hPD hG T i hi I e hc L r d R Φ →
  LinearMap.range Φ ≤ P →
  (∀ g, d (α g) = AdelicGL.ofFinite L (r + 1) (FiniteAdelicGL.localInclusion L (r + 1) p (β g))) →
  ∃ j : (D.localComponent p).Space →ₗ[ℂ] S,
    j ≠ 0 ∧ Function.Injective j ∧ LinearMap.range j ≤ P ∧
    ∀ g x, j ((D.localComponent p).representation (β g) x) = π (α g) (j x)

set_option maxHeartbeats 4300000 in
theorem cuspidalPresentationLocalOccurrence :
    CuspidalPresentationLocalOccurrenceStatement K G hPD hG T i hi I e hc L r d R Φ P D p α β := by
  intro hΦ hP hpoint
  let _ := positiveRationalQuotient_borelSpace K G T i hi I e hc
  let _ := haarQuotientMeasure_isOpenPosMeasure K G T i hi I e hc
  have hinj : Function.Injective Φ := by
    intro f g hfg
    obtain ⟨a, ha, hfa⟩ := hΦ f
    obtain ⟨b, hb, hgb⟩ := hΦ g
    have hab : (a : Q → ℂ) =ᵐ[mQ] b := hfa.symm.trans (hfg.symm ▸ hgb)
    have heq : (a : Q → ℂ) = b := (a.continuous.ae_eq_iff_eq mQ b.continuous).mp hab
    apply R.realization.toContinuous_injective
    apply ContinuousRationalFunctions.toContinuousMap_injective L (r + 1)
    ext z
    obtain ⟨y, rfl⟩ := d.surjective z
    exact (ha y).symm.trans ((congrFun heq (LeftCosetSpace.mk Γ y)).trans (hb y))
  let hR := haarQuotientMeasureRightInvariant K G T i hi I e hc
  have hinv (g : J) (f : R.Space) :
      Φ (R.realization.localRepresentation p (β g) f) = π (α g) (Φ f) := by
    obtain ⟨a, ha, hfa⟩ := hΦ f
    obtain ⟨b, hb, hfb⟩ := hΦ (R.realization.localRepresentation p (β g) f)
    apply Subtype.ext
    apply Lp.ext
    change ((Φ (R.realization.localRepresentation p (β g) f)).val : Q → ℂ) =ᵐ[mQ]
      (quotientL2RightTranslate K G T i mQ hR (α g) (Φ f).val : Q → ℂ)
    filter_upwards [hfb, coeFn_quotientL2RightTranslate K G T i mQ hR (α g) (Φ f).val,
      (hR (α g)).quasiMeasurePreserving.ae_eq_comp hfa] with q hq htr htr'
    simp only [Function.comp_apply] at htr'
    rw [hq, htr, htr']
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
    rw [hb, LeftCosetSpace.rightTranslate_mk, ha, map_mul, hpoint]
    exact R.realization.evaluate_finiteRepresentation _ f _
  let j₀ := R.realization.localSubspaceInclusion p (D.localComponent p) (D.localComponent_le_full p)
  let j := Φ.comp j₀.toLinearMap
  have hj : Function.Injective j := hinj.comp
    (R.realization.localSubspaceInclusion_injective p _ (D.localComponent_le_full p))
  have hnon : (D.localComponent p).toSubmodule ≠ ⊥ := fun h =>
    D.localComponent_ne_bot p (Subrepresentation.toSubmodule_injective h)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hnon
  have hj0 : j ≠ 0 := by
    intro hz
    have hz' : j ⟨x, hx⟩ = j 0 := by simp [hz]
    exact hx0 (congrArg Subtype.val (hj hz'))
  refine ⟨j, hj0, hj, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hP ⟨j₀ x, rfl⟩
  · intro g x
    change Φ (j₀ ((D.localComponent p).representation (β g) x)) = π (α g) (Φ (j₀ x))
    rw [j₀.isIntertwining]
    exact hinv g (j₀ x)

end Matrix

section Ordinary

variable (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ)

set_option hygiene false in
local notation "G" => cyclicBaseGroup K (r + 1)
set_option hygiene false in
local notation "hG" => isConnectedReductive_generalLinear K (Fin (r + 1))

private local instance presentationOccurrenceBaseAffine : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r + 1)) (CommRingCat.of K)
private local instance presentationOccurrenceBaseSmooth : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin (r + 1)) (CommRingCat.of K)

variable (hPD : ParabolicDynamicStatement.{u})
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant]
  (R : CuspidalOperatorRealization K r)

set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule K G hPD hG T i hi I e hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction K G hPD hG T i hi I e hc

/-- The ordinary realization map identifies the arithmetic local component on the
actual finite scheme group. -/
theorem generalLinearCuspidalPresentationLocalOccurrence
    (Φ : R.Space →ₗ[ℂ] S) (P : Submodule ℂ S) (D : CuspidalSpectralPresentation.{u, uV} R)
    (v : Langlands.Global.FinitePlace K)
    (hΦ : ∀ f : R.Space, IsGeneralLinearFormClass K r T i (Φ f).val (R.realization.toContinuous f))
    (hP : LinearMap.range Φ ≤ P) :
    ∃ j : (D.localComponent v).Space →ₗ[ℂ] S,
      j ≠ 0 ∧ Function.Injective j ∧ LinearMap.range j ≤ P ∧
      ∀ (g : PlaceGroupPoints K G (.inr v)) x,
        j ((D.localComponent v).representation (localGLHomeomorph K (r + 1) (.inr v) g) x) =
          π (ofPlace K G (.inr v) g) (j x) := by
  let d := GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)
  have hclass : HasCuspidalMatrixClassMap K G hPD hG T i hi I e hc K r d R Φ := by
    intro f
    obtain ⟨a, ha, hf⟩ := hΦ f
    refine ⟨a, fun g => ?_, hf⟩
    have h := congrArg (fun b =>
      ((continuousGeneralLinearEquiv K (r + 1)).symm b).val.val g) ha
    rwa [LinearEquiv.symm_apply_apply, positiveQuotientContinuousPullback_apply] at h
  exact cuspidalPresentationLocalOccurrence K G hPD hG T i hi I e hc K r d R Φ P D v
    (ofPlace K G (.inr v)) (localGLHomeomorph K (r + 1) (.inr v)).toMonoidHom
    hclass hP (GeneralLinearGroupPoints.adelicHomeomorph_ofPlace K (r + 1) v)

end Ordinary

section Weil

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)] (r : ℕ)

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "d" => cyclicWeilAdelicHomeomorph K L r

variable [IsAffine (W).X.left] [LocallyOfFiniteType (W).X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive W)
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ W)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant]
  (R : CuspidalOperatorRealization L r)

set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule K W hPD hW T i hi I e hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction K W hPD hW T i hi I e hc

variable (Φ : R.Space →ₗ[ℂ] S) (P : Submodule ℂ S) (D : CuspidalSpectralPresentation.{u, uV} R)

omit [(Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant] in
/-- The matrix coordinate description of a continuous representative
holds for the Weil realization map. -/
theorem hasCuspidalMatrixClassMap_of_isWeilFormClass
    (hΦ : ∀ f : R.Space, IsWeilFormClass K L r T i (Φ f).val (R.realization.toContinuous f)) :
    HasCuspidalMatrixClassMap K W hPD hW T i hi I e hc L r d R Φ := by
  intro f
  obtain ⟨a, ha, hf⟩ := hΦ f
  refine ⟨a, fun g => ?_, hf⟩
  rw [cyclicWeilAdelicHomeomorph_apply]
  exact ha g

/-- At a unique extension place the arithmetic local component occurs under the
whole local Weil group, read in its completion coordinates. -/
theorem weilCuspidalPresentationLocalOccurrence_unique
    (v : Langlands.Global.FinitePlace K) (q : FinitePlacesAbove L v)
    (hq : ∀ q' : FinitePlacesAbove L v, q' = q)
    (hΦ : ∀ f : R.Space, IsWeilFormClass K L r T i (Φ f).val (R.realization.toContinuous f))
    (hP : LinearMap.range Φ ≤ P) :
    let β := (localPointsHomeomorph K L (r + 1) (.inr v)).trans
      (uniqueFiniteLocalMatrixEquiv K L (r + 1) v q hq)
    ∃ j : (D.localComponent q.1).Space →ₗ[ℂ] S,
      j ≠ 0 ∧ Function.Injective j ∧ LinearMap.range j ≤ P ∧
      ∀ (g : PlaceGroupPoints K W (.inr v)) x,
        j ((D.localComponent q.1).representation (β g) x) = π (ofPlace K W (.inr v) g) (j x) := by
  intro β
  exact cuspidalPresentationLocalOccurrence K W hPD hW T i hi I e hc L r d R Φ P D q.1
    (ofPlace K W (.inr v)) β.toMonoidHom
    (hasCuspidalMatrixClassMap_of_isWeilFormClass K L r hPD hW T i hi I e hc R Φ hΦ) hP
    (cyclicWeilAdelicHomeomorph_ofPlace_unique K L r v q hq)

/-- The representation of any single actual upper completion occurs inside the
same Weil Hilbert summand under the inclusion of that coordinate. -/
theorem weilCuspidalPresentationLocalOccurrence_coordinate
    (v : Langlands.Global.FinitePlace K) (q : FinitePlacesAbove L v)
    (hΦ : ∀ f : R.Space, IsWeilFormClass K L r T i (Φ f).val (R.realization.toContinuous f))
    (hP : LinearMap.range Φ ≤ P) :
    ∃ j : (D.localComponent q.1).Space →ₗ[ℂ] S,
      j ≠ 0 ∧ Function.Injective j ∧ LinearMap.range j ≤ P ∧
      ∀ (g : FiniteLocalGL L (r + 1) q.1) x,
        j ((D.localComponent q.1).representation g x) =
          π (ofPlace K W (.inr v) (weilFiniteCoordinateInclusion K L r v q g)) (j x) :=
  cuspidalPresentationLocalOccurrence K W hPD hW T i hi I e hc L r d R Φ P D q.1
    ((ofPlace K W (.inr v)).comp (weilFiniteCoordinateInclusion K L r v q).toMonoidHom)
    (MonoidHom.id _)
    (hasCuspidalMatrixClassMap_of_isWeilFormClass K L r hPD hW T i hi I e hc R Φ hΦ) hP
    (cyclicWeilAdelicHomeomorph_ofPlace_coordinate K L r v q)

end Weil

end Langlands.TraceFormula
