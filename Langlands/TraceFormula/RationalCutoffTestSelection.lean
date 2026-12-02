import Langlands.TraceFormula.RationalSplitCutoffNeighborhoods
import Langlands.TraceFormula.RationalSplitAdelicCutoff
import Langlands.TraceFormula.SplitAveragedOrbitBounds
import Langlands.TraceFormula.AdelicSmoothingTensorSupport

/-! # Selection of cutoff tests for rational adelic tensor families -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexOrder

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.HarmonicAnalysis Langlands.Hecke.TestFunction AdelicGroupAutomorphism

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 450000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (Langlands.GeneralLinear n R) := borel _
private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (Langlands.GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (m n : ℕ) (place : FinitePlace K)

local notation "G" => cyclicBaseGroup K n
local notation "W" => cyclicWeilGroup K L n
local notation "AG" => AdelicGroupPoints K G
local notation "AW" => AdelicGroupPoints K W
local notation "HG" => normOneSubgroup K G
local notation "HW" => normOneSubgroup K W
local notation "RG" => rationalNormOneSubgroup K G
local notation "RW" => rationalNormOneSubgroup K W
local notation "Gf" => FiniteAdelicGroupPoints K G
local notation "Wf" => FiniteAdelicGroupPoints K W
local notation "A" => fun v : FinitePlace K => FiniteCompletion K v
local notation "B" => fun v : FinitePlace K => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "GLA" => fun v : FinitePlace K => Langlands.GeneralLinear n (A v)
local notation "GLB" => fun v : FinitePlace K => Langlands.GeneralLinear n (B v)
local notation "EG" => fun v => localGLHomeomorph K n (Sum.inr v)
local notation "EW" => fun v => localPointsHomeomorph K L n (Sum.inr v)
local notation "UG" => glIntegralFamily K n
local notation "UW" => localIntegralFamily K L n

private local instance (v : FinitePlace K) : Algebra (A v) (B v) :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : DecidableEq (FinitePlace K) := Classical.decEq _
private local instance : DecidableEq (Place K) := Classical.decEq _

private theorem tsupport_comp_subset {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → ℂ) {e : X → Y} (he : Continuous e) :
    tsupport (f ∘ e) ⊆ e ⁻¹' tsupport f :=
  closure_minimal (fun _ hx => subset_tsupport _ hx) ((isClosed_tsupport f).preimage he)

/-- Two prescribed families of finite factors away from the split cutoff
place and compact archimedean bounds give a common cutoff pair. The shifted
ordinary factor matches the actual upper factor and is positive at the
rational norm. Both variants isolate the selected rational classes. -/
def RationalCutoffTestSelectionStatement : Prop :=
  have := ‹NumberField L›;
  GeneralLinearWeilAdelicTwistStatement.{u} →
  ∀ (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ (m + 1) →
    ∀ (split : B place ≃ₐ[A place] (Fin (m + 1) → A place)),
      (∀ x, split (localGalois K L σ (.inr place) x) = splitCyclicShift (A place) (m + 1) (split x)) →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of K)))
      (iG : T.toGrp ⟶ G) (_hiG : Function.Injective (characterRestrict iG))
      [(characterRestrict iG).range.FiniteIndex] (_hcG : IsCentral iG)
      (iW : T.toGrp ⟶ W) (_hiW : Function.Injective (characterRestrict iW))
      [(characterRestrict iW).range.FiniteIndex]
      (I : Type u) [Fintype I] (_iso : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
      (s : Finset (FinitePlace K)), place ∈ s →
      IsClopen (finiteTensorTail K G s (fun v => UG (.inr v)) : Set Gf) →
      IsClopen (finiteTensorTail K W s (fun v => UW (.inr v)) : Set Wf) →
      IsCompact {x : Gf | ∀ v, finiteTensorProjection K G v x ∈ UG (.inr v)} →
      IsCompact {x : Wf | ∀ v, finiteTensorProjection K W v x ∈ UW (.inr v)} →
    ∀ (IG : Set (InfiniteAdelicGroupPoints K G)) (IW : Set (InfiniteAdelicGroupPoints K W)),
      IsCompact IG → IsCompact IW →
    ∀ (fG : Bool → ∀ v, SchwartzBruhat (GLA v)) (fW : Bool → ∀ v, SchwartzBruhat (GLB v)),
    ∀ (delta : Langlands.GeneralLinear n L) (gamma : Langlands.GeneralLinear n K),
      IsNormAssociated σ (m + 1) delta gamma → IsRegularSemisimple gamma →
    let gammaLocal := Matrix.GeneralLinearGroup.map (algebraMap K (A place)) gamma
    IsRegularElliptic gammaLocal →
    ∀ (ρF : Measure (GLA place)) [ρF.IsHaarMeasure]
      (ρE : Measure (Langlands.GeneralLinear n (Fin (m + 1) → A place))) [ρE.IsHaarMeasure],
    IsSplitProductHaar ρF ρE →
    let ρB := finiteSplitHaar K L place m n split ρE
    let S : Finset (Place K) := Finset.univ.disjSum s
    let θ := normOneAut K (unitGaloisAut K L G σ)
    let Q := rationalNormOne K G ((GeneralLinearGroupPoints.rationalEquiv K n).symm gamma)
    let D := rationalNormOne K W ((rationalWeilGLEquiv K L n).symm delta)
    ∃ (a : GLA place)
      (cutF : SchwartzBruhat (GLA place)) (cutE : SchwartzBruhat (GLB place)),
      let shifted := conjugateOrdinaryTest a cutF
      ρB.IsHaarMeasure ∧
      AreConcordant (F := A place) (localGalois K L σ (.inr place)) (m + 1) ρF ρB cutE shifted ∧
      (∀ x, 0 ≤ shifted x) ∧ 0 < shifted gammaLocal ∧
      (∀ x ∈ tsupport (shifted : GLA place → ℂ), IsRegularElliptic x) ∧
      (∀ x ∈ tsupport (cutE : GLB place → ℂ),
        IsRegularElliptic (List.ofFn (splitGLCoordinates (A place) n (m + 1)
          (localSplitGLHomeomorph K L place m n split x))).prod) ∧
      (∀ (j : Bool) (ρ : Measure (intrinsicSubgroup K T)) (f : AG → ℂ)
        (loc : (i : Place K) → PlaceGroupPoints K G i → ℂ),
        IsAdelicFactorization K S loc UG f →
        (∀ v ∈ s, loc (.inr v) = (Function.update (fG j) place cutF v : GLA v → ℂ) ∘ EG v) →
        (∀ x ∈ Function.support f, infinite K G x ∈ IG) →
        let z := finitePlacePointInclusion K G place ((EG place).symm a)
        ∀ q : RG,
          (∃ x : HG, normOnePositiveAverage K G T iG ρ (fun y => f (z * y * z⁻¹))
            (x⁻¹ * q.val * x) ≠ 0) → IsTwistedConjugate RG (MonoidHom.id HG) q.val Q) ∧
      (∀ (j : Bool) (ρ : Measure (intrinsicSubgroup K T)) (f : AW → ℂ)
        (loc : (i : Place K) → PlaceGroupPoints K W i → ℂ),
        IsAdelicFactorization K S loc UW f →
        (∀ v ∈ s, loc (.inr v) = (Function.update (fW j) place cutE v : GLB v → ℂ) ∘ EW v) →
        (∀ x ∈ Function.support f, infinite K W x ∈ IW) →
        ∀ q : RW,
          (∃ x : HW, normOnePositiveAverage K W T iW ρ f (x⁻¹ * q.val * θ x) ≠ 0) →
          IsTwistedConjugate RW θ q.val D)

theorem rationalCutoffTestSelection : RationalCutoffTestSelectionStatement K L m n place := by
  intro hAdelic σ hCyc split hShift T iG hiG _ hcG iW hiW _ I _ iso
    s hPlace hTailG hTailW hIntG hIntW IG IW hIG hIW fG fW delta gamma hAssoc hReg gammaLocal hEll
    ρF _ ρE _ hProduct ρB S θ Q D
  let deltaLocal := Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L (.inr place)).toRingHom delta
  have hLocalAssoc : IsNormAssociated (localGalois K L σ (.inr place)) (m + 1) deltaLocal gammaLocal :=
    localize_normAssociated K L σ (m + 1) n (.inr place) delta gamma hAssoc
  obtain ⟨a, upper, lower, hConj, hUc, hUo, hTuple, hUEll, hVc, hVo, hProd, hVEll⟩ :=
    rationalSplitCutoffNeighborhoods K L place m n σ split hShift deltaLocal gammaLocal hLocalAssoc hEll
  let offG (v : FinitePlace K) := (EG v) ⁻¹'
    (Function.support (fG false v : GLA v → ℂ) ∪ Function.support (fG true v : GLA v → ℂ))
  let offW (v : FinitePlace K) := (EW v) ⁻¹'
    (Function.support (fW false v : GLB v → ℂ) ∪ Function.support (fW true v : GLB v → ℂ))
  have hOffG (v : FinitePlace K) :
      IsCompact (offG v) ∧ IsClopen (offG v) :=
    ⟨(EG v).toHomeomorph.isCompact_preimage.mpr ((isCompact_support _).union (isCompact_support _)),
      ((isClopen_support _).union (isClopen_support _)).preimage (EG v).continuous⟩
  have hOffW (v : FinitePlace K) :
      IsCompact (offW v) ∧ IsClopen (offW v) :=
    ⟨(EW v).toHomeomorph.isCompact_preimage.mpr ((isCompact_support _).union (isCompact_support _)),
      ((isClopen_support _).union (isClopen_support _)).preimage (EW v).continuous⟩
  obtain ⟨w, CG, CW, hCG, hCW, hCGell, hCWell, hAvgG, hAvgW⟩ :=
    splitAveragedOrbitBounds K L m n place σ split hShift T iG hiG iW hiW I iso s hPlace
      hTailG hTailW hIntG hIntW IG IW hIG hIW offG offW
      (fun v _ _ => hOffG v) (fun v _ _ => hOffW v) lower upper hVc hVo hUc hUo hVEll hUEll
  obtain ⟨cutE, cutF, hρB, hMatch, _, hEBox, hFBox, hShiftEll, hNN, hPos, hIsoG, hIsoW⟩ :=
    rationalSplitAdelicCutoff K L m n place hAdelic σ hCyc split hShift w CG CW hCG hCW hCGell hCWell
      delta gamma hAssoc hReg a upper lower hConj hUo.isOpen hTuple hVo.isOpen hProd hVEll ρF ρE hProduct
  refine ⟨a, cutF, cutE, hρB, hMatch, hNN, hPos, hShiftEll, fun x hx => hUEll _ (hEBox hx), ?_, ?_⟩
  · intro j ρ f loc hFact hLocal hInf z q hOrbit
    have hBounds := hFact.support_subset_of_finiteBounds K G IG
      (Function.update offG place ((EG place) ⁻¹' lower)) hInf
    have hSupp : Function.support (normOnePositiveAverage K G T iG ρ f) ⊆ CG := by
      apply hAvgG ρ f
      apply hBounds
      intro v hv
      rw [hLocal v hv]
      by_cases heq : v = place
      · subst v
        simp only [Function.update_self]
        exact (tsupport_comp_subset cutF (EG place).continuous).trans (Set.preimage_mono hFBox)
      · simp only [Function.update_of_ne heq]
        apply (tsupport_comp_subset (fG j v) (EG v).continuous).trans
        rw [tsupport_eq_support]
        cases j
        · exact Set.preimage_mono Set.subset_union_left
        · exact Set.preimage_mono Set.subset_union_right
    refine hIsoG _ hSupp ?_ q ?_
    · intro x hx
      have hValue := hFact.positiveAverage_local_ne_zero K G
        (Finset.inr_mem_disjSum.mpr hPlace) T iG ⟨I, inferInstance, ⟨iso⟩⟩ ρ hx
      rw [hLocal place hPlace, Function.update_self, Function.comp_apply] at hValue
      exact hValue
    · exact (exists_normOnePositiveAverage_conj_finitePlace_ne_zero_iff K G T iG hiG I iso hcG place
        ((EG place).symm a) ρ f q.val).mp hOrbit
  · intro j ρ f loc hFact hLocal hInf q hOrbit
    let κ := (EW place).trans
      ((localSplitGLHomeomorph K L place m n split).trans (splitGLCoordinates (A place) n (m + 1)))
    have hBounds := hFact.support_subset_of_finiteBounds K W IW
      (Function.update offW place (κ ⁻¹' upper)) hInf
    have hSupp : Function.support (normOnePositiveAverage K W T iW ρ f) ⊆ CW := by
      apply hAvgW ρ f
      apply hBounds
      intro v hv
      rw [hLocal v hv]
      by_cases heq : v = place
      · subst v
        simp only [Function.update_self]
        exact (tsupport_comp_subset cutE (EW place).continuous).trans (Set.preimage_mono hEBox)
      · simp only [Function.update_of_ne heq]
        apply (tsupport_comp_subset (fW j v) (EW v).continuous).trans
        rw [tsupport_eq_support]
        cases j
        · exact Set.preimage_mono Set.subset_union_left
        · exact Set.preimage_mono Set.subset_union_right
    refine hIsoW _ hSupp ?_ q hOrbit
    intro x hx
    have hValue := hFact.positiveAverage_local_ne_zero K W
      (Finset.inr_mem_disjSum.mpr hPlace) T iW ⟨I, inferInstance, ⟨iso⟩⟩ ρ hx
    rw [hLocal place hPlace, Function.update_self, Function.comp_apply] at hValue
    exact hValue

end Langlands.TraceFormula
