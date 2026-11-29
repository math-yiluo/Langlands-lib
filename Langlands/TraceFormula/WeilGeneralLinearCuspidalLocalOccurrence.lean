import Langlands.TraceFormula.WeilGeneralLinearAdelicLocalCoordinates
import Langlands.TraceFormula.WeilGeneralLinearCuspidalTensorOccurrence
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement
import Langlands.Automorphic.DeterminantMultipleSpectrum
import Langlands.Representation.CuspidalSupport.CuspidalTensorAssociationProof

/-! # Occurrence of the local Weil tensor in the cuspidal `L²` summand -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula

local instance (F : Type u) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance (F : Type u) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) := Submodule.addCommGroup _
local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.StableAutomorphicFunctions F n) := Submodule.addCommGroup _
attribute [local instance] weilLocalTensorTraceLocalSpaceAddCommGroup

set_option hygiene false in
local notation "GLᵣ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

set_option hygiene false in
local notation "Wᵣ" => weilGroup K L GLᵣ

section

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)] (r : ℕ)
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive Wᵣ)
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wᵣ)
  (hi : Function.Injective (characterRestrict i))
  [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I]
  (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup K Wᵣ)).IsMulRightInvariant]

local notation "S" => fullAEL2CuspidalSubmodule K Wᵣ hPD hG T i hi I e hc
local notation "πc" => fullAEL2CuspidalBoundedRightAction K Wᵣ hPD hG T i hi I e hc
local notation "μQ" => positiveRationalQuotientHaarMeasure K Wᵣ T i
local notation "Q" => PositiveRationalQuotient K Wᵣ T i
local notation "Γ" => positiveRationalSubgroup K Wᵣ T i
local notation "Φ" => weilGeneralLinearAdelicMap K L (r + 1)
local notation "ev" => Langlands.Automorphic.ContinuousRationalFunctions.evaluate L (r + 1)

variable (R : CuspidalOperatorRealization L r)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem weilFormL2_injective
    (Ψ : R.Space →ₗ[ℂ] S) (hΨ : ∀ f : R.Space, IsWeilFormClass K L r T i (Ψ f).val
      (R.realization.toContinuous f)) : Function.Injective Ψ := by
  let : Measure.IsOpenPosMeasure μQ := haarQuotientMeasure_isOpenPosMeasure K Wᵣ T i hi I e hc
  intro x y hxy
  obtain ⟨f, hf, hfx⟩ := hΨ x
  obtain ⟨g, hg, hgy⟩ := hΨ y
  rw [hxy] at hfx
  have hfg : f = g := ContinuousMap.coe_injective
    (Measure.eq_of_ae_eq (hfx.symm.trans hgy) f.continuous g.continuous)
  apply R.realization.toContinuous_injective
  apply Langlands.Automorphic.ContinuousRationalFunctions.toContinuousMap_injective L (r + 1)
  apply ContinuousMap.ext
  intro a
  obtain ⟨b, rfl⟩ := weilGeneralLinearAdelicMap_surjective K L (r + 1) a
  rw [hfg] at hf
  exact (hf b).symm.trans (hg b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem weilFormL2_finiteTranslate
    (Ψ : R.Space →ₗ[ℂ] S) (hΨ : ∀ f : R.Space, IsWeilFormClass K L r T i (Ψ f).val
      (R.realization.toContinuous f)) (a : AdelicGroupPoints K Wᵣ)
    (d : FiniteAdelicGL L (r + 1)) (hd : AdelicGL.ofFinite L (r + 1) d = Φ a) (x : R.Space) :
    Ψ (R.realization.finiteRepresentation d x) = πc a (Ψ x) := by
  let hInv := haarQuotientMeasureRightInvariant K Wᵣ T i hi I e hc
  obtain ⟨f, hf, hfx⟩ := hΨ x
  obtain ⟨g, hg, hgd⟩ := hΨ (R.realization.finiteRepresentation d x)
  have htrans : (g : Q → ℂ) = fun q => f (LeftCosetSpace.rightTranslate Γ a q) := by
    let mk : AdelicGroupPoints K Wᵣ → Q := LeftCosetSpace.mk Γ
    let tr : Q → Q := LeftCosetSpace.rightTranslate Γ a
    have hq (b : AdelicGroupPoints K Wᵣ) : g (mk b) = f (tr (mk b)) := by
      have hmk : tr (mk b) = mk (b * a) := LeftCosetSpace.rightTranslate_mk Γ a b
      rw [hmk]
      change g (LeftCosetSpace.mk Γ b) = f (LeftCosetSpace.mk Γ (b * a))
      rw [hg b, hf (b * a),
        R.realization.toContinuous_finiteRepresentation,
        Langlands.Automorphic.ContinuousRationalFunctions.evaluate_rightAction, hd]
      change ev (R.realization.toContinuous x) (Φ b * Φ a) =
        ev (R.realization.toContinuous x) (Φ (b * a))
      rw [(Φ).map_mul b a]
    exact (LeftCosetSpace.mk_surjective Γ).injective_comp_right (funext hq)
  let X : Lp ℂ 2 μQ := (Ψ x).val
  let Y : Lp ℂ 2 μQ := (Ψ (R.realization.finiteRepresentation d x)).val
  apply Subtype.ext
  change Y = quotientL2RightTranslate K Wᵣ T i μQ hInv a X
  apply Lp.ext
  filter_upwards [hgd, coeFn_quotientL2RightTranslate K Wᵣ T i μQ hInv a X,
    (hInv a).quasiMeasurePreserving.ae_eq_comp hfx] with q h1 h2 h3
  exact h1.trans ((congrFun htrans q).trans (h3.symm.trans h2.symm))

/-- Finite adelic translation corresponding to an insertion of an actual lower local point. -/
private def upperLocalInsertion (v : Langlands.Global.FinitePlace K)
    (y : PlaceGroupPoints K Wᵣ (.inr v)) : FiniteAdelicGL L (r + 1) :=
  AdelicGL.finite L (r + 1) (Φ (ofPlace K Wᵣ (.inr v) y))

variable {R}

private abbrev UpperTensor (v : Langlands.Global.FinitePlace K)
    (D : CuspidalSpectralPresentation.{u, uV} R) :=
  ⨂[ℂ] w : FinitePlacesAbove L v, (D.localComponent w.1).Space

/-- The upper local tensor pulled back to the actual lower local point group. -/
private def upperTensorAction (v : Langlands.Global.FinitePlace K)
    (D : CuspidalSpectralPresentation.{u, uV} R) :
    Representation ℂ (PlaceGroupPoints K Wᵣ (.inr v)) (UpperTensor K L r v D) :=
  (tensorPullbackRepresentation (r + 1)
    (fun w : FinitePlacesAbove L v =>
      (Pi.evalRingHom (fun q : FinitePlacesAbove L v => q.1.adicCompletion L) w).comp
        (finiteTensorMap v).toRingHom)
    (fun w : FinitePlacesAbove L v => (D.localComponent w.1).representation)).comp
      (localPointsEquiv K L (r + 1) (.inr v)).toMonoidHom

private theorem restrictOccurrence {G M U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (d : G → M) (a : G → U →ₗ[ℂ] U) (b : M → U →ₗ[ℂ] U) (c : M → V →ₗ[ℂ] V)
    (allowed : M → Prop) (hd : ∀ g, allowed (d g)) (hab : ∀ g, a g = b (d g))
    (h : ∃ f : U →ₗ[ℂ] V, Function.Injective f ∧
      ∀ m, allowed m → ∀ x, f (b m x) = c m (f x)) :
    ∃ f : U →ₗ[ℂ] V, Function.Injective f ∧ ∀ g x, f (a g x) = c (d g) (f x) := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨f, hf, fun g x => (congrArg (fun a₀ : U →ₗ[ℂ] U => f (a₀ x)) (hab g)).trans
    (he (d g) (hd g) x)⟩

private def upperSupport (v : Langlands.Global.FinitePlace K) (m : FiniteAdelicGL L (r + 1)) : Prop :=
  ∀ w, (∀ q : FinitePlacesAbove L v, q.1 ≠ w) → FiniteAdelicGL.localProjection L (r + 1) w m = 1

private def upperFiniteAction (v : Langlands.Global.FinitePlace K)
    (D : CuspidalSpectralPresentation.{u, uV} R) (m : FiniteAdelicGL L (r + 1)) :
    UpperTensor K L r v D →ₗ[ℂ] UpperTensor K L r v D :=
  PiTensorProduct.map (fun w : FinitePlacesAbove L v =>
    (D.localComponent w.1).representation
      (FiniteAdelicGL.localProjection L (r + 1) w.1 m))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
omit [FiniteDimensional K L] [(Measure.haar : Measure (normOneSubgroup K Wᵣ)).IsMulRightInvariant] in
private theorem upperTensor_occurs_supported (v : Langlands.Global.FinitePlace K)
    (D : CuspidalSpectralPresentation.{u, uV} R) :
    ∃ f : UpperTensor K L r v D →ₗ[ℂ] R.Space, Function.Injective f ∧
      ∀ m, upperSupport K L r v m → ∀ x,
        f (upperFiniteAction K L r v D m x) = R.realization.finiteRepresentation m (f x) :=
  cuspidalFiniteTensorOccurrence (F := L) (r := r) R D (fun w : FinitePlacesAbove L v => w.1)
    Subtype.val_injective

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
omit [CompactSpace (AdeleQuotient L)]
  [(Measure.haar : Measure (normOneSubgroup K Wᵣ)).IsMulRightInvariant] in
private theorem upperLocalInsertion_support (v : Langlands.Global.FinitePlace K)
    (y : PlaceGroupPoints K Wᵣ (.inr v)) : upperSupport K L r v (upperLocalInsertion K L r v y) := by
  intro w hw
  exact weilGeneralLinearAdelicMap_ofPlace_finite_of_ne K L (r + 1) v w (fun hv => by
    have h := liesOver_under (K := K) (L := L) w
    rw [hv] at h
    exact hw ⟨w, h⟩ rfl) y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
omit [(Measure.haar : Measure (normOneSubgroup K Wᵣ)).IsMulRightInvariant] in
private theorem upperTensorAction_eq_finiteAction (v : Langlands.Global.FinitePlace K)
    (D : CuspidalSpectralPresentation.{u, uV} R) (y : PlaceGroupPoints K Wᵣ (.inr v)) :
    upperTensorAction K L r v D y = upperFiniteAction K L r v D (upperLocalInsertion K L r v y) := by
  let d := upperLocalInsertion K L r v y
  have hpart (w : FinitePlacesAbove L v) :
      FiniteAdelicGL.localProjection L (r + 1) w.1 d = Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove L v => q.1.adicCompletion L) w).comp
          (finiteTensorMap v).toRingHom)
        (localPointsEquiv K L (r + 1) (.inr v) y) := by
    change FiniteAdelicGL.localProjection L (r + 1) w.1 (AdelicGL.finite L (r + 1)
      (Φ (ofPlace K Wᵣ (.inr v) y))) = _
    rw [weilGeneralLinearAdelicMap_finite K L (r + 1) v w, atPlace_ofPlace_same]
  let B (w : FinitePlacesAbove L v) := (D.localComponent w.1).Space
  let a₁ (w : FinitePlacesAbove L v) : B w →ₗ[ℂ] B w :=
    (D.localComponent w.1).representation (Matrix.GeneralLinearGroup.map
      ((Pi.evalRingHom (fun q : FinitePlacesAbove L v => q.1.adicCompletion L) w).comp
        (finiteTensorMap v).toRingHom) (localPointsEquiv K L (r + 1) (.inr v) y))
  let a₂ (w : FinitePlacesAbove L v) : B w →ₗ[ℂ] B w :=
    (D.localComponent w.1).representation
      (FiniteAdelicGL.localProjection L (r + 1) w.1 d)
  have ha : a₁ = a₂ := funext fun w =>
    congrArg (fun z => (D.localComponent w.1).representation z) (hpart w).symm
  change PiTensorProduct.map a₁ = PiTensorProduct.map a₂
  exact congrArg PiTensorProduct.map ha

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
omit [(Measure.haar : Measure (normOneSubgroup K Wᵣ)).IsMulRightInvariant] in
private theorem upperTensor_occurs (v : Langlands.Global.FinitePlace K)
    (D : CuspidalSpectralPresentation.{u, uV} R) :
    ∃ f : UpperTensor K L r v D →ₗ[ℂ] R.Space, Function.Injective f ∧
      ∀ (y : PlaceGroupPoints K Wᵣ (.inr v)) (x : UpperTensor K L r v D),
        f (upperTensorAction K L r v D y x) =
          R.realization.finiteRepresentation (upperLocalInsertion K L r v y) (f x) :=
  @restrictOccurrence (PlaceGroupPoints K Wᵣ (.inr v)) (FiniteAdelicGL L (r + 1))
    (UpperTensor K L r v D) R.Space _ _ _ _ (upperLocalInsertion K L r v)
    (fun y => upperTensorAction K L r v D y) (upperFiniteAction K L r v D)
    (fun m => R.realization.finiteRepresentation m) (upperSupport K L r v)
    (upperLocalInsertion_support K L r v) (upperTensorAction_eq_finiteAction K L r v D)
    (upperTensor_occurs_supported K L r v D)

set_option synthInstance.maxHeartbeats 400000 in
omit [FiniteDimensional K L] [(Measure.haar : Measure (normOneSubgroup K Wᵣ)).IsMulRightInvariant] in
private theorem upperTensor_nontrivial (v : Langlands.Global.FinitePlace K)
    (D : CuspidalSpectralPresentation.{u, uV} R) : Nontrivial (UpperTensor K L r v D) := by
  let B (w : FinitePlacesAbove L v) : Type u := (D.localComponent w.1).Space
  let addB (w : FinitePlacesAbove L v) : AddCommGroup (B w) :=
    weilLocalTensorTraceLocalSpaceAddCommGroup (D.localComponent w.1)
  let modB (w : FinitePlacesAbove L v) : Module ℂ (B w) := inferInstanceAs (Module ℂ
    (D.localComponent w.1).Space)
  have hB (w : FinitePlacesAbove L v) : Nontrivial (B w) :=
    Submodule.nontrivial_iff_ne_bot.mpr fun h =>
      D.localComponent_ne_bot w.1 (Subrepresentation.toSubmodule_injective h)
  obtain ⟨x, hx⟩ := @CuspidalSupport.exists_tprod_ne_zero ℂ _ (FinitePlacesAbove L v) _ B addB modB hB
  exact ⟨⟨PiTensorProduct.tprod ℂ x, 0, hx⟩⟩

private theorem composeOccurrence {G U V H : Type*}
    [AddCommGroup U] [Module ℂ U] [Nontrivial U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H]
    (a : G → U →ₗ[ℂ] U) (b : G → V →ₗ[ℂ] V) (c : G → H → H)
    (Ψ : V →ₗ[ℂ] H) (hΨ : Function.Injective Ψ)
    (P : Submodule ℂ H) (hP : LinearMap.range Ψ ≤ P)
    (hbc : ∀ g x, Ψ (b g x) = c g (Ψ x))
    (hab : ∃ f : U →ₗ[ℂ] V, Function.Injective f ∧ ∀ g x, f (a g x) = b g (f x)) :
    ∃ j : U →ₗ[ℂ] H, j ≠ 0 ∧ Function.Injective j ∧ LinearMap.range j ≤ P ∧
      ∀ g x, j (a g x) = c g (j x) := by
  obtain ⟨f, hf, hab⟩ := hab
  have hinj := hΨ.comp hf
  refine ⟨Ψ.comp f, ?_, hinj, (LinearMap.range_comp_le_range f Ψ).trans hP,
    fun g x => (congrArg Ψ (hab g x)).trans (hbc g (f x))⟩
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  exact hx (hinj (show (Ψ.comp f) x = (Ψ.comp f) 0 by rw [h, LinearMap.zero_apply, LinearMap.zero_apply]))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- The actual upper tensor embeds in the given cuspidal summand as a module for the lower
local group. No trace-factorization hypothesis is used. -/
theorem weilCuspidalLocalTensorOccurrence
    (Ψ : R.Space →ₗ[ℂ] S) (hΨ : ∀ f : R.Space, IsWeilFormClass K L r T i (Ψ f).val
      (R.realization.toContinuous f)) (P : Submodule ℂ S)
    (hP : (LinearMap.range Ψ).topologicalClosure = P)
    (v : Langlands.Global.FinitePlace K) (D : CuspidalSpectralPresentation.{u, uV} R)
    (τ : Representation ℂ (PlaceGroupPoints K Wᵣ (.inr v))
      (⨂[ℂ] w : FinitePlacesAbove L v, (D.localComponent w.1).Space))
    (hτ : τ = (tensorPullbackRepresentation (r + 1)
      (fun w : FinitePlacesAbove L v =>
        (Pi.evalRingHom (fun q : FinitePlacesAbove L v => q.1.adicCompletion L) w).comp
          (finiteTensorMap v).toRingHom)
      (fun w : FinitePlacesAbove L v => (D.localComponent w.1).representation)).comp
        (localPointsEquiv K L (r + 1) (.inr v)).toMonoidHom) :
    ∃ j : (⨂[ℂ] w : FinitePlacesAbove L v, (D.localComponent w.1).Space) →ₗ[ℂ] S,
      j ≠ 0 ∧ Function.Injective j ∧ LinearMap.range j ≤ P ∧
      ∀ (y : PlaceGroupPoints K Wᵣ (.inr v)) x,
        j (τ y x) = πc (ofPlace K Wᵣ (.inr v) y) (j x) := by
  subst hτ
  let c (y : PlaceGroupPoints K Wᵣ (.inr v)) (x : S) := πc (ofPlace K Wᵣ (.inr v) y) x
  have hInj := weilFormL2_injective K L r hPD hG T i hi I e hc R Ψ hΨ
  have hRange : LinearMap.range Ψ ≤ P := hP ▸ Submodule.le_topologicalClosure (LinearMap.range Ψ)
  refine @composeOccurrence (PlaceGroupPoints K Wᵣ (.inr v)) (UpperTensor K L r v D) R.Space S
    _ _ (upperTensor_nontrivial K L r v D) _ _ _ _ (upperTensorAction K L r v D)
    (fun y => R.realization.finiteRepresentation (upperLocalInsertion K L r v y))
    c Ψ hInj P hRange ?_ (upperTensor_occurs K L r v D)
  intro y x
  exact weilFormL2_finiteTranslate K L r hPD hG T i hi I e hc R Ψ hΨ
    (ofPlace K Wᵣ (.inr v) y) (upperLocalInsertion K L r v y)
    (weilGeneralLinearAdelicMap_ofPlace_ofFinite K L (r + 1) v y) x

end

end Langlands.TraceFormula
