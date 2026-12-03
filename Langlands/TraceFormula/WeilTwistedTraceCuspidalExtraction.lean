import Langlands.TraceFormula.WeilFixedSummandGaloisStability
import Langlands.TraceFormula.WeilGeneralLinearCuspidalTwistPermutation
import Langlands.TraceFormula.GroupSchemeTwistedCuspidalSpectralExpansionProof
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceProof
import Langlands.Automorphic.CuspidalAdmissible.Existence
import Langlands.Automorphic.CuspidalSlicePresentation
import Langlands.Automorphic.CuspidalPresentationUniverse

/-! # A σ-stable cusp from a nonzero twisted trace on `Res_{L/K} GL_{r+1}`

See `WeilTwistedTraceCuspidalExtraction.md`.
-/

noncomputable section

universe u uW

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.BaseChange
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.Analysis (IsIrreducibleClosedSummand)

namespace Langlands.TraceFormula

local instance weilTwistedExtractionIsAffine
    (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance weilTwistedExtractionSmooth
    (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local instance weilTwistedExtractionRationalAddCommGroup
    (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance weilTwistedExtractionContinuousAddCommGroup
    (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance weilTwistedExtractionSmoothAddCommGroup
    (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance weilTwistedExtractionFormsAddCommGroup
    (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
attribute [local instance] weilLocalTensorTraceLocalSpaceAddCommGroup

set_option hygiene false in
local notation "GLᵣ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

set_option hygiene false in
local notation "Wᵣ" => weilGroup K L GLᵣ

/-- **A σ-stable cusp with nonzero local twisted traces from a nonzero twisted trace.** Let
`L/K` be a finite extension of number fields, the adele quotient of `L` being compact,
`σ ∈ Aut(L/K)`, `W = Res_{L/K} GL_{r+1}` connected reductive, `T → W` central data as in
`WeilGeneralLinearCuspidalSummandRealizationStatement`, and `ν` a Haar measure on `W(𝔸_K)`. Let
`Θ` be the automorphism of `W(𝔸_K)` induced by `σ`, preserving the positive rational subgroup
and the quotient measure, and `I_Θ` the twisting operator. Let `f` be a `ν`-integrable function
on `W(𝔸_K)` whose integrated action `R(f)` on `L²` is trace class with range in the cuspidal
space, and suppose `tr (R(f) ∘ I_Θ) ≠ 0`.

Then there are a cuspidal operator realization `R` of `GL_{r+1}` over `L` and a spectral
presentation `D` of `R` (local spaces in the free universe `uW`) such that `R` has unitary
central character and `σ`-stable class, all local components of `D` are irreducible and
admissible, and for every finite place `v` of `K` and every Haar measure `μv` on
`GL_{r+1}(K_v ⊗_K L)` the tensor product `ρv` of the local components of `D` at the places
above `v` (as in `WeilGeneralLinearCuspidalLocalTensorTraceStatement`) is admissible and has
an isomorphism `A` onto `ρv^{σv}` with `tr (ρv(fv) ∘ A) ≠ 0` whenever `f g = fv (g_v) * fw g`
for a Schwartz–Bruhat function `fv` on `GL_{r+1}(K_v ⊗_K L)` and a function `fw` invariant under
right translation by `W(K_v)`. -/
def WeilTwistedTraceCuspidalExtractionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)]
    (σ : L ≃ₐ[K] L) (r : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive Wᵣ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wᵣ)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K Wᵣ)).IsMulRightInvariant]
    (ν : Measure (AdelicGroupPoints K Wᵣ)) [ν.IsHaarMeasure],
    let S := fullAEL2CuspidalSubmodule K Wᵣ hPD hW T i hi I e hc
    let Γ := positiveRationalSubgroup K Wᵣ T i
    let mQ := positiveRationalQuotientHaarMeasure K Wᵣ T i
    let Θ : AdelicGroupPoints K Wᵣ ≃ₜ* AdelicGroupPoints K Wᵣ :=
      adelicAut K (unitGaloisAut K L GLᵣ σ)
    ∀ (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
      (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm mQ mQ)
      (f : AdelicGroupPoints K Wᵣ → ℂ) (hf : Integrable f ν),
    let Rf := haarQuotientL2IntegratedAction K Wᵣ T i hi I e hc ν f hf
    IsTraceClass Rf → (∀ φ, Rf φ ∈ S) →
    operatorTrace (Rf ∘L twistOperator Γ Θ hΘ mQ hΘμ) ≠ 0 →
    ∃ (R : CuspidalOperatorRealization L r) (D : CuspidalSpectralPresentation.{u, uW} R),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter R ∧
      R.isoClass.IsGaloisStable σ ∧
      (∀ w : Langlands.Global.FinitePlace L,
        (D.localComponent w).IsIrreducible ∧ (D.localComponent w).IsAdmissible) ∧
      ∀ (v : Langlands.Global.FinitePlace K),
      letI : ValuativeRel (v.adicCompletion K) :=
        (CompletionPadic.topologicalData v).valuativeRel
      haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
        (CompletionPadic.topologicalData v).localField
      letI : TopologicalSpace (v.adicCompletion K ⊗[K] L) :=
        moduleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
      haveI : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := ⟨rfl⟩
      haveI : IsTopologicalRing (v.adicCompletion K ⊗[K] L) :=
        IsModuleTopology.isTopologicalRing (v.adicCompletion K) _
      haveI := generalLinear_t2Space_of_finite (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] L) (r + 1)
      haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] L) (r + 1)
      haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] L) (r + 1)
      letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := borel _
      haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
      ∀ (μv : Measure (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L))) [μv.IsHaarMeasure],
      let σv : (v.adicCompletion K ⊗[K] L) ≃ₐ[v.adicCompletion K]
          (v.adicCompletion K ⊗[K] L) :=
        Algebra.TensorProduct.congr AlgEquiv.refl σ
      let gv : AdelicGroupPoints K Wᵣ → GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L) :=
        fun g => localPointsEquiv K L (r + 1) (.inr v) (atPlace K Wᵣ (.inr v) g)
      let ρv : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L))
          (⨂[ℂ] w : FinitePlacesAbove L v, (D.localComponent w.1).Space) :=
        tensorPullbackRepresentation (r + 1)
          (fun w : FinitePlacesAbove L v =>
            (Pi.evalRingHom (fun q : FinitePlacesAbove L v => q.1.adicCompletion L) w).comp
              (finiteTensorMap v).toRingHom)
          (fun w : FinitePlacesAbove L v => (D.localComponent w.1).representation)
      ∃ (hP : Langlands.IsAdmissible ρv) (A : SigmaIntertwiner σv (r + 1) ρv),
        ∀ (fv : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)))
          (fw : AdelicGroupPoints K Wᵣ → ℂ),
          (∀ g x, fw (g * ofPlace K Wᵣ (.inr v) x) = fw g) →
          (∀ g, f g = fv (gv g) * fw g) →
          twistedDistribution μv ρv hP A.toLinearMap fv ≠ 0

private theorem exists_ne_zero_of_hasSum_ne_zero {A : Type*} {f : A → ℂ} {a : ℂ}
    (hs : HasSum f a) (ha : a ≠ 0) : ∃ i, f i ≠ 0 := by
  by_contra! h
  have hz : HasSum f 0 := by
    have hf : f = fun _ => 0 := funext h
    rw [hf]
    exact hasSum_zero
  exact ha (hs.unique hz)

private theorem mem_of_rangeClosure_eq {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousConstSMul ℂ F]
    (j : E →ₗ[ℂ] F) {P : Submodule ℂ F} (h : (LinearMap.range j).topologicalClosure = P)
    (x : E) : j x ∈ P := by
  rw [← h]
  exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self j x)

private theorem mapsInto_of_fixed {A S E : Type*} (carrier : A → Set S)
    (incl : S → E) (twist : E → E) {τ : A → A} {P : A} (hP : τ P = P)
    (h : ∀ x ∈ carrier P, ∃ y ∈ carrier (τ P), incl y = twist (incl x)) :
    ∀ x ∈ carrier P, ∃ y ∈ carrier P, incl y = twist (incl x) := by
  intro x hx
  obtain ⟨y, hy, heq⟩ := h x hx
  exact ⟨y, hP ▸ hy, heq⟩

private theorem factor_ne_zero_of_trace_eq {F : Type*} (admissible : F → Prop)
    (trace : ∀ f, admissible f → ℂ) (traceClass : ∀ f, admissible f → Prop)
    {f g : F} (h : f = g) (hf : admissible f) (htc : traceClass f hf)
    (hne : trace f hf ≠ 0) {x y : ℂ}
    (hfactor : ∀ hg : admissible g, traceClass g hg → trace g hg = x * y) : x ≠ 0 := by
  subst g
  exact fun hx => hne ((hfactor hf htc).trans (mul_eq_zero_of_left hx y))

attribute [local irreducible] normOneSubgroup rationalNormOneSubgroup
  AffineWeil.corepresentableBy AffineWeil.tensorFunctor
  Global.AdelicGroupPoints.topologicalSpace haarQuotientL2IntegratedAction
  fullAEL2CuspidalIntegratedAction twistOperator operatorTrace
  fullAEL2CuspidalSubmodule fullAEL2CuspidalBoundedRightAction positiveRationalQuotientHaarMeasure
  tensorPullbackRepresentation twistedDistribution

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Proof of `WeilTwistedTraceCuspidalExtractionStatement`: a twist-fixed irreducible summand
with nonzero twisted trace occurs in the twisted spectral expansion; its cuspidal realization is
`σ`-stable with unitary central character, and the local tensor trace factorization of its
twisted trace at `v` gives the nonzero local factor. -/
theorem weilTwistedTraceCuspidalExtraction :
    WeilTwistedTraceCuspidalExtractionStatement.{u, uW} := by
  intro K _ _ L _ _ _ _ _ σ r hPD hW T i hi _ I _ e hc _ ν _ S Γ mQ Θ hΘ hΘμ f hf Rf hRf hRS
    htr
  let affineW : IsAffine (Wᵣ).X.left := by
    let : IsAffineHom (Wᵣ).X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom (Wᵣ).X.hom
  let finiteW : LocallyOfFiniteType (Wᵣ).X.hom := by
    let : Smooth (Wᵣ).X.hom := hW.smooth
    infer_instance
  let π := fullAEL2CuspidalBoundedRightAction K Wᵣ hPD hW T i hi I e hc
  let IΘ := twistOperator Γ Θ hΘ mQ hΘμ
  have hperm := weilGeneralLinearCuspidalTwistPermutation K L r hPD hW T i hi I e hc
    (unitGaloisAut K L GLᵣ σ).asIso Θ (fun _ => rfl) hΘ hΘμ
  obtain ⟨A, hAc, τ, hAirr, hAsum, hτ⟩ := hperm
  have hexp := (groupSchemeTwistedCuspidalSpectralExpansion K Wᵣ hPD hW T i hi I e hc ν f hf
    hRf hRS).2 Θ hΘ hΘμ
  have hsum := hexp.2.2
  clear hexp
  have hsum' := @hsum A hAc (fun P hP => (hAirr P hP).2.2.1) hAsum τ hτ
  let compressed (P : A) (g : AdelicGroupPoints K Wᵣ → ℂ) (hg : Integrable g ν) :
      (P : Submodule ℂ S) →L[ℂ] (P : Submodule ℂ S) :=
    let action := haarQuotientL2IntegratedAction K Wᵣ T i hi I e hc ν g hg
    let B : S →L[ℂ] S := S.orthogonalProjectionOnto ∘L (action ∘L IΘ) ∘L S.subtypeL
    (P : Submodule ℂ S).orthogonalProjectionOnto ∘L B ∘L (P : Submodule ℂ S).subtypeL
  let traceAt : {P : A // τ P = P} → ℂ := fun P =>
    operatorTrace (E := ((P.1 : A) : Submodule ℂ S)) (compressed P.1 f hf)
  have hHas : HasSum traceAt (operatorTrace (Rf ∘L IΘ)) := by
    with_reducible_and_instances exact hsum'.2.2
  have hNonzero := @exists_ne_zero_of_hasSum_ne_zero _ traceAt
    (operatorTrace (Rf ∘L IΘ)) hHas htr
  obtain ⟨Pfix, hP0⟩ := hNonzero
  let P := Pfix.1
  have hPτ : τ P = P := Pfix.2
  have hPirr : IsIrreducibleClosedSummand π (P : Submodule ℂ S) := hAirr P.1 P.2
  have hreal := weilGeneralLinearCuspidalSummandRealization K L r hPD hW T i hi I e hc
    (P : Submodule ℂ S) hPirr
  obtain ⟨R, Ψ, hForms, hRange⟩ := hreal
  let : AddCommGroup R.Space := Submodule.addCommGroup _
  let : AddCommGroup S := Submodule.addCommGroup S
  have hΨP : ∀ x : R.Space, Ψ x ∈ (P : Submodule ℂ S) :=
    mem_of_rangeClosure_eq (E := R.Space) (F := S) (P := (P : Submodule ℂ S)) Ψ hRange
  have hTwist := mapsInto_of_fixed (fun Q : A => ((Q : Submodule ℂ S) : Set S))
    (fun x : S => (x : Lp ℂ 2 mQ)) IΘ hPτ (hτ P)
  have hUnit := weilCuspidalRealization_hasUnitaryCentralCharacter K L r hPD hW T i hi I e hc
    R Ψ hForms
  have hStable := weilFixedSummandGaloisStable K L r hPD hW T i hi I e hc σ hΘ hΘμ
    (P : Submodule ℂ S) hPirr hTwist R Ψ hForms hΨP
  have hslice := cuspidalIrreducibleAdmissibleFiniteSliceExistence L r R
  obtain ⟨Asl, hI, hA⟩ := hslice
  have hpres := R.exists_presentation_of_finiteSlice Asl hI hA
  obtain ⟨D₀, hD₀⟩ := hpres
  have hsmall := CuspidalSpectralPresentation.exists_small.{u, u, uW} D₀ hD₀
  obtain ⟨D, hD⟩ := hsmall
  refine ⟨R, D, hUnit, hStable, hD, ?_⟩
  intro v μv _ σv gv ρv
  have hloc := weilGeneralLinearCuspidalLocalTensorTrace K L σ r hPD hW T i hi
    I e hc ν (P : Submodule ℂ S) hPirr.1 hPirr.2.2.1 hPirr.2.2.2 R Ψ hForms hRange v μv D
    (fun w => hD w.1)
  obtain ⟨hPadm, hloc⟩ := hloc
  have hpart2 := hloc.2 hΘ hΘμ hTwist
  obtain ⟨Aρ, C, hC⟩ := hpart2
  refine ⟨hPadm, Aρ, ?_⟩
  intro fv fw hfw hfeq
  have hfactor := hC fv fw hfw
  with_reducible_and_instances
    exact @factor_ne_zero_of_trace_eq (AdelicGroupPoints K Wᵣ → ℂ) (fun g => Integrable g ν)
      (fun g hg => operatorTrace (E := (P : Submodule ℂ S)) (compressed P g hg))
      (fun g hg => IsTraceClass (E := (P : Submodule ℂ S)) (compressed P g hg))
      f (fun g => fv (gv g) * fw g) (funext hfeq) hf (hsum'.1 P) hP0 _ (C fw) hfactor

end Langlands.TraceFormula
