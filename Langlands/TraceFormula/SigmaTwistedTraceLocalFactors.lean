import Langlands.BaseChange.SplitSupercuspidalSelection
import Langlands.BaseChange.TwistedEllipticNonvanishingTransport
import Langlands.BaseChange.SplitPlaceCoordinates
import Langlands.BaseChange.SplitPlaceSupercuspidalComponent
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.TwistedTraceOrbitalNonvanishingReduction
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement
import Langlands.TraceFormula.CyclicLocalTestSelection
import Langlands.TraceFormula.CyclicAdelicTestTensor
import Langlands.TraceFormula.SplitUpperPlaceTests
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-! # Local test factors for the σ-twisted globalization

See `SigmaTwistedTraceLocalFactors.md`.
-/

noncomputable section

universe u v v' uW

open MeasureTheory
open scoped TensorProduct
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.HarmonicAnalysis Langlands.BaseChange
open Langlands.JacquetLanglands Langlands.QuotientIntegration

namespace Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] weilLocalTensorTraceLocalSpaceAddCommGroup

section Singleton

variable {B : Type*} [CommRing B] {J : Type*} [Subsingleton J] (j : J) {C : J → Type*}
  [∀ i, CommRing (C i)] (n : ℕ) (h : ∀ i, B →+* C i) {V : J → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i, Representation ℂ (GeneralLinear n (C i)) (V i))

/-- Over an index type with at most one element, the tensor product of pulled-back
representations is the pullback of the factor at the given index. -/
def singletonTensorPullbackEquiv :
    (tensorPullbackRepresentation n h ρ).Equiv
      ((ρ j).comp (Matrix.GeneralLinearGroup.map (h j))) :=
  Representation.Equiv.mk (PiTensorProduct.subsingletonEquiv j) fun g => by
    apply PiTensorProduct.ext
    ext t
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      tensorPullbackRepresentation, MonoidHom.comp_apply, MonoidHom.pi_apply,
      PiTensorProduct.mapMonoidHom_apply, PiTensorProduct.map_tprod,
      PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- A nonzero twisted trace of a tensor product of pulled-back representations over an index
type with at most one element gives a nonzero twisted trace of the pullback of the factor. -/
theorem exists_twistedDistribution_ne_zero_of_subsingleton {F : Type*} [CommRing F]
    [Algebra F B] [TopologicalSpace B] [IsTopologicalRing B]
    [T2Space (GeneralLinear n B)] [LocallyCompactSpace (GeneralLinear n B)]
    [TotallyDisconnectedSpace (GeneralLinear n B)] [MeasurableSpace (GeneralLinear n B)]
    [BorelSpace (GeneralLinear n B)] (σ : B ≃ₐ[F] B)
    (μ : Measure (GeneralLinear n B)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (φ : SchwartzBruhat (GeneralLinear n B))
    (hP : Langlands.IsAdmissible (tensorPullbackRepresentation n h ρ))
    (A : SigmaIntertwiner σ n (tensorPullbackRepresentation n h ρ))
    (hne : twistedDistribution μ _ hP A.toLinearMap φ ≠ 0) :
    ∃ (hP' : Langlands.IsAdmissible ((ρ j).comp (Matrix.GeneralLinearGroup.map (h j))))
      (A' : SigmaIntertwiner σ n ((ρ j).comp (Matrix.GeneralLinearGroup.map (h j)))),
      twistedDistribution μ _ hP' A'.toLinearMap φ ≠ 0 := by
  let E := singletonTensorPullbackEquiv j n h ρ
  let hP' := isAdmissible_of_equiv E hP
  refine ⟨hP', A.transport E, ?_⟩
  rw [SigmaIntertwiner.transport_toLinearMap, twistedDistribution_eq_of_equivalent μ hP hP' E]
  exact hne

end Singleton

section SplitFactors

open ValuativeRel Matrix Langlands.LevelZero GeneralLinear Langlands.AffineGeneric

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- **Exposed split supercuspidal factors.** For a nonarchimedean local field `F` of
characteristic zero and `n = r + 1`, there are Schwartz–Bruhat functions `χ₀, …, χ_l` on
`GL_n(F)`, with `χ₀` having vanishing constant terms, whose split tensor
`χ₀ ⊗ ⋯ ⊗ χ_l` on `GL_n(F^{l+1})` detects supercuspidality (a nonzero twisted trace for the
cyclic shift forces every tensor factor to be supercuspidal) and has nonzero σ-orbital integrals,
for all compatible measures, on a nonempty open set of σ-elliptic elements. -/
theorem exists_splitSupercuspidalFactors (r l : ℕ) :
    letI : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (Fin (l + 1) → F)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (Fin (l + 1) → F)) := ⟨rfl⟩
    haveI := generalLinear_t2Space_of_finite F (Fin (l + 1) → F) (r + 1)
    haveI := generalLinear_locallyCompactSpace_of_finite F (Fin (l + 1) → F) (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F (Fin (l + 1) → F) (r + 1)
    ∃ χ : Fin (l + 1) → SchwartzBruhat (GeneralLinear (r + 1) F),
      HasVanishingConstantTerms ⇑(χ 0) ∧
      (∀ (V : Fin (l + 1) → Type uW) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
        (ρ : ∀ i, Representation ℂ (GeneralLinear (r + 1) F) (V i)),
        (∀ i, Langlands.IsAdmissible (ρ i)) → (∀ i, (ρ i).IsIrreducible) →
        ∀ (hP : Langlands.IsAdmissible (tensorPullbackRepresentation (r + 1)
            (fun i => Pi.evalRingHom (fun _ : Fin (l + 1) => F) i) ρ))
          (A : SigmaIntertwiner (splitCyclicShift F (l + 1)) (r + 1)
            (tensorPullbackRepresentation (r + 1)
              (fun i => Pi.evalRingHom (fun _ : Fin (l + 1) => F) i) ρ))
          (μ : Measure (GeneralLinear (r + 1) (Fin (l + 1) → F))) [μ.IsHaarMeasure],
          twistedDistribution μ _ hP A.toLinearMap (splitTensorTest χ) ≠ 0 →
            ∀ i, GeneralLinear.IsSupercuspidal (ρ i)) ∧
      ∃ U : Set (GeneralLinear (r + 1) (Fin (l + 1) → F)), IsOpen U ∧ U.Nonempty ∧
        ∀ δ ∈ U, IsSigmaElliptic (splitCyclicShift F (l + 1)) (l + 1) δ ∧
          ∀ (μ : Measure (GeneralLinear (r + 1) (Fin (l + 1) → F))) [μ.IsHaarMeasure]
            (μδ : Measure (sigmaCentralizer (splitCyclicShift F (l + 1)) (r + 1) δ))
            [μδ.IsHaarMeasure] [μδ.IsMulRightInvariant]
            (νδ : Measure (LeftQuotient (sigmaCentralizer (splitCyclicShift F (l + 1)) (r + 1) δ))),
            IsCompatible (sigmaCentralizer (splitCyclicShift F (l + 1)) (r + 1) δ) μ μδ νδ →
              sigmaOrbitalIntegral (splitCyclicShift F (l + 1)) (r + 1) δ νδ
                ⇑(splitTensorTest χ) ≠ 0 := by
  let _ : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear (r + 1) (Fin (l + 1) → F)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (Fin (l + 1) → F)) := ⟨rfl⟩
  have := generalLinear_t2Space_of_finite F (Fin (l + 1) → F) (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite F (Fin (l + 1) → F) (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite F (Fin (l + 1) → F) (r + 1)
  have := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F
  let := Fintype.ofFinite (Residue F)
  classical
  obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one (k := Residue F)
  obtain ⟨A₀, hA₀, hKl⟩ := exists_kloosterman_ne_zero ψ hψ (r + 1)
  let sel : SchwartzBruhat (GeneralLinear (r + 1) F) :=
    selectionTest ϖ ψ A₀
  let μF : Measure (GeneralLinear (r + 1) F) := Measure.haar
  obtain ⟨K, -, hK, hKs⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance
    (GeneralLinear (r + 1) F) {sel} ⊤
  have hsel := hKs sel (Finset.mem_singleton_self sel)
  let e : SchwartzBruhat (GeneralLinear (r + 1) F) :=
    (Hecke.HeckeAlgebra.normalizedIndicator μF K hK : SchwartzBruhat (GeneralLinear (r + 1) F))
  have he : Hecke.TestFunction.convolution μF e e = e :=
    Hecke.HeckeAlgebra.normalizedIndicator_idempotent μF K hK
  have hse : Hecke.TestFunction.convolution μF sel e = sel :=
    Hecke.HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant μF K hK
      (sel : Hecke.HeckeAlgebra μF) (fun k x => hsel.2 k x)
  let χ : Fin (l + 1) → SchwartzBruhat (GeneralLinear (r + 1) F) := Fin.cons sel fun _ => e
  have hconv : convolutionProduct μF χ = sel :=
    convolutionProduct_cons_of_idempotent μF sel e he hse l
  have hvan : HasVanishingConstantTerms ⇑sel :=
    hasVanishingConstantTerms_selectionTest hϖ hψ
  refine ⟨χ, hvan, ?_, ?_⟩
  · intro V _ _ ρ hadm hirr hP A μ _ hne i
    have h := integratedAction_ne_zero_of_twistedDistribution_splitTensorTest_ne_zero μF μ ρ
      (fun i => (hadm i).1) hP A χ hne i 0
    exact isSupercuspidal_of_integratedAction_selectionTest_ne_zero hϖ ψ A₀ hψ (ρ i) (hadm i)
      (hirr i) μF h
  · let S : Set (GeneralLinear (r + 1) F) :=
      {γ | γ ∈ iwahoriRadical r ∧
        coordProd ϖ γ = A₀}
    let κ := splitGLCoordinates F (r + 1) (l + 1)
    refine ⟨{δ | (List.ofFn (κ δ)).prod ∈ S}, ?_, ?_, ?_⟩
    · have hc : Continuous fun d : Fin (l + 1) → GeneralLinear (r + 1) F =>
          (List.ofFn d).prod := by
        simp only [List.ofFn_eq_map]
        exact continuous_list_prod _ fun i _ => continuous_apply i
      exact (isOpen_selectionSet ϖ A₀).preimage (hc.comp κ.continuous)
    · obtain ⟨γ, hγ⟩ := selectionSet_nonempty hϖ A₀ (m := r)
      refine ⟨κ.symm (Fin.cons γ fun _ => 1), ?_⟩
      change (List.ofFn (κ (κ.symm (Fin.cons γ fun _ => 1)))).prod ∈ S
      rw [κ.apply_symm_apply, List.ofFn_succ]
      simpa [S] using hγ
    · intro δ hδ
      have hS : ∀ γ ∈ S, IsRegularElliptic γ ∧
          ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
            (νγ : Measure (LeftQuotient (glCentralizer γ))),
            IsCompatible (glCentralizer γ) μF μγ νγ →
              orbitalIntegral γ νγ (convolutionProduct μF χ : GeneralLinear (r + 1) F → ℂ) ≠ 0 := by
        rintro γ ⟨hγ, hγA⟩
        refine ⟨isRegularElliptic_of_coordProd_ne_zero hϖ hγ
          (hγA ▸ hA₀), ?_⟩
        intro μγ _ _ νγ hc
        rw [hconv]
        exact orbitalIntegral_selectionTest_ne_zero hϖ hKl hA₀ hγ hγA
          μF μγ νγ hc
      refine ⟨(sigmaOrbitalIntegral_splitTensor_ne_zero_of_prod_mem μF
        (Measure.haar : Measure (GeneralLinear (r + 1) (Fin (l + 1) → F))) χ S hS δ hδ).1, ?_⟩
      intro μ _ μδ _ _ νδ hc
      exact (sigmaOrbitalIntegral_splitTensor_ne_zero_of_prod_mem μF μ χ S hS δ hδ).2 μδ νδ hc

end SplitFactors

section RegularMeasures

/-- At a σ-regular element of `GL_n(E)`, for a cyclic algebra `E`, every Haar measure on
`GL_n(E)` admits a compatible pair of a left and right invariant Haar measure on the
σ-centralizer and a quotient measure. -/
theorem exists_isCompatible_of_isSigmaRegular {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {E : Type v} [CommRing E]
    [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
    {σ : E ≃ₐ[F] E} {l n : ℕ} (hE : IsCyclicAlgebra σ l)
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure] (δ : GeneralLinear n E)
    (hδ : IsSigmaRegular σ l δ) :
    ∃ (μδ : Measure (sigmaCentralizer σ n δ)) (_ : μδ.IsHaarMeasure)
      (_ : μδ.IsMulRightInvariant) (νδ : Measure (LeftQuotient (sigmaCentralizer σ n δ))),
      IsCompatible (sigmaCentralizer σ n δ) μ μδ νδ := by
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have hprof := regularOrbitalProfileExistence F E σ l n hE
    (Measure.haar : Measure (GeneralLinear n F)) μ
  obtain ⟨-, mE, -⟩ := hprof
  let r : {x : GeneralLinear n E | IsSigmaRegular σ l x} := ⟨δ, hδ⟩
  exact ⟨mE.centralizer r, mE.haar r, mE.rightInvariant r, mE.quotient r, mE.compatible r⟩

end RegularMeasures

section OrbitalTransport

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
  (p : FinitePlace K) (a : Aut G)
  [MeasurableSpace (PlaceGroupPoints K G (.inr p))] [BorelSpace (PlaceGroupPoints K G (.inr p))]

/-- Let `b` identify the local points of `G` at a finite place `p` with `GL_n(B)`, for a cyclic
algebra `B` over a nonarchimedean local field, carrying the twist by `a` to the entrywise action
of `σ`. If `b x` is σ-regular and the σ-orbital integrals of `f` at `b x` are nonzero for all
measures compatible with a Haar measure, then `f ∘ b` has nonzero local twisted orbital integral
at `x`. -/
theorem localTwistedOrbitalNonvanishingAt_of_sigmaRegular {F : Type v} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {B : Type v'} [CommRing B] [Algebra F B] [TopologicalSpace B] [IsTopologicalRing B]
    [IsModuleTopology F B] {σ : B ≃ₐ[F] B} {l n : ℕ} (hB : IsCyclicAlgebra σ l)
    [MeasurableSpace (GeneralLinear n B)] [BorelSpace (GeneralLinear n B)]
    (b : PlaceGroupPoints K G (.inr p) ≃ₜ* GeneralLinear n B)
    (hb : ∀ x, b (G.affinePointsTarget a.asIso.hom (placeCompletion K (.inr p)) x) =
      entrywiseAut σ n (b x))
    (μE : Measure (GeneralLinear n B)) [μE.IsHaarMeasure] (f : GeneralLinear n B → ℂ)
    (x : PlaceGroupPoints K G (.inr p)) (hreg : IsSigmaRegular σ l (b x))
    (hne : ∀ (μδ : Measure (sigmaCentralizer σ n (b x))) [μδ.IsHaarMeasure]
      [μδ.IsMulRightInvariant] (νδ : Measure (LeftQuotient (sigmaCentralizer σ n (b x)))),
      IsCompatible (sigmaCentralizer σ n (b x)) μE μδ νδ →
        sigmaOrbitalIntegral σ n (b x) νδ f ≠ 0) :
    LocalTwistedOrbitalNonvanishingAt K G p a x (f ∘ b) := by
  obtain ⟨μδ, hH, hR, νδ, hc⟩ := exists_isCompatible_of_isSigmaRegular hB μE (b x) hreg
  exact localTwistedOrbitalNonvanishingAt_of_equiv K G p a b (entrywiseAut σ n) hb x f μE μδ
    (hHaarC := hH) (hRightC := hR) νδ hc (hne μδ νδ hc)

end OrbitalTransport

section SplitDetection

/-- Let `e : E ≃ F^{m+1}` be an isomorphism of `F`-algebras carrying `σ` to the cyclic shift.
A nonzero twisted trace, against `φ₀ ∘ GL_n(e)`, of a tensor product of representations `ρᵢ` of
`GL_n(F)` read on `GL_n(E)` through the coordinates of `e` gives a nonzero twisted trace of
`φ₀` on the tensor product read on `GL_n(F^{m+1})` through the coordinate projections, for the
cyclic shift and the pushed-forward Haar measure. -/
theorem exists_twistedDistribution_ne_zero_of_splitCoordinates {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsModuleTopology F E] {σ : E ≃ₐ[F] E} {r m : ℕ}
    (e : E ≃ₐ[F] (Fin (m + 1) → F))
    (he : ∀ y : E, e (σ y) = fun i => e y (finRotate (m + 1) i))
    [MeasurableSpace (GeneralLinear (r + 1) E)] [BorelSpace (GeneralLinear (r + 1) E)]
    [T2Space (GeneralLinear (r + 1) E)] [LocallyCompactSpace (GeneralLinear (r + 1) E)]
    [TotallyDisconnectedSpace (GeneralLinear (r + 1) E)]
    [MeasurableSpace (GeneralLinear (r + 1) (Fin (m + 1) → F))]
    [BorelSpace (GeneralLinear (r + 1) (Fin (m + 1) → F))]
    [T2Space (GeneralLinear (r + 1) (Fin (m + 1) → F))]
    [LocallyCompactSpace (GeneralLinear (r + 1) (Fin (m + 1) → F))]
    [TotallyDisconnectedSpace (GeneralLinear (r + 1) (Fin (m + 1) → F))]
    {V : Fin (m + 1) → Type uW} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (r + 1) F) (V i))
    (hP : Langlands.IsAdmissible (tensorPullbackRepresentation (r + 1)
      (fun i => (Pi.evalRingHom (fun _ : Fin (m + 1) => F) i).comp e.toRingEquiv.toRingHom) ρ))
    (A : SigmaIntertwiner σ (r + 1) (tensorPullbackRepresentation (r + 1)
      (fun i => (Pi.evalRingHom (fun _ : Fin (m + 1) => F) i).comp e.toRingEquiv.toRingHom) ρ))
    (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure]
    (φ₀ : SchwartzBruhat (GeneralLinear (r + 1) (Fin (m + 1) → F)))
    (hne : twistedDistribution μ _ hP A.toLinearMap
      (Hecke.TestFunction.pullback (generalLinearRingEquiv (n := r + 1) e.toRingEquiv
        (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
        (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap)).toHomeomorph φ₀) ≠ 0) :
    ∃ (μ' : Measure (GeneralLinear (r + 1) (Fin (m + 1) → F))) (_ : μ'.IsHaarMeasure)
      (hP₀ : Langlands.IsAdmissible (tensorPullbackRepresentation (r + 1)
        (fun i => Pi.evalRingHom (fun _ : Fin (m + 1) => F) i) ρ))
      (A' : SigmaIntertwiner (splitCyclicShift F (m + 1)) (r + 1)
        (tensorPullbackRepresentation (r + 1)
          (fun i => Pi.evalRingHom (fun _ : Fin (m + 1) => F) i) ρ)),
      twistedDistribution μ' _ hP₀ A'.toLinearMap φ₀ ≠ 0 := by
  let b : E ≃+* (Fin (m + 1) → F) := e.toRingEquiv
  have hb : Continuous b := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hb' : Continuous b.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hσ : ∀ x : E, b (σ x) = splitCyclicShift F (m + 1) (b x) := fun x =>
    funext fun i => by rw [splitCyclicShift_apply]; exact congrFun (he x) i
  let κ := generalLinearRingEquiv (n := r + 1) b hb hb'
  let P₀ := tensorPullbackRepresentation (r + 1)
    (fun i => Pi.evalRingHom (fun _ : Fin (m + 1) => F) i) ρ
  have hP₀ : Langlands.IsAdmissible P₀ := by
    have h := isAdmissible_comp_continuousMulEquiv _ κ.symm hP
    have hcomp : (tensorPullbackRepresentation (r + 1)
        (fun i => (Pi.evalRingHom (fun _ : Fin (m + 1) => F) i).comp
          e.toRingEquiv.toRingHom) ρ).comp κ.symm.toMonoidHom = P₀ := by
      ext g : 1
      change P₀ (κ (κ.symm g)) = P₀ g
      rw [κ.apply_symm_apply]
    rwa [hcomp] at h
  let A' := SigmaIntertwiner.ofGeneralLinearRingEquiv b hb hb' hσ (τ' := P₀) A
  have := κ.isHaarMeasure_map μ
  have h1 := twistedDistribution_comp_equiv κ μ P₀ hP₀ hP A.toLinearMap
    (Hecke.TestFunction.pullback κ.toHomeomorph φ₀)
  have hpull : Hecke.TestFunction.pullback κ.symm.toHomeomorph
      (Hecke.TestFunction.pullback κ.toHomeomorph φ₀) = φ₀ := by
    apply Hecke.TestFunction.ext
    intro g
    change φ₀ (κ (κ.symm g)) = φ₀ g
    rw [κ.apply_symm_apply]
  rw [hpull] at h1
  exact ⟨μ.map κ, this, hP₀, A', h1 ▸ hne⟩

end SplitDetection

section WeilTests

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open AdelicGroupAutomorphism

local instance sigmaLocalFactorsBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance sigmaLocalFactorsBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local instance sigmaLocalFactorsBaseFiniteType (K : Type u) [Field K] (n : ℕ) :
    LocallyOfFiniteType (cyclicBaseGroup K n).X.hom :=
  inferInstance

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ) (p : FinitePlace K)

set_option hygiene false in
local notation "Wr" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Mp" => PlaceGroupPoints K Wr (Sum.inr p)
set_option hygiene false in
local notation "a[" s "]" => unitGaloisAut K L (cyclicBaseGroup K (r + 1)) s

attribute [local irreducible] AdelicGroupAutomorphism.unitGaloisAut
  GroupScheme.AffineWeil.corepresentableBy GroupScheme.AffineWeil.tensorFunctor

set_option maxHeartbeats 2000000 in
/-- **The test at a place with one place above it.** Let `p` be a finite place of `K` with a
single place `w` of `L` above it, and `s` a generator of a cyclic `K`-algebra structure of
degree `l` on `L`. Let `φ` be a Schwartz–Bruhat function on `GL_{r+1}(K_p ⊗_K L)` with
`tr (τ(φ) ∘ A) ≠ 0` for an irreducible admissible `τ` and an isomorphism `A` of `τ` onto
`τ^{σp}`, `σp = id ⊗ s`. Then the function `φ ∘ GL_{r+1}(K_p ⊗_K L → L_w)⁻¹` on the
completion at `w` gives a lower-place factor on the local points of `Res_{L/K} GL_{r+1}` at `p`
equal to `φ` read through `localPointsEquiv`, and this factor has nonzero local twisted orbital
integrals throughout a nonempty open set. -/
theorem exists_uniquePlaceWeilTest (s : L ≃ₐ[K] L) (l : ℕ) (hs : IsCyclicAlgebra s l)
    (w : FinitePlacesAbove L p) (hw : ∀ w' : FinitePlacesAbove L p, w' = w)
    [MeasurableSpace Mp] [BorelSpace Mp] :
    letI : ValuativeRel (p.adicCompletion K) := (CompletionPadic.topologicalData p).valuativeRel
    haveI : IsNonarchimedeanLocalField (p.adicCompletion K) :=
      (CompletionPadic.topologicalData p).localField
    letI : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
      moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
    haveI : IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) := ⟨rfl⟩
    haveI : IsTopologicalRing (p.adicCompletion K ⊗[K] L) :=
      IsModuleTopology.isTopologicalRing (p.adicCompletion K) _
    haveI := generalLinear_t2Space_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    haveI := generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    letI : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
    let σp : (p.adicCompletion K ⊗[K] L) ≃ₐ[p.adicCompletion K]
        (p.adicCompletion K ⊗[K] L) :=
      Algebra.TensorProduct.congr AlgEquiv.refl s
    ∀ (μE : Measure (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))) [μE.IsHaarMeasure]
      (φ : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)))
      {V : Type uW} [AddCommGroup V] [Module ℂ V]
      (τ : Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) V)
      (hτ : Langlands.IsAdmissible τ), τ.IsIrreducible →
      ∀ A : SigmaIntertwiner σp (r + 1) τ, twistedDistribution μE τ hτ A.toLinearMap φ ≠ 0 →
    ∃ (F₀ : ∀ w' : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L (r + 1) w'.val))
      (U : Set Mp), IsOpen U ∧ U.Nonempty ∧
      (∀ x ∈ U, LocalTwistedOrbitalNonvanishingAt K Wr p (a[s]) x
        (cyclicLowerTestFactor K L (r + 1) p F₀)) ∧
      ∀ x, cyclicLowerTestFactor K L (r + 1) p F₀ x =
        φ (localPointsEquiv K L (r + 1) (.inr p) x) := by
  intro σp μE _ φ V _ _ τ hτ hirr A hne
  let _ : ValuativeRel (p.adicCompletion K) := (CompletionPadic.topologicalData p).valuativeRel
  have _ : IsNonarchimedeanLocalField (p.adicCompletion K) :=
    (CompletionPadic.topologicalData p).localField
  let _ : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
    moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
  have _ : IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) := ⟨rfl⟩
  have _ : IsTopologicalRing (p.adicCompletion K ⊗[K] L) :=
    IsModuleTopology.isTopologicalRing (p.adicCompletion K) _
  let _ : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
  have _ : CharZero (p.adicCompletion K) := Algebra.charZero_of_charZero K _
  have hE : IsCyclicAlgebra σp l := isCyclicAlgebra_localGalois K L s l (.inr p) hs
  have hred := twistedTraceOrbitalNonvanishingReduction.{u, u, uW}
    twistedCharacterLocalIntegrability.{u, u, uW} (p.adicCompletion K)
    (p.adicCompletion K ⊗[K] L) σp l (r + 1) hE τ hτ hirr A μE φ hne
  obtain ⟨UE, hUE, hUEne, hUEnv⟩ := hred
  let b : Mp ≃ₜ* GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L) :=
    localPointsHomeomorph K L (r + 1) (.inr p)
  have hb (x : Mp) : b ((Wr).affinePointsTarget (a[s]).asIso.hom (placeCompletion K (.inr p)) x) =
      entrywiseAut σp (r + 1) (b x) :=
    localPointsEquiv_twist K L s (r + 1) (.inr p) x
  let hw' (w' : FinitePlacesAbove L p) : ∀ w'' : FinitePlacesAbove L p, w'' = w' :=
    fun w'' => (hw w'').trans (hw w').symm
  let d (w' : FinitePlacesAbove L p) := tensorUniqueCompletion p w' (hw' w')
  let c (w' : FinitePlacesAbove L p) :
      FiniteLocalGL L (r + 1) w'.val ≃ₜ* GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L) :=
    generalLinearRingEquiv (d w').symm.toRingEquiv
      (tensorUniqueCompletion_bicontinuous p w' (hw' w')).2
      (tensorUniqueCompletion_bicontinuous p w' (hw' w')).1
  let F₀ : ∀ w' : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L (r + 1) w'.val) :=
    fun w' => Hecke.TestFunction.pullback (c w').toHomeomorph φ
  have hF₀ (x : Mp) : cyclicLowerTestFactor K L (r + 1) p F₀ x = φ (b x) := by
    unfold cyclicLowerTestFactor
    rw [Fintype.prod_eq_single w (fun w' h => absurd (hw w') h)]
    change φ (c w (finiteTensorMatrixComponent K L p w (r + 1) (b x))) = φ (b x)
    apply congrArg φ
    apply Units.ext
    apply Matrix.ext
    intro i j
    change (d w).symm (finiteTensorComponent K L p w ((b x).val i j)) = (b x).val i j
    exact (d w).symm_apply_apply _
  have hfun : cyclicLowerTestFactor K L (r + 1) p F₀ = ⇑φ ∘ b := funext hF₀
  refine ⟨F₀, b ⁻¹' UE, hUE.preimage b.continuous, ?_, ?_, hF₀⟩
  · obtain ⟨δ, hδ⟩ := hUEne
    exact ⟨b.symm δ, show b (b.symm δ) ∈ UE from (b.apply_symm_apply δ).symm ▸ hδ⟩
  · intro x hx
    rw [hfun]
    exact localTwistedOrbitalNonvanishingAt_of_sigmaRegular K Wr p (a[s]) hE b hb μE ⇑φ x
      (hUEnv (b x) hx).1 (hUEnv (b x) hx).2

set_option maxHeartbeats 2000000 in
/-- **The test at a split place.** Let `p` be a finite place of `K` at which
`K_p ⊗_K L ≅ K_p^{m+1}` with `σp = id ⊗ s` acting as the cyclic shift. There are a
Schwartz–Bruhat function `fv` on `GL_{r+1}(K_p ⊗_K L)`, upper-place factors `F₀ w` on
`GL_{r+1}(L_w)` for the places `w` above `p`, and a nonempty open set `U` of local points of
`Res_{L/K} GL_{r+1}` at `p` such that:
* if the tensor product `ρp` of irreducible admissible local realizations `Π_w` (`w | p`), read on
  `GL_{r+1}(K_p ⊗_K L)` through the components of `finiteTensorMap p`, has
  `tr (ρp(fv) ∘ A) ≠ 0` for an isomorphism `A` of `ρp` onto `ρp^{σp}`, then every `Π_w` is
  supercuspidal;
* the lower-place factor built from `F₀` has nonzero local twisted orbital integrals throughout
  `U`, and it equals `fv` read through `localPointsEquiv`;
* some `F₀ w` has vanishing constant terms. -/
theorem exists_splitPlaceWeilTest (s : L ≃ₐ[K] L) (m : ℕ)
    (hsplit : IsCyclicShiftSplit K L (p.adicCompletion K) s (m + 1))
    [MeasurableSpace Mp] [BorelSpace Mp] :
    letI : ValuativeRel (p.adicCompletion K) := (CompletionPadic.topologicalData p).valuativeRel
    haveI : IsNonarchimedeanLocalField (p.adicCompletion K) :=
      (CompletionPadic.topologicalData p).localField
    letI : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
      moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
    haveI : IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) := ⟨rfl⟩
    haveI : IsTopologicalRing (p.adicCompletion K ⊗[K] L) :=
      IsModuleTopology.isTopologicalRing (p.adicCompletion K) _
    haveI := generalLinear_t2Space_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    haveI := generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    letI : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
    let σp : (p.adicCompletion K ⊗[K] L) ≃ₐ[p.adicCompletion K]
        (p.adicCompletion K ⊗[K] L) :=
      Algebra.TensorProduct.congr AlgEquiv.refl s
    ∃ (fv : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)))
      (F₀ : ∀ w' : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L (r + 1) w'.val))
      (U : Set Mp),
      (∀ (Pw : ∀ w : FinitePlacesAbove L p, LocalRealization L (r + 1) w.1),
        (∀ w, (Pw w).IsIrreducible ∧ (Pw w).IsAdmissible) →
        let ρp : Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))
            (⨂[ℂ] w : FinitePlacesAbove L p, (Pw w).Space) :=
          tensorPullbackRepresentation (r + 1)
            (fun w : FinitePlacesAbove L p =>
              (Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
                (finiteTensorMap p).toRingHom)
            (fun w : FinitePlacesAbove L p => (Pw w).representation)
        ∀ (hP : Langlands.IsAdmissible ρp) (A : SigmaIntertwiner σp (r + 1) ρp)
          (μE : Measure (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))) [μE.IsHaarMeasure],
          twistedDistribution μE ρp hP A.toLinearMap fv ≠ 0 → ∀ w, (Pw w).IsSupercuspidal) ∧
      IsOpen U ∧ U.Nonempty ∧
      (∀ x ∈ U, LocalTwistedOrbitalNonvanishingAt K Wr p (a[s]) x
        (cyclicLowerTestFactor K L (r + 1) p F₀)) ∧
      (∀ x, cyclicLowerTestFactor K L (r + 1) p F₀ x =
        fv (localPointsEquiv K L (r + 1) (.inr p) x)) ∧
      ∃ w, HasVanishingConstantTerms ⇑(F₀ w) := by
  intro σp
  let _ : ValuativeRel (p.adicCompletion K) := (CompletionPadic.topologicalData p).valuativeRel
  have _ : IsNonarchimedeanLocalField (p.adicCompletion K) :=
    (CompletionPadic.topologicalData p).localField
  let _ : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
    moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
  have _ : IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) := ⟨rfl⟩
  have _ : IsTopologicalRing (p.adicCompletion K ⊗[K] L) :=
    IsModuleTopology.isTopologicalRing (p.adicCompletion K) _
  have _ := generalLinear_t2Space_of_finite (p.adicCompletion K)
    (p.adicCompletion K ⊗[K] L) (r + 1)
  have _ := generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K)
    (p.adicCompletion K ⊗[K] L) (r + 1)
  have _ := generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K)
    (p.adicCompletion K ⊗[K] L) (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
  have _ : CharZero (p.adicCompletion K) := Algebra.charZero_of_charZero K _
  let _ : MeasurableSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := ⟨rfl⟩
  have _ := generalLinear_t2Space_of_finite (p.adicCompletion K)
    (Fin (m + 1) → p.adicCompletion K) (r + 1)
  have _ := generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K)
    (Fin (m + 1) → p.adicCompletion K) (r + 1)
  have _ := generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K)
    (Fin (m + 1) → p.adicCompletion K) (r + 1)
  obtain ⟨e, he⟩ := hsplit
  have hfac := exists_splitSupercuspidalFactors.{u, u} (p.adicCompletion K) r m
  obtain ⟨χ, hχ0, hdet, U₀, hU₀, hU₀ne, hU₀nv⟩ := hfac
  let b : (p.adicCompletion K ⊗[K] L) ≃+* (Fin (m + 1) → p.adicCompletion K) := e.toRingEquiv
  have hb : Continuous b := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hb' : Continuous b.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hσ : ∀ x : p.adicCompletion K ⊗[K] L,
      b (σp x) = splitCyclicShift (p.adicCompletion K) (m + 1) (b x) := fun x =>
    funext fun i => by rw [splitCyclicShift_apply]; exact congrFun (he x) i
  let κ := generalLinearRingEquiv (n := r + 1) b hb hb'
  let fv : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) :=
    Hecke.TestFunction.pullback κ.toHomeomorph (splitTensorTest χ)
  -- the Weil-level factors
  let _ : Algebra (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
    LocalBaseChangeAlgebra.algebra K L (.inr p)
  let cE : LocalBaseChangeAlgebra K L (.inr p) ≃ₐ[p.adicCompletion K]
      (Fin (m + 1) → p.adicCompletion K) := e
  have hcE : ∀ z, cE (localGalois K L s (.inr p) z) =
      splitCyclicShift (p.adicCompletion K) (m + 1) (cE z) := fun z =>
    funext fun i => congrFun (he z) i
  have hup := exists_splitUpperMatrixCoordinates K L (r + 1) p m s cE hcE
  obtain ⟨a, bw, hbw, hcusp⟩ := hup
  let F₀ : ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L (r + 1) w.val) :=
    fun w => Hecke.TestFunction.pullback (bw w).symm.toHomeomorph (χ (a w))
  let β : Mp ≃ₜ* GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K) :=
    (localPointsHomeomorph K L (r + 1) (.inr p)).trans
      (localSplitGLHomeomorph K L p m (r + 1) cE)
  have hβκ (x : Mp) : β x = κ (localPointsEquiv K L (r + 1) (.inr p) x) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  have hF₀β (x : Mp) : cyclicLowerTestFactor K L (r + 1) p F₀ x = splitTensorTest χ (β x) := by
    unfold cyclicLowerTestFactor
    rw [splitTensorTest_apply, splitTensor_apply, ← a.prod_comp]
    apply Finset.prod_congr rfl
    intro w _
    rw [Hecke.TestFunction.pullback_apply, hbw]
    change χ (a w) ((bw w).symm (bw w _)) = _
    rw [(bw w).symm_apply_apply]
    exact congrArg (χ (a w)) (splitGLCoordinates_apply _ _ _ _ _)
  have hF₀ (x : Mp) : cyclicLowerTestFactor K L (r + 1) p F₀ x =
      fv (localPointsEquiv K L (r + 1) (.inr p) x) :=
    (hF₀β x).trans (congrArg (splitTensorTest χ) (hβκ x))
  have hfun : cyclicLowerTestFactor K L (r + 1) p F₀ = ⇑(splitTensorTest χ) ∘ β :=
    funext hF₀β
  have hβtw (x : Mp) : β ((Wr).affinePointsTarget (a[s]).asIso.hom
      (placeCompletion K (.inr p)) x) =
      entrywiseAut (splitCyclicShift (p.adicCompletion K) (m + 1)) (r + 1) (β x) := by
    have h := localPointsEquiv_twist K L s (r + 1) (.inr p) x
    change localSplitGLHomeomorph K L p m (r + 1) cE
      (localPointsEquiv K L (r + 1) (.inr p) _) = _
    rw [h]
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact hcE _
  refine ⟨fv, F₀, β ⁻¹' U₀, ?_, hU₀.preimage β.continuous, ?_, ?_, hF₀, ?_⟩
  · intro Pw hPw ρp hP A μE _ hne
    obtain ⟨c, hc⟩ := splitPlaceCoordinates K L p (m + 1) e
    let ρ : ∀ i : Fin (m + 1),
        Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K)) (Pw (c i)).Space :=
      fun i => (Pw (c i)).representation.comp (Matrix.GeneralLinearGroup.map
        (algebraMap (p.adicCompletion K) ((c i).1.adicCompletion L)))
    let Eq := splitPlaceTensorEquiv p e c hc (fun w => (Pw w).representation) (n := r + 1)
    have hP' := isAdmissible_of_equiv Eq hP
    have hne' : twistedDistribution μE _ hP' (A.transport Eq).toLinearMap fv ≠ 0 := by
      rw [SigmaIntertwiner.transport_toLinearMap,
        twistedDistribution_eq_of_equivalent μE hP hP' Eq]
      exact hne
    have hw : ∀ w : FinitePlacesAbove L p,
        Function.Bijective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)) :=
      fun w => completionMap_bijective_of_cyclicShiftSplit p s (m + 1) ⟨e, he⟩ w
    have hadm : ∀ i, Langlands.IsAdmissible (ρ i) := by
      intro i
      have h := isAdmissible_comp_continuousMulEquiv (Pw (c i)).representation
        (degreeOneGeneralLinearEquiv p (c i) (r + 1) (hw (c i))) (hPw (c i)).2
      rw [degreeOneGeneralLinearEquiv_toMonoidHom] at h
      exact h
    have hirr : ∀ i, (ρ i).IsIrreducible := fun i =>
      (isIrreducible_comp_degreeOne_iff p (c i) (r + 1) (hw (c i))
        (Pw (c i)).representation).mpr (hPw (c i)).1
    have htr := exists_twistedDistribution_ne_zero_of_splitCoordinates e he ρ hP'
      (A.transport Eq) μE (splitTensorTest χ) hne'
    obtain ⟨μ', hμ', hP₀, A', hne₀⟩ := htr
    have hsci := hdet (fun i => (Pw (c i)).Space) ρ hadm hirr hP₀ A' μ' hne₀
    intro w
    obtain ⟨i, rfl⟩ := c.surjective w
    exact isSupercuspidal_of_cyclicShiftSplit p (c i) s (m + 1) ⟨e, he⟩ r (Pw (c i))
      (hPw (c i)).1 (hsci i)
  · obtain ⟨δ, hδ⟩ := hU₀ne
    exact ⟨β.symm δ, show β (β.symm δ) ∈ U₀ from (β.apply_symm_apply δ).symm ▸ hδ⟩
  · intro x hx
    obtain ⟨hell, hnv⟩ := hU₀nv (β x) hx
    obtain ⟨g₀, hg₀, hg₀e⟩ := hell
    let μB : Measure (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := Measure.haar
    rw [hfun]
    exact localTwistedOrbitalNonvanishingAt_of_sigmaRegular K Wr p (a[s])
      (isCyclicAlgebra_splitCyclicShift (p.adicCompletion K) m) β hβtw μB
      ⇑(splitTensorTest χ) x ⟨g₀, hg₀, hg₀e.isRegularSemisimple⟩ (hnv μB)
  · refine ⟨a.symm 0, hcusp (a.symm 0) (χ (a (a.symm 0))) ?_⟩
    rw [a.apply_symm_apply]
    exact hχ0

end WeilTests


end Langlands.TraceFormula
