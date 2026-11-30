import Langlands.Automorphic.Unramified.CyclicStableDescentReductionProof
import Langlands.BaseChange.DegreeOneAlgebraSigmaLift
import Langlands.BaseChange.DistinguishedTensorLiftTransport
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.Representation.Clifford.Twist
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Automorphic.CuspidalArithmeticSpectralTransportProof
import Langlands.Automorphic.ArithmeticComapUnitaryCentralCharacterProof
import Langlands.Automorphic.CuspidalPresentationUniverse
import Langlands.Automorphic.AssociatedPresentationSpectrum
import Langlands.Global.AdelicFunctoriality.FiniteComparisonReduction
import Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof
import Langlands.Global.AdelicFunctoriality.FinitePlaceEquivUnder
import Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement

/-!
# The spectral comparison for the cuspidal cyclic lift in degree one

The theorem `cuspidalCyclicLiftSpectralComparisonDegreeReduction` proves
`CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement`. Given the local integrability of
characters, the case of degree `l ≠ 1` implies the positive-rank spectral comparison. The case
`l = 1` is proved directly. The structure map `K → L` is then a ring isomorphism `e`. The lift
is the arithmetic transport of `S` along `e⁻¹`, with the transported presentation moved to the
carrier universe of the conclusion. The helpers in `Langlands.TraceFormula.DegreeOne` compare
the completions along `e`, move presentations between carrier universes, and give the two local
comparisons. See the paired Markdown.
-/

noncomputable section

universe u uV uW

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.HarmonicAnalysis
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula.DegreeOne

attribute [local instance] liftComparisonRationalAddCommGroup
  liftComparisonContinuousAddCommGroup liftComparisonSmoothAddCommGroup
  liftComparisonFormsAddCommGroup liftComparisonLocalSpaceAddCommGroup

variable {K : Type u} {L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

omit [NumberField K] [NumberField L] in
/-- The place of `K` corresponding to a place `w` of `L` along a ring isomorphism `e` that is
the structure map is the place below `w`. -/
theorem finitePlaceEquiv_eq_under (e : K ≃+* L) (he : ∀ x, e x = algebraMap K L x)
    (w : Langlands.Global.FinitePlace L) : finitePlaceEquiv e w = w.under (𝓞 K) := by
  have h := finitePlaceEquiv_under (L := L) e (fun x => by
    rw [he, Algebra.algebraMap_self, RingHom.id_apply]) w
  refine Eq.trans ?_ h
  congr 1

omit [NumberField K] [NumberField L] in
/-- A place `w` of `L` lies over the corresponding place of `K`. -/
theorem liesOver_finitePlaceEquiv (e : K ≃+* L) (he : ∀ x, e x = algebraMap K L x)
    (w : Langlands.Global.FinitePlace L) : w.asIdeal.LiesOver (finitePlaceEquiv e w).asIdeal := by
  rw [finitePlaceEquiv_eq_under e he w, HeightOneSpectrum.under_asIdeal]
  exact ⟨rfl⟩

/-- Along a ring isomorphism `e` that is the structure map, the completed embedding at the
corresponding places is the completed transport of `e`. -/
theorem completionMap_eq_finiteCompletionEquiv (e : K ≃+* L) (he : ∀ x, e x = algebraMap K L x)
    (w : Langlands.Global.FinitePlace L) [w.asIdeal.LiesOver (finitePlaceEquiv e w).asIdeal] :
    FiniteExtension.completionMap (finitePlaceEquiv e w) w =
      (finiteCompletionEquiv e w).toRingHom := by
  refine RingHom.ext fun x => congrFun (((finitePlaceEquiv e w).denseRange_algebraMap K).equalizer
    (FiniteExtension.continuous_completionMap _ w)
    (continuous_finiteCompletionEquiv e w) ?_) x
  funext a
  simp only [Function.comp_apply, FiniteExtension.completionMap_coe, finiteCompletionEquiv_coe, he]

section Universe

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r : ℕ}
  {S : CuspidalOperatorRealization F r}

/-- A spectral presentation whose local components are all irreducible and admissible can be
realized with local factors in any carrier universe, with the same exceptional set and with
equivalent local components. -/
theorem exists_presentation_universe (P : CuspidalSpectralPresentation.{u, uV} S)
    (hP : ∀ v, (P.localComponent v).IsIrreducible ∧ (P.localComponent v).IsAdmissible) :
    ∃ Q : CuspidalSpectralPresentation.{u, uW} S, Q.exceptional = P.exceptional ∧
      ∀ v, Nonempty ((P.localComponent v).representation.Equiv
        (Q.localComponent v).representation) := by
  classical
  have hsmall : ∀ v, ∃ σ : Langlands.SmoothRep.{0, u, uW} ℂ (FiniteLocalGL F (r + 1) v),
      σ.IsIrreducible ∧ Langlands.IsAdmissible σ.representation ∧
        Nonempty ((P.localFactor v).representation.Equiv σ.representation) := by
    intro v
    have hI := (P.presentation.localComponent_isIrreducible_iff
      P.finiteSlice.nonzero v).mp (hP v).1
    have hA := (P.presentation.localComponent_isAdmissible_iff
      P.finiteSlice.nonzero v).mp (hP v).2
    obtain ⟨σ, hσ, ⟨f⟩⟩ := exists_small_finiteLocalFactor (r + 1) v
      (P.localFactor v) hI
    exact ⟨σ, hσ, Langlands.isAdmissible_of_equiv f hA, ⟨f⟩⟩
  choose σ hI hA hf using hsmall
  let f := fun v => Classical.choice (hf v)
  let Q₀ := P.mapFactors σ f hI hA
  let Q : CuspidalSpectralPresentation.{u, uW} S :=
    { Q₀ with
      exceptional := P.exceptional
      unramified := Q₀.presentation.unramifiedData Q₀.finiteSlice.nonzero P.exceptional
        P.unramified.exceptional_subset (fun v _ => hI v) (fun v _ => hA v) }
  refine ⟨Q, rfl, fun v => ⟨?_⟩⟩
  exact ((P.presentation.localComponentEquiv P.finiteSlice.nonzero v).symm.trans (f v)).trans
    (Q.presentation.localComponentEquiv Q.finiteSlice.nonzero v)

end Universe

section Local

/-- An equivalence of representations, composed with a group homomorphism. -/
def equivComp {G H : Type*} [Group G] [Group H] {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) (φ : H →* G) : Representation.Equiv (ρ.comp φ) (σ.comp φ) :=
  Representation.Equiv.mk e.toLinearEquiv fun h => e.isIntertwining' (φ h)

/-- In degree one, a representation of `GL_n(L_w)` equivalent to `π` read through the completed
transport is, through the completed embedding `K_v → L_w`, equivalent to `π`. -/
def completionPlaceAboveEquiv (e : K ≃+* L) (he : ∀ x, e x = algebraMap K L x) {n : ℕ}
    (w : Langlands.Global.FinitePlace L) [w.asIdeal.LiesOver (finitePlaceEquiv e w).asIdeal]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear n ((finitePlaceEquiv e w).adicCompletion K)) V)
    (β : Representation ℂ (GeneralLinear n (w.adicCompletion L)) W)
    (ε : β.Equiv (π.comp (AdelicGLTransport.localEquiv n e w).symm.toMonoidHom)) :
    (completionPlaceAboveRepresentation (finitePlaceEquiv e w) ⟨w, inferInstance⟩ β).Equiv π := by
  have hid : ∀ g : GeneralLinear n ((finitePlaceEquiv e w).adicCompletion K),
      (AdelicGLTransport.localEquiv n e w).symm
        (Matrix.GeneralLinearGroup.map (FiniteExtension.completionMap (finitePlaceEquiv e w) w) g) =
        g := by
    intro g
    apply Units.ext
    apply Matrix.ext
    intro i j
    change (finiteCompletionEquiv e w).symm
      (FiniteExtension.completionMap (finitePlaceEquiv e w) w (g i j)) = g i j
    rw [completionMap_eq_finiteCompletionEquiv e he w]
    exact (finiteCompletionEquiv e w).symm_apply_apply _
  refine (equivComp ε (Matrix.GeneralLinearGroup.map
    (FiniteExtension.completionMap (finitePlaceEquiv e w) w))).trans ?_
  exact Representation.Equiv.mk (LinearEquiv.refl ℂ V) fun g => by
    ext x
    exact congrArg (fun k => π k x) (hid g)

/-- In degree one, at a place with a single place above it, a local component of `L` equivalent
to the local component `A` of `K` read through the completed transport is a distributional
σ-lift of `A` at the distinguished tensor, given local integrability of characters. -/
theorem isLiftAtDistinguishedTensor_of_degreeOne
    (hchar : CharacterLocalIntegrabilityStatement.{u, u})
    (e : K ≃+* L) (he : ∀ x, e x = algebraMap K L x) {r : ℕ}
    (w : Langlands.Global.FinitePlace L) [w.asIdeal.LiesOver (finitePlaceEquiv e w).asIdeal]
    (hw : ∀ w' : FinitePlacesAbove L (finitePlaceEquiv e w), w' = ⟨w, inferInstance⟩)
    (σ : L ≃ₐ[K] L) (hσ : ∀ x, σ x = x)
    (A : LocalRealization K (r + 1) (finitePlaceEquiv e w)) (B : LocalRealization L (r + 1) w)
    (hA : A.IsIrreducible ∧ A.IsAdmissible) (hB : B.IsAdmissible)
    (ε : B.representation.Equiv
      (A.representation.comp (AdelicGLTransport.localEquiv (r + 1) e w).symm.toMonoidHom)) :
    IsLiftAtDistinguishedTensor ⟨w, inferInstance⟩ hw σ 1 A B := by
  let v := finitePlaceEquiv e w
  let F := v.adicCompletion K
  let E := F ⊗[K] L
  let : ValuativeRel F := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField F := (CompletionPadic.topologicalData v).localField
  let : TopologicalSpace E := moduleTopology F E
  let : IsModuleTopology F E := ⟨rfl⟩
  let : IsTopologicalRing E := IsModuleTopology.isTopologicalRing F E
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
  let := generalLinear_t2Space_of_finite F E (r + 1)
  let := generalLinear_locallyCompactSpace_of_finite F E (r + 1)
  let := generalLinear_totallyDisconnectedSpace_of_finite F E (r + 1)
  let τ : E ≃ₐ[F] E := Algebra.TensorProduct.congr AlgEquiv.refl σ
  let t := tensorUniqueCompletion v ⟨w, inferInstance⟩ hw
  obtain ⟨ht, ht'⟩ := tensorUniqueCompletion_bicontinuous v ⟨w, inferInstance⟩ hw
  let κ : E ≃+* F := t.toRingEquiv.trans (finiteCompletionEquiv e w).symm
  have hκ : Continuous κ := (continuous_finiteCompletionEquiv_symm e w).comp ht
  have hκ' : Continuous κ.symm := ht'.comp (continuous_finiteCompletionEquiv e w)
  have hκa : ∀ a : F, κ (algebraMap F E a) = a := by
    intro a
    change (finiteCompletionEquiv e w).symm (t (algebraMap F E a)) = a
    rw [t.commutes]
    change (finiteCompletionEquiv e w).symm (FiniteExtension.completionMap v w a) = a
    rw [completionMap_eq_finiteCompletionEquiv e he w]
    exact (finiteCompletionEquiv e w).symm_apply_apply a
  have hcont : Continuous (algebraMap F E) := continuous_algebraMap F E
  have hτ : ∀ x, τ x = x := by
    obtain rfl : σ = AlgEquiv.refl := AlgEquiv.ext hσ
    intro x
    change Algebra.TensorProduct.congr AlgEquiv.refl AlgEquiv.refl x = x
    rw [Algebra.TensorProduct.congr_refl]
    rfl
  let eG : GeneralLinear (r + 1) E ≃ₜ* GeneralLinear (r + 1) (w.adicCompletion L) :=
    generalLinearRingEquiv t.toRingEquiv ht ht'
  let ρ := B.representation.comp eG.toMonoidHom
  have hρ : IsAdmissible ρ := isAdmissible_comp_continuousMulEquiv B.representation eG hB
  have hid : ∀ g : GeneralLinear (r + 1) E,
      (AdelicGLTransport.localEquiv (r + 1) e w).symm (eG g) =
        generalLinearRingEquiv κ hκ hκ' g := by
    intro g
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  let ε' : Representation.Equiv ρ
      (A.representation.comp (generalLinearRingEquiv κ hκ hκ').toMonoidHom) :=
    (equivComp ε eG.toMonoidHom).trans
      (Representation.Equiv.mk (LinearEquiv.refl ℂ A.Space) fun g =>
        LinearMap.ext fun x => congrArg (fun k => A.representation k x) (hid g))
  obtain ⟨I, hI⟩ := isSigmaLift_of_ringEquiv_of_characterLocalIntegrability hchar κ hκ hκ' hκa
    hcont τ hτ A.representation hA.2 hA.1 ρ hρ ε'
  unfold IsLiftAtDistinguishedTensor
  exact ⟨hA.2, hρ, I, 1, hI⟩

/-- At a split place, an equivalence of the pulled-back upper component with the lower
component gives its admissibility, its irreducibility and the equality of characters. -/
theorem split_of_equiv {K : Type u} {L : Type u} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] {r : ℕ} (v : Langlands.Global.FinitePlace K)
    (w : FinitePlacesAbove L v) (A : LocalRealization K (r + 1) v)
    (B : LocalRealization L (r + 1) w.1) (hA : A.IsIrreducible ∧ A.IsAdmissible)
    (e : (completionPlaceAboveRepresentation v w B.representation).Equiv A.representation) :
    letI : ValuativeRel (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).localField
    haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (v.adicCompletion K) (r + 1)
    letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
    ∃ (hπ : Langlands.IsAdmissible A.representation)
      (hT : Langlands.IsAdmissible (completionPlaceAboveRepresentation v w
        B.representation)),
      (completionPlaceAboveRepresentation v w
        B.representation).IsIrreducible ∧
        ∀ (μ : Measure (GeneralLinear (r + 1) (v.adicCompletion K))) [μ.IsHaarMeasure]
          (f : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K))),
          Character.distribution μ (completionPlaceAboveRepresentation v w
              B.representation) hT f =
            Character.distribution μ A.representation hπ f := by
  let _ : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have _ : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    (CompletionPadic.topologicalData v).localField
  have _ := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
  have _ := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
  have _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
  refine ⟨hA.2, isAdmissible_of_equiv e.symm hA.2, Clifford.isIrreducible_of_equiv e.symm hA.1,
    fun μ _ f => ?_⟩
  exact congrArg (fun T => T f) (Character.distribution_eq_of_equiv μ _ hA.2 e)

/-- At a place with a single place above it, a σ-lift at the distinguished tensor gives the
twisted trace identity on all concordant pairs, in particular on the regularly supported ones. -/
theorem unique_of_isLiftAtDistinguishedTensor {K : Type u} {L : Type u} [Field K]
    [Field L] [NumberField K] [NumberField L] [Algebra K L] {r : ℕ}
    (σ : L ≃ₐ[K] L) (l : ℕ) (v : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L v)
    (hw : ∀ w' : FinitePlacesAbove L v, w' = w) (A : LocalRealization K (r + 1) v)
    (B : LocalRealization L (r + 1) w.1) (h : IsLiftAtDistinguishedTensor w hw σ l A B) :
    letI : ValuativeRel (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).localField
    letI : TopologicalSpace (v.adicCompletion K ⊗[K] L) :=
      moduleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
    haveI : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := ⟨rfl⟩
    haveI : IsTopologicalRing (v.adicCompletion K ⊗[K] L) :=
      IsModuleTopology.isTopologicalRing (v.adicCompletion K) _
    haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (v.adicCompletion K) (r + 1)
    haveI := generalLinear_t2Space_of_finite (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] L) (r + 1)
    haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] L) (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] L) (r + 1)
    let σv : (v.adicCompletion K ⊗[K] L) ≃ₐ[v.adicCompletion K]
        (v.adicCompletion K ⊗[K] L) :=
      Algebra.TensorProduct.congr AlgEquiv.refl σ
    ∃ (hπ : Langlands.IsAdmissible A.representation)
      (hP : Langlands.IsAdmissible
        (tensorPlaceAboveRepresentation v w B.representation))
      (I : SigmaIntertwiner σv (r + 1)
        (tensorPlaceAboveRepresentation v w B.representation))
      (a : ℂ), a ≠ 0 ∧
      letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
      haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) :=
        borel _
      haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
      ∀ (μF : Measure (GeneralLinear (r + 1) (v.adicCompletion K))) [μF.IsHaarMeasure]
        (μE : Measure (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)))
        [μE.IsHaarMeasure]
        (φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)))
        (f : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K))),
        AreConcordant σv l μF μE φ f →
        IsSigmaRegularSupported σv l
          (φ : GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L) → ℂ) →
        IsRegularSupported (f : GeneralLinear (r + 1) (v.adicCompletion K) → ℂ) →
        (∀ g : GeneralLinear (r + 1) (v.adicCompletion K), f g ≠ 0 →
          GeneralLinear.determinant g ∈
            (Units.map (Algebra.norm (v.adicCompletion K) :
              (v.adicCompletion K ⊗[K] L) →* v.adicCompletion K)).range) →
          twistedDistribution μE
              (tensorPlaceAboveRepresentation v w B.representation)
              hP I.toLinearMap φ =
            a * Character.distribution μF A.representation hπ f := by
  obtain ⟨hA, hBt, I, c, hc, hI⟩ := h
  exact ⟨hA, hBt, I, c, hc, fun μF _ μE _ φ f hconc _ _ _ => hI μF μE φ f hconc⟩

/-- The split-place equivalence of `completionPlaceAboveEquiv`, for a place `w` above a place `v`
of `K` given with the identification of `v` with the place corresponding to `w`. -/
theorem nonempty_completionPlaceAboveEquiv (e : K ≃+* L) (he : ∀ x, e x = algebraMap K L x)
    {r : ℕ} (v : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L v)
    (hv : finitePlaceEquiv e w.1 = v)
    (A : ∀ v : Langlands.Global.FinitePlace K, LocalRealization K (r + 1) v)
    (B : LocalRealization L (r + 1) w.1)
    (ε : B.representation.Equiv ((A (finitePlaceEquiv e w.1)).representation.comp
      (AdelicGLTransport.localEquiv (r + 1) e w.1).symm.toMonoidHom)) :
    Nonempty ((completionPlaceAboveRepresentation v w B.representation).Equiv
      (A v).representation) := by
  obtain ⟨w, hwv⟩ := w
  change finitePlaceEquiv e w = v at hv
  subst hv
  exact ⟨completionPlaceAboveEquiv e he w _ _ ε⟩

/-- The σ-lift of `isLiftAtDistinguishedTensor_of_degreeOne`, for a place `w` above a place `v`
of `K` given with the identification of `v` with the place corresponding to `w`. -/
theorem isLiftAtDistinguishedTensor_of_degreeOne'
    (hchar : CharacterLocalIntegrabilityStatement.{u, u})
    (e : K ≃+* L) (he : ∀ x, e x = algebraMap K L x) {r : ℕ}
    (v : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L v)
    (hw : ∀ w' : FinitePlacesAbove L v, w' = w) (hv : finitePlaceEquiv e w.1 = v)
    (σ : L ≃ₐ[K] L) (hσ : ∀ x, σ x = x)
    (A : ∀ v : Langlands.Global.FinitePlace K, LocalRealization K (r + 1) v)
    (B : LocalRealization L (r + 1) w.1)
    (hA : ∀ v, (A v).IsIrreducible ∧ (A v).IsAdmissible) (hB : B.IsAdmissible)
    (ε : B.representation.Equiv ((A (finitePlaceEquiv e w.1)).representation.comp
      (AdelicGLTransport.localEquiv (r + 1) e w.1).symm.toMonoidHom)) :
    IsLiftAtDistinguishedTensor w hw σ 1 (A v) B := by
  obtain ⟨w, hwv⟩ := w
  change finitePlaceEquiv e w = v at hv
  subst hv
  exact isLiftAtDistinguishedTensor_of_degreeOne hchar e he w hw σ hσ (A _) B (hA _) hB ε

end Local

section Transport

variable [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] {r : ℕ}
  {S : CuspidalOperatorRealization K r}

/-- The local component of the transported presentation at a place `w` of `L` is equivalent to
the local component of the original presentation at the corresponding place of `K`, read through
the completed transport. -/
def arithmeticComapLocalComponentEquiv (D : CuspidalSpectralPresentation.{u, uV} S)
    (e : K ≃+* L) (w : Langlands.Global.FinitePlace L) :
    Representation.Equiv ((D.arithmeticComap e.symm).localComponent w).representation
      ((D.localComponent (finitePlaceEquiv e w)).representation.comp
        (AdelicGLTransport.localEquiv (r + 1) e w).symm.toMonoidHom) :=
  ((D.arithmeticComap e.symm).presentation.localComponentEquiv
      (D.arithmeticComap e.symm).finiteSlice.nonzero w).symm.trans
    (equivComp (D.presentation.localComponentEquiv D.finiteSlice.nonzero (finitePlaceEquiv e w))
      (AdelicGLTransport.localEquiv (r + 1) e w).symm.toMonoidHom)

omit [Algebra K L] in
/-- Membership in the exceptional set of the transported presentation. -/
theorem mem_arithmeticComap_exceptional (D : CuspidalSpectralPresentation.{u, uV} S)
    (e : K ≃+* L) (w : Langlands.Global.FinitePlace L) :
    w ∈ (D.arithmeticComap e.symm).exceptional ↔ finitePlaceEquiv e w ∈ D.exceptional := by
  change w ∈ D.exceptional.map (finitePlaceEquiv e.symm.symm).symm.toEmbedding ↔ _
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  rfl

omit [Algebra K L] in
/-- The spectrum of the transported presentation at a place `w` of `L` is that of the original
presentation at the corresponding place of `K`. -/
theorem arithmeticComap_eigenvalues (D : CuspidalSpectralPresentation.{u, uV} S)
    (e : K ≃+* L) (w : Langlands.Global.FinitePlace L)
    (hw : w ∉ (D.arithmeticComap e.symm).spectralSystem.exceptional)
    (hv : finitePlaceEquiv e w ∉ D.spectralSystem.exceptional) :
    (D.arithmeticComap e.symm).spectralSystem.eigenvalues w hw =
      D.spectralSystem.eigenvalues (finitePlaceEquiv e w) hv :=
  rfl

omit [Algebra K L] in
/-- The local components of the transported presentation are irreducible and admissible when
those of the original presentation are. -/
theorem arithmeticComap_localComponent_irreducible_admissible
    (D : CuspidalSpectralPresentation.{u, uV} S) (e : K ≃+* L)
    (hD : ∀ v, (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible)
    (w : Langlands.Global.FinitePlace L) :
    ((D.arithmeticComap e.symm).localComponent w).IsIrreducible ∧
      ((D.arithmeticComap e.symm).localComponent w).IsAdmissible := by
  have hI : Representation.IsIrreducible
      ((D.localComponent (finitePlaceEquiv e w)).representation.comp
        (AdelicGLTransport.localEquiv (r + 1) e w).symm.toMonoidHom) :=
    (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr (hD _).1
  have hA : Langlands.IsAdmissible
      ((D.localComponent (finitePlaceEquiv e w)).representation.comp
        (AdelicGLTransport.localEquiv (r + 1) e w).symm.toMonoidHom) :=
    isAdmissible_comp_continuousMulEquiv _ _ (hD _).2
  exact ⟨Clifford.isIrreducible_of_equiv (arithmeticComapLocalComponentEquiv D e w).symm hI,
    isAdmissible_of_equiv (arithmeticComapLocalComponentEquiv D e w).symm hA⟩

end Transport


end Langlands.TraceFormula.DegreeOne

namespace Langlands.TraceFormula

open DegreeOne Langlands.Unramified

attribute [local instance] liftComparisonRationalAddCommGroup
  liftComparisonContinuousAddCommGroup liftComparisonSmoothAddCommGroup
  liftComparisonFormsAddCommGroup liftComparisonLocalSpaceAddCommGroup

/-- Proof of `CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement`. -/
theorem cuspidalCyclicLiftSpectralComparisonDegreeReduction :
    CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement.{u, uV, uW} := by
  intro htwist hhigh K L _ _ _ _ _ _ _ σ l hcyc hinf r hr S D hunit hD v₁ v₂ hne hv₁ hv₂ hsc₁ hsc₂
  have hchar : CharacterLocalIntegrabilityStatement.{u, u} :=
    characterLocalIntegrability_of_twisted htwist
  by_cases hl : l = 1
  swap
  · exact hhigh K L σ l hcyc hl hinf r hr S D hunit hD v₁ v₂ hne hv₁ hv₂ hsc₁ hsc₂
  subst hl
  classical
  have hdeg : Module.finrank K L = 1 := hcyc.2.1
  have hbij : Function.Bijective (algebraMap K L) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdeg
  have hex₀ : ∃ e : K ≃+* L, ∀ x, e x = algebraMap K L x :=
    ⟨RingEquiv.ofBijective (algebraMap K L) hbij, RingEquiv.ofBijective_apply _ hbij⟩
  obtain ⟨e, he⟩ := hex₀
  have hσ : ∀ x, σ x = x := by
    have h1 : orderOf σ = 1 := hcyc.2.2.2.1
    rw [orderOf_eq_one_iff] at h1
    intro x
    rw [h1]
    rfl
  have hplace : ∀ (v : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L v),
      finitePlaceEquiv e w.1 = v := fun v w =>
    (finitePlaceEquiv_eq_under e he w.1).trans (finitePlacesAbove_under v w)
  have hP₀ := arithmeticComap_localComponent_irreducible_admissible D e hD
  have hex := exists_presentation_universe.{u, uV, uW} (D.arithmeticComap e.symm) hP₀
  obtain ⟨Q, hQexc, hQeq⟩ := hex
  have hQ : ∀ w, (Q.localComponent w).IsIrreducible ∧ (Q.localComponent w).IsAdmissible := by
    intro w
    obtain ⟨ε⟩ := hQeq w
    exact ⟨Clifford.isIrreducible_of_equiv ε (hP₀ w).1, isAdmissible_of_equiv ε (hP₀ w).2⟩
  have hQD : ∀ w, Nonempty (Representation.Equiv (Q.localComponent w).representation
      ((D.localComponent (finitePlaceEquiv e w)).representation.comp
        (AdelicGLTransport.localEquiv (r + 1) e w).symm.toMonoidHom)) := fun w =>
    ⟨(Classical.choice (hQeq w)).symm.trans (arithmeticComapLocalComponentEquiv D e w)⟩
  have hQnot : ∀ (v : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L v),
      v ∉ D.exceptional → w.1 ∉ Q.exceptional := by
    intro v w hv hw
    rw [hQexc] at hw
    exact hv ((hplace v w) ▸ (mem_arithmeticComap_exceptional D e w.1).mp hw)
  have heig : ∀ (v : Langlands.Global.FinitePlace K) (hv : v ∉ D.spectralSystem.exceptional)
      (w : FinitePlacesAbove L v) (hw : w.1 ∉ Q.spectralSystem.exceptional),
      Q.spectralSystem.eigenvalues w.1 hw =
        (D.spectralSystem.eigenvalues v hv).power (w.1.asIdeal.inertiaDeg (𝓞 K)) := by
    intro v hv w hw
    have hw₀ : w.1 ∉ (D.arithmeticComap e.symm).spectralSystem.exceptional := by
      change w.1 ∉ (D.arithmeticComap e.symm).exceptional
      rw [← hQexc]
      exact hw
    have hv₀ : finitePlaceEquiv e w.1 ∉ D.spectralSystem.exceptional := by
      rw [hplace v w]
      exact hv
    rw [inertiaDeg_eq_one_of_finrank_eq_one hdeg w.1, Eigenvalues.power_one,
      ← (D.arithmeticComap e.symm).spectralSystem_eigenvalues_eq Q w.1 hw₀ hw,
      arithmeticComap_eigenvalues D e w.1 hw₀ hv₀]
    exact Langlands.Automorphic.Unramified.CyclicStableDescentReduction.eigenvalues_congr_place D.spectralSystem (hplace v w) hv₀ hv
  refine ⟨1, le_rfl, fun _ => S.arithmeticComap e.symm, fun _ => Q,
    fun _ => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals beta_reduce
  · exact arithmeticComapUnitaryCentralCharacter.{u, u} L K e.symm r S hunit
  · filter_upwards [D.exceptional.eventually_cofinite_notMem] with v hv
    refine ⟨hv, fun w => hQnot v w hv, fun w => Langlands.Automorphic.Unramified.CyclicStableDescentReduction.ramificationIdx_eq_one_of_finrank_eq_one hdeg v w,
      fun w => heig v hv w (hQnot v w hv)⟩
  · intro v hv _
    exact ⟨fun w => hQnot v w hv, fun w => heig v hv w (hQnot v w hv)⟩
  · exact hQ
  · intro v _ w
    obtain ⟨ε⟩ := hQD w.1
    have hε' := nonempty_completionPlaceAboveEquiv e he v w (hplace v w) D.localComponent
      (Q.localComponent w.1) ε
    obtain ⟨ε'⟩ := hε'
    have hx := split_of_equiv v w (D.localComponent v) (Q.localComponent w.1) (hD v) ε'
    obtain ⟨hπ, hT, hirr, heq⟩ := hx
    refine ⟨hπ, fun _ => hT, fun _ => hirr, fun _ => 1, 1, one_ne_zero, fun μ _ f => ?_⟩
    simpa only [Fin.sum_univ_one, one_mul] using heq μ f
  · intro v w hw
    have ε := Classical.choice (hQD w.1)
    have hlift := isLiftAtDistinguishedTensor_of_degreeOne' hchar e he v w hw (hplace v w) σ hσ
      D.localComponent (Q.localComponent w.1) hD (hQ w.1).2 ε
    have hx := unique_of_isLiftAtDistinguishedTensor σ 1 v w hw (D.localComponent v)
      (Q.localComponent w.1) hlift
    obtain ⟨hπ, hB, I, c, hc, hI⟩ := hx
    refine ⟨hπ, fun _ => hB, fun _ => I, fun _ => 1, c, hc, ?_⟩
    intro μF _ μE _ φ f hconc hφ hf hdet
    simpa only [Fin.sum_univ_one, one_mul] using hI μF μE φ f hconc hφ hf hdet
end Langlands.TraceFormula
