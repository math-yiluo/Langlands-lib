import Langlands.HarmonicAnalysis.CharacterTransport
import Langlands.HarmonicAnalysis.PadicUnitaryAdditiveCharacterExistsProof
import Langlands.Representation.Classification.SquareIntegrableGenericityProof
import Langlands.Representation.Classification.SquareIntegrableUnitarityProof
import Langlands.Representation.EquivalencePullback
import Langlands.TraceFormula.CyclicInductionLocalMatching
import Langlands.TraceFormula.GeneralLinearDeterminantUnitSelector

/-!
# A determinant-unit selector in an isomorphic local field

A bicontinuous isomorphism to a number-field completion transports the
determinant-unit selector, using pushforward Haar measures on the
completion and pullback of its test function. The square-integrable
reference is unitarizable and generic in the original coordinates.
-/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory HarmonicAnalysis Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.GeneralLinear Langlands.Global Langlands.QuotientIntegration
open Langlands.Plancherel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uV uW

section RingEquiv

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {D : Type u} [Field D] [ValuativeRel D] [TopologicalSpace D]
  [IsNonarchimedeanLocalField D] {r : ℕ}

variable [T2Space (GeneralLinear (r + 1) E)] [LocallyCompactSpace (GeneralLinear (r + 1) E)]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) E)]
  [MeasurableSpace (GeneralLinear (r + 1) E)] [BorelSpace (GeneralLinear (r + 1) E)]
  [T2Space (GeneralLinear (r + 1) D)] [LocallyCompactSpace (GeneralLinear (r + 1) D)]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) D)]
  [MeasurableSpace (GeneralLinear (r + 1) D)] [BorelSpace (GeneralLinear (r + 1) D)]

private theorem distribution_pullback_to_completion
    (e : GeneralLinear (r + 1) E ≃ₜ* GeneralLinear (r + 1) D)
    (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (GeneralLinear (r + 1) E) V) (hτ : IsAdmissible τ)
    (hτ' : IsAdmissible (τ.comp e.symm.toMonoidHom)) (f : SchwartzBruhat (GeneralLinear (r + 1) D)) :
    haveI := e.isHaarMeasure_map μ
    Character.distribution μ τ hτ (Hecke.TestFunction.pullback e.toHomeomorph f) =
      Character.distribution (μ.map e) (τ.comp e.symm.toMonoidHom) hτ' f := by
  let := e.isHaarMeasure_map μ
  let τ' := τ.comp e.symm.toMonoidHom
  have hτ'' := isAdmissible_comp_continuousMulEquiv τ' e hτ'
  have hτeq : τ'.comp e.toMonoidHom = τ := MonoidHom.ext fun g => by
    change τ (e.symm (e g)) = τ g
    rw [e.symm_apply_apply]
  let φ := Hecke.TestFunction.pullback e.toHomeomorph f
  have hφ : Hecke.TestFunction.pullback e.symm.toHomeomorph φ = f := by
    ext g
    exact congrArg f (e.apply_symm_apply g)
  have h := distribution_comp_equiv e μ τ' hτ' hτ'' φ
  rwa [hφ, Character.distribution_eq_of_equiv μ hτ'' hτ (equivOfRepresentationEq hτeq)] at h

private theorem selectsUnitaryUnramifiedTwists_pullback
    (θ : E ≃+* D) (hθ : Continuous θ) (hθ' : Continuous θ.symm)
    (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (GeneralLinear (r + 1) E) V) (f : SchwartzBruhat (GeneralLinear (r + 1) D)) :
    let e := generalLinearRingEquiv (n := r + 1) θ hθ hθ'
    haveI := e.isHaarMeasure_map μ
    SelectsUnitaryUnramifiedTwists.{u, uV, uW} (τ.comp e.symm.toMonoidHom) (μ.map e) f →
      SelectsUnitaryUnramifiedTwists.{v, uV, uW} τ μ (Hecke.TestFunction.pullback e.toHomeomorph f) := by
  intro e hf W _ _ π hπ hu hgen htr
  let := e.isHaarMeasure_map μ
  let π' := π.comp e.symm.toMonoidHom
  have hπ' := isAdmissible_comp_continuousMulEquiv π e.symm hπ
  have htr' : Character.distribution (μ.map e) π' hπ' f ≠ 0 :=
    distribution_pullback_to_completion e μ π hπ hπ' f ▸ htr
  obtain ⟨ψ, hψ⟩ := hgen
  have hgen' := isGeneric_of_ringEquiv θ.symm hθ' hθ π π' (fun _ => rfl) ψ hψ
  obtain ⟨η, hη, hηunit, ⟨eqv⟩⟩ := hf W π' hπ' (hu.comp e.symm.toMonoidHom) ⟨_, hgen'⟩ htr'
  let ψE := η.comp (Units.map θ.toMonoidHom)
  refine ⟨ψE, ?_, fun t => hηunit _, ?_⟩
  · intro t hu'
    exact hη _ ((fieldNormUnits_map_ringEquiv θ hθ hθ' t).trans hu')
  · let τ' := τ.comp e.symm.toMonoidHom
    have hdet (g : GeneralLinear (r + 1) E) :
        determinant (e g) = Units.map θ.toMonoidHom (determinant g) := by
      change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map θ.toRingHom g) =
        Units.map θ.toRingHom.toMonoidHom (Matrix.GeneralLinearGroup.det g)
      exact Matrix.GeneralLinearGroup.map_det θ.toRingHom g
    have hl : twist (ψE.comp determinant) τ =
        (twist (η.comp determinant) τ').comp e.toMonoidHom := by
      ext g x
      change (ψE (determinant g) : ℂ) • τ g x =
        (η (determinant (e g)) : ℂ) • τ (e.symm (e g)) x
      rw [hdet, e.symm_apply_apply]
      rfl
    have hr : π'.comp e.toMonoidHom = π := MonoidHom.ext fun g => by
      change π (e.symm (e g)) = π g
      rw [e.symm_apply_apply]
    exact ⟨(equivOfRepresentationEq hl).trans
      ((Langlands.Cohomology.HyperextAbutment.equivComp eqv e.toMonoidHom).trans
        (equivOfRepresentationEq hr))⟩

end RingEquiv

private theorem unitarizable_and_generic_at_completion
    (K : Type u) [Field K] [NumberField K] (w : FinitePlace K) (r : ℕ) :
    letI : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
    haveI : IsNonarchimedeanLocalField (w.adicCompletion K) :=
      (CompletionPadic.topologicalData w).localField
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (τ : Representation ℂ (GeneralLinear (r + 1) (w.adicCompletion K)) V),
      τ.IsIrreducible → IsSquareIntegrable τ →
        IsUnitarizable τ ∧ ∃ ψ : UnitaryAdditiveCharacter (w.adicCompletion K), Whittaker.IsGeneric ψ r τ := by
  let : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
  have : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
  intro V _ _ τ hi hs
  let F := CompletionPadic.padicField w
  let T := CompletionPadic.topologicalData w
  have hu : IsUnitarizable τ :=
    glSquareIntegrableUnitarity (CompletionPadic.residuePrime w) F T (r + 1) (Nat.succ_pos r)
      V τ hi hs
  let := CompletionPadic.padicAlgebra w
  have := CompletionPadic.padicFinite w
  have := CompletionPadic.completion_isModuleTopology w
  obtain ⟨ψ₀, -⟩ := exists_padic_unitaryAdditiveCharacter (CompletionPadic.residuePrime w)
  let ψ : UnitaryAdditiveCharacter (w.adicCompletion K) := ψ₀.tracePullback
  let A := SmoothRep.of τ hs.isAdmissible.1
  let lift := A.universeLift.{u}
  let e := A.universeLiftEquiv.{u}
  have hi' := (isIrreducible_iff_of_equiv e).mp hi
  have hs' := (isSquareIntegrable_iff_of_equiv e).mp hs
  have hu' := (isUnitarizable_iff_of_equiv e).mp hu
  exact ⟨hu, ψ, (Whittaker.isGeneric_iff_of_equiv ψ r e).mpr
    (Classification.squareIntegrableGenericity.{u, uV} F T r lift hi' hs' hu' ψ)⟩

/-- At an isomorphic local field the determinant-unit selector has the same
spectral and orbital properties. The irreducible square-integrable reference
is also unitarizable and generic there. -/
def LocalDeterminantUnitSelectorOfCompletionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (w : FinitePlace K) (r : ℕ)
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (θ : E ≃+* w.adicCompletion K), Continuous θ → Continuous θ.symm →
    letI : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space E (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
    ∀ (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure]
      (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (τ : Representation ℂ (GeneralLinear (r + 1) E) V) (hτ : IsAdmissible τ),
      τ.IsIrreducible → IsSquareIntegrable τ →
        IsUnitarizable τ ∧ (∃ ψ : UnitaryAdditiveCharacter E, Whittaker.IsGeneric ψ r τ) ∧
        ∃ φ : SchwartzBruhat (GeneralLinear (r + 1) E),
          (∀ g, φ g ≠ 0 → determinantNorm E (r + 1) g = 1) ∧
          OrbitalIntegralsVanishOffElliptic μ ⇑φ ∧ Character.distribution μ τ hτ φ ≠ 0 ∧
          SelectsUnitaryUnramifiedTwists.{v, uV, uV} τ μ φ ∧
          SelectsUnitaryUnramifiedTwists.{v, uV, uW} τ μ φ

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Precompose the reference with the inverse entrywise isomorphism, apply the
completion selector and pull its test function back. Transport the orbital
integrals along the associated isomorphisms of centralizers and quotients. -/
theorem localDeterminantUnitSelectorOfCompletion :
    LocalDeterminantUnitSelectorOfCompletionStatement.{u, v, uV, uW} := by
  intro K _ _ w r E _ _ _ _ θ hθ hθ'
  let D := w.adicCompletion K
  let : ValuativeRel D := (CompletionPadic.topologicalData w).valuativeRel
  have : IsNonarchimedeanLocalField D := (CompletionPadic.topologicalData w).localField
  let : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  let : MeasurableSpace (GeneralLinear (r + 1) D) := borel _
  have : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  have : BorelSpace (GeneralLinear (r + 1) D) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space E (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
  have := LocalFieldTopology.generalLinear_t2Space D (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace D (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace D (r + 1)
  intro μ _ V _ _ τ hτ hi hs
  let e := generalLinearRingEquiv (n := r + 1) θ hθ hθ'
  let := e.isHaarMeasure_map μ
  let τ' := τ.comp e.symm.toMonoidHom
  have hτ' := isAdmissible_comp_continuousMulEquiv τ e.symm hτ
  have hi' := (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ e.symm.toMulEquiv).2 hi
  have hs' := hs.comp_equiv e.symm
  have heq : τ'.comp e.toMonoidHom = τ := MonoidHom.ext fun g => by
    change τ (e.symm (e g)) = τ g
    rw [e.symm_apply_apply]
  obtain ⟨hu, ψ, hgen⟩ := unitarizable_and_generic_at_completion K w r V τ' hi' hs'
  obtain ⟨f, hsupp, hell, hne, hselV, hselW⟩ := generalLinearDeterminantUnitSelector.{u, uV, uW}
    K w r (μ.map e) V τ' hτ' hi' hs'
  let φ := Hecke.TestFunction.pullback e.toHomeomorph f
  refine ⟨(isUnitarizable_iff_of_equiv (equivOfRepresentationEq heq)).mp (hu.comp e.toMonoidHom),
    ⟨_, isGeneric_of_ringEquiv θ hθ hθ' τ' τ (fun g => by
      change τ g = τ (e.symm (e g))
      rw [e.symm_apply_apply]) ψ hgen⟩, φ, ?_, ?_, ?_,
    selectsUnitaryUnramifiedTwists_pullback θ hθ hθ' μ τ f hselV,
    selectsUnitaryUnramifiedTwists_pullback θ hθ hθ' μ τ f hselW⟩
  · intro g hg
    exact (determinantNorm_generalLinearRingEquiv θ hθ hθ' g).symm.trans (hsupp (e g) hg)
  · intro γ hreg hnonell μγ _ _ νγ hc
    have hchar : (e γ : Matrix (Fin (r + 1)) (Fin (r + 1)) D).charpoly =
        (γ : Matrix (Fin (r + 1)) (Fin (r + 1)) E).charpoly.map θ.toRingHom :=
      Matrix.charpoly_map γ.val θ.toRingHom
    have hreg' : IsRegularSemisimple (e γ) := by
      unfold IsRegularSemisimple
      rw [hchar]
      exact hreg.map
    have hnonell' : ¬ IsRegularElliptic (e γ) := by
      rintro ⟨_, hirr⟩
      apply hnonell
      refine ⟨hreg, ?_⟩
      rw [hchar] at hirr
      exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv θ)).mp hirr
    let eT := WeightedOrbitalEquiv.centralizerEquiv e γ
    let eQ := WeightedOrbitalEquiv.quotientEquiv e γ
    have := eT.isHaarMeasure_map μγ
    have := isMulRightInvariant_map eT μγ
    have hc' := isCompatible_map_equiv e _ _ eT (fun _ => rfl) eQ (fun _ => rfl) μ μγ νγ hc
    change orbitalIntegral γ νγ (⇑f ∘ e) = 0
    rw [← orbitalIntegral_map_quotientEquiv e γ νγ f]
    exact hell (e γ) hreg' hnonell' (μγ.map eT) (νγ.map eQ) hc'
  · rwa [distribution_pullback_to_completion e μ τ hτ hτ' f]

end Langlands.TraceFormula
