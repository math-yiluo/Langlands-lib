import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalizationStatement
import Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationProof
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.CuspidalAllLocalIrreduciblePresentationProof
import Langlands.Automorphic.CuspidalPresentationUniverse
import Langlands.BaseChange.PseudoCoefficientExistenceReduction
import Langlands.BaseChange.SigmaDiscreteSeriesRingTransport
import Langlands.BaseChange.SquareIntegrableNotInduced
import Langlands.Global.GlobalPlaceTopologyFacts
import Langlands.Representation.Twist.AlgebraProof

/-!
# Ordinary discrete-series globalization from the degree-one specialization

The twisted globalization theorem for the identity extension gives the ordinary
globalization. The tensor factor at the selected place is identified with the
completion, and the prescribed local comparison uses the trivial twist.
-/

noncomputable section

namespace Langlands.TraceFormula

open IsDedekindDomain
open NumberField (RingOfIntegers)
open Langlands.Automorphic Langlands.BaseChange Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u uV uQ

private local instance {K : Type u} [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) :=
  Submodule.addCommGroup _
private local instance {K : Type u} [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) :=
  Submodule.addCommGroup _
private local instance {K : Type u} [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) :=
  Submodule.addCommGroup _
private local instance {K : Type u} [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) :=
  Submodule.addCommGroup _
private local instance {K : Type u} [Field K] [NumberField K] {n : ℕ} {v : FinitePlace K}
    (L : LocalRealization K n v) : AddCommGroup L.Space :=
  Submodule.addCommGroup _

private theorem selfExtension_split (K A : Type*) [Field K] [CommRing A] [Algebra K A] :
    IsCyclicShiftSplit K K A (1 : K ≃ₐ[K] K) 1 := by
  let e : A ≃ₐ[A] (Fin 1 → A) := AlgEquiv.ofBijective (Algebra.ofId A (Fin 1 → A))
    ⟨fun _ _ h => congrFun h 0, fun f => ⟨f 0, funext fun i => by
      rw [Subsingleton.elim i (0 : Fin 1)]
      rfl⟩⟩
  refine ⟨(Algebra.TensorProduct.rid K A A).trans e, fun y => ?_⟩
  have h : Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (1 : K ≃ₐ[K] K) =
      AlgEquiv.refl := Algebra.TensorProduct.congr_refl
  rw [h]
  funext i
  rw [Subsingleton.elim (finRotate 1 i) i]
  rfl

private theorem ringOfIntegers_algebraMap_self (K : Type u) [Field K] [NumberField K] :
    @algebraMap (RingOfIntegers K) (RingOfIntegers K) _ _
        (NumberField.inst_ringOfIntegersAlgebra K K) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  apply RingOfIntegers.coe_injective
  rfl

private abbrev selfPlaceAbove {K : Type u} [Field K] [NumberField K] (v : FinitePlace K) :
    FinitePlacesAbove K v :=
  ⟨v, ⟨by rw [Ideal.under_def, ringOfIntegers_algebraMap_self, Ideal.comap_id]⟩⟩

private theorem selfPlaceAbove_unique {K : Type u} [Field K] [NumberField K] (v : FinitePlace K)
    (w : FinitePlacesAbove K v) : w = selfPlaceAbove v := by
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  simpa only [Ideal.under_def, ringOfIntegers_algebraMap_self, Ideal.comap_id] using w.2.over.symm

private theorem completionMap_selfPlaceAbove {K : Type u} [Field K] [NumberField K]
    (v : FinitePlace K) :
    @FiniteExtension.completionMap K K _ _ _ _ (Algebra.id K) v v (selfPlaceAbove v).2 =
      RingHom.id _ := by
  apply RingHom.ext
  intro x
  have h := (HeightOneSpectrum.denseRange_algebraMap K v).equalizer
    (@FiniteExtension.continuous_completionMap K K _ _ _ _ (Algebra.id K)
      v v (selfPlaceAbove v).2) continuous_id
    (by
      funext a
      simp only [Function.comp_apply,
        @FiniteExtension.completionMap_coe K K _ _ _ _ (Algebra.id K) v v (selfPlaceAbove v).2,
        Algebra.algebraMap_self, RingHom.id_apply, id_eq])
  exact congrFun h x

set_option maxHeartbeats 2000000 in
/-- Ordinary globalization of a discrete series, using twisted globalization with `E = K`
and the identity automorphism. -/
theorem generalLinearDiscreteSeriesGlobalizationOfTwisted :
    GeneralLinearDiscreteSeriesGlobalizationStatement.{u, uV, uQ} := by
  classical
  intro K _ _ _ v₀ v₁ v₂ h01 h02 h12 r _ V _ _ ρ _ hI hsq
  have : Infinite (FinitePlace K) := numberField_finitePlaces_infinite K
  obtain ⟨v₃, hv₃⟩ := Infinite.exists_notMem_finset ({v₀, v₁, v₂} : Finset (FinitePlace K))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₃
  let A := v₀.adicCompletion K
  let : ValuativeRel A := (CompletionPadic.topologicalData v₀).valuativeRel
  have : IsNonarchimedeanLocalField A := (CompletionPadic.topologicalData v₀).localField
  let : TopologicalSpace (A ⊗[K] K) := moduleTopology A (A ⊗[K] K)
  have : IsModuleTopology A (A ⊗[K] K) := ⟨rfl⟩
  have : IsTopologicalRing (A ⊗[K] K) := IsModuleTopology.isTopologicalRing A _
  let e := Algebra.TensorProduct.rid K A A
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  let g := generalLinearRingEquiv (n := r + 1) e.toRingEquiv he he'
  let σ : (A ⊗[K] K) ≃ₐ[A] (A ⊗[K] K) :=
    Algebra.TensorProduct.congr AlgEquiv.refl (1 : K ≃ₐ[K] K)
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have hσ : ∀ x, e.toRingEquiv (σ x) = (1 : A ≃ₐ[A] A) (e.toRingEquiv x) := by
    have h : σ = AlgEquiv.refl := Algebra.TensorProduct.congr_refl
    intro x
    rw [h]
    rfl
  have hρ := isSigmaDiscreteSeries_one_of_isSquareIntegrable squareIntegrableNotInduced hI hsq
  have hρ' : IsSigmaDiscreteSeries σ (r + 1) (ρ.comp g.toMonoidHom) :=
    hρ.comp_generalLinearRingEquiv e.toRingEquiv he he' hσ
  obtain ⟨S, P, hU, -, hS₁, hS₂, -, -, ⟨f⟩⟩ :=
    sigmaDiscreteTwistedGlobalization.{u, u, uV, uQ} K K 1 1 (isCyclicAlgebra_one (F := K))
      (fun v => selfExtension_split K v.Completion) v₀ (selfPlaceAbove v₀)
      (selfPlaceAbove_unique v₀) v₁ v₂ v₃ h12 (Ne.symm hv₃.2.1)
      (Ne.symm hv₃.2.2) h01.symm h02.symm hv₃.1
      (selfExtension_split K (v₁.adicCompletion K)) (selfExtension_split K (v₂.adicCompletion K))
      (selfExtension_split K (v₃.adicCompletion K)) r V (ρ.comp g.toMonoidHom) hρ'
  have hg : Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove K v₀ => q.1.adicCompletion K)
          (selfPlaceAbove v₀)).comp (finiteTensorMap v₀).toRingHom) = g.toMonoidHom := by
    apply MonoidHom.ext
    intro m
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change finiteTensorMap v₀ (m i j) (selfPlaceAbove v₀) = e (m i j)
    obtain ⟨x, hx⟩ := e.symm.surjective (m i j)
    rw [← hx, e.apply_symm_apply]
    change finiteTensorMap v₀ (x ⊗ₜ[K] (1 : K)) (selfPlaceAbove v₀) = x
    simp only [finiteTensorMap_tmul, completionMap_selfPlaceAbove, RingHom.id_apply,
      map_one, mul_one]
  have f' : Representation.Equiv (ρ.comp g.toMonoidHom)
      ((P.localComponent v₀).representation.comp g.toMonoidHom) := by
    simpa only [hg] using f.symm
  have eP := equivOfCompSurjective g.toMonoidHom g.surjective f'
  obtain ⟨D₀, hD₀⟩ := cuspidalAllLocalIrreduciblePresentationExistence K r S P
  obtain ⟨D, hD⟩ := D₀.exists_small.{u, u, uQ} hD₀
  have hS (v : FinitePlace K) (h : (P.localComponent v).IsSupercuspidal) :
      (D.localComponent v).IsSupercuspidal := by
    have hi : (P.localComponent v).IsIrreducible := by
      obtain ⟨hi, -, -⟩ := h
      exact hi
    have hEq : (P.localComponent v).isoClass = (D.localComponent v).isoClass :=
      ((P.localComponent v).isoClass_eq_iff (D.localComponent v)).mpr
        (P.nonempty_localComponent_equiv D v hi (hD v).1)
    exact LocalRealization.IsSupercuspidal.of_isoClass_eq
      (S := P.localComponent v) (T := D.localComponent v) hEq h
  have hPI₀ : (P.localComponent v₀).IsIrreducible :=
    (Langlands.isIrreducible_iff_of_equiv eP).mp hI
  have hPD : Nonempty ((P.localComponent v₀).representation.Equiv
      (D.localComponent v₀).representation) :=
    P.nonempty_localComponent_equiv D v₀ hPI₀ (hD v₀).1
  let fD := Classical.choice hPD
  refine ⟨S, D, hU, hD, hS v₁ (hS₁ (selfPlaceAbove v₁)), hS v₂ (hS₂ (selfPlaceAbove v₂)),
    1, ?_, ?_, ?_⟩
  · intro t ht
    rfl
  · intro t
    change ‖(1 : ℂ)‖ = 1
    exact norm_one
  · change Nonempty ((twist 1 ρ).Equiv (D.localComponent v₀).representation)
    rw [twist_one]
    exact ⟨eP.trans fD⟩

end Langlands.TraceFormula
