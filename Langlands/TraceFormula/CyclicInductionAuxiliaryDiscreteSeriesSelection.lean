import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.JacquetLanglands.LocalGroupChange
import Langlands.TraceFormula.CyclicInductionAuxiliaryGlobalSummand
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesSelectionTestReduction

/-! # Discrete-series selection with two inert cyclic-induction factors -/

noncomputable section

set_option autoImplicit false

universe u v uW

namespace Langlands.TraceFormula

open MeasureTheory IsDedekindDomain
open Langlands.Automorphic Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped NumberField

private local instance (R : Type*) [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _

private local instance (R : Type*) [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

private local instance {L : Type u} [Field L] [NumberField L] (w : FinitePlace L) :
    ValuativeRel (w.adicCompletion L) := (CompletionPadic.topologicalData w).valuativeRel

private local instance {L : Type u} [Field L] [NumberField L] (w : FinitePlace L) :
    IsNonarchimedeanLocalField (w.adicCompletion L) := (CompletionPadic.topologicalData w).localField

private local instance {R : Type*} [Field R] [ValuativeRel R] [TopologicalSpace R]
    [IsNonarchimedeanLocalField R] (n : ℕ) : T2Space (GeneralLinear n R) :=
  LocalFieldTopology.generalLinear_t2Space R n

private local instance {R : Type*} [Field R] [ValuativeRel R] [TopologicalSpace R]
    [IsNonarchimedeanLocalField R] (n : ℕ) : LocallyCompactSpace (GeneralLinear n R) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace R n

private local instance {R : Type*} [Field R] [ValuativeRel R] [TopologicalSpace R]
    [IsNonarchimedeanLocalField R] (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n R) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace R n

private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (AutomorphicForms L n) := Submodule.addCommGroup _
private local instance {L : Type u} [Field L] [NumberField L] {n : ℕ}
    {w : FinitePlace L} (A : LocalRealization L n w) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local selection test gives a unitary cusp with the prescribed discrete series
up to an unramified unitary twist. The same cusp detects the two inert matching
factors and the other prescribed finite factors of the global test. -/
def CyclicInductionAuxiliaryDiscreteSeriesSelectionStatement : Prop :=
  GeneralLinearDiscreteSeriesSelectionTestStatement.{u, uW, u} →
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)]
    (r d : ℕ) (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ d →
    ∀ (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary),
    χ.HasNormKernel L →
    ∀ (e₀ : L), e₀ ≠ 0 → σ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀ →
    (∀ B : Finset (FinitePlace K), ∃ p : FinitePlace K,
      p ∉ B ∧ (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal).IsPrime) →
    ∀ (B : Finset (FinitePlace K)) (p₀ : FinitePlace K) (w₀ : FinitePlacesAbove L p₀)
      (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      (θ : E ≃+* w₀.1.adicCompletion L) (hθ : Continuous θ) (hθ' : Continuous θ.symm)
      (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear (r + 1) E) W),
    τ.IsIrreducible → IsSquareIntegrable τ →
    ∀ (μG : ∀ p : FinitePlace K, Measure (FiniteLocalGL K ((r + 1) * d) p))
      [∀ p, (μG p).IsHaarMeasure]
      (μH : ∀ w : FinitePlace L, Measure (FiniteLocalGL L (r + 1) w))
      [∀ w, (μH w).IsHaarMeasure],
    ∃ (p₁ p₂ : FinitePlace K) (w₁ : FinitePlacesAbove L p₁) (w₂ : FinitePlacesAbove L p₂)
      (hw₁ : ∀ w : FinitePlacesAbove L p₁, w = w₁) (hw₂ : ∀ w : FinitePlacesAbove L p₂, w = w₂)
      (S : Finset (FinitePlace L))
      (f : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L (r + 1) w))
      (a : ArchimedeanGL.SmoothCompactKernel L (r + 1))
      (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, u} T)
      (hP : ∀ w, (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible)
      (η : (w₀.1.adicCompletion L)ˣ →* ℂˣ),
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧ p₁ ∉ B ∧ p₂ ∉ B ∧
      w₁.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w₂.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      w₀.1 ∈ S ∧ w₁.1 ∈ S ∧ w₂.1 ∈ S ∧
      IsCyclicInductionAuxiliaryFactor p₁ w₁ hw₁ b χ hχ σ e₀ (μG p₁) (μH w₁.1) (f w₁.1) ∧
      IsCyclicInductionAuxiliaryFactor p₂ w₂ hw₂ b χ hχ σ e₀ (μG p₂) (μH w₂.1) (f w₂.1) ∧
      HasNonzeroCuspidalGlobalTestTrace L r S f a ∧ HasUnitaryCentralCharacter T ∧
      (∀ w ∈ S, Character.distribution (μH w) (P.localComponent w).representation
        (hP w).2 (f w) ≠ 0) ∧
      (∀ t : (w₀.1.adicCompletion L)ˣ, Valued.v (t : w₀.1.adicCompletion L) = 1 → η t = 1) ∧
      (∀ t, ‖(η t : ℂ)‖ = 1) ∧
      Nonempty ((twist (η.comp GeneralLinear.determinant)
        (τ.comp (generalLinearRingEquiv θ hθ hθ').symm.toMonoidHom)).Equiv
        (P.localComponent w₀.1).representation)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Discrete-series selection with an archimedean kernel from a prescribed class `A`: if for
every point of `GL_{r+1}(L_∞)` some kernel in `A` takes nonnegative real values and has positive
real part there, then the selecting global test can be taken with its archimedean kernel in `A`.
-/
def CyclicInductionAuxiliaryKernelDiscreteSeriesSelectionStatement : Prop :=
  GeneralLinearDiscreteSeriesSelectionTestStatement.{u, uW, u} →
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)]
    (r d : ℕ) (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ d →
    ∀ (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary),
    χ.HasNormKernel L →
    ∀ (e₀ : L), e₀ ≠ 0 → σ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀ →
    (∀ B : Finset (FinitePlace K), ∃ p : FinitePlace K,
      p ∉ B ∧ (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal).IsPrime) →
    ∀ (B : Finset (FinitePlace K)) (p₀ : FinitePlace K) (w₀ : FinitePlacesAbove L p₀)
      (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      (θ : E ≃+* w₀.1.adicCompletion L) (hθ : Continuous θ) (hθ' : Continuous θ.symm)
      (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear (r + 1) E) W),
    τ.IsIrreducible → IsSquareIntegrable τ →
    ∀ (μG : ∀ p : FinitePlace K, Measure (FiniteLocalGL K ((r + 1) * d) p))
      [∀ p, (μG p).IsHaarMeasure]
      (μH : ∀ w : FinitePlace L, Measure (FiniteLocalGL L (r + 1) w))
      [∀ w, (μH w).IsHaarMeasure]
      (A : ArchimedeanGL.SmoothCompactKernel L (r + 1) → Prop),
    (∀ g₀ : InfiniteAdelicGL L (r + 1), ∃ a : ArchimedeanGL.SmoothCompactKernel L (r + 1),
      A a ∧ (∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap L (r + 1) a g)) ∧
        0 < (ArchimedeanGL.kernelToContinuousMap L (r + 1) a g₀).re) →
    ∃ (p₁ p₂ : FinitePlace K) (w₁ : FinitePlacesAbove L p₁) (w₂ : FinitePlacesAbove L p₂)
      (hw₁ : ∀ w : FinitePlacesAbove L p₁, w = w₁) (hw₂ : ∀ w : FinitePlacesAbove L p₂, w = w₂)
      (S : Finset (FinitePlace L))
      (f : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L (r + 1) w))
      (a : ArchimedeanGL.SmoothCompactKernel L (r + 1))
      (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, u} T)
      (hP : ∀ w, (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible)
      (η : (w₀.1.adicCompletion L)ˣ →* ℂˣ),
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧ p₁ ∉ B ∧ p₂ ∉ B ∧
      w₁.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w₂.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      w₀.1 ∈ S ∧ w₁.1 ∈ S ∧ w₂.1 ∈ S ∧
      IsCyclicInductionAuxiliaryFactor p₁ w₁ hw₁ b χ hχ σ e₀ (μG p₁) (μH w₁.1) (f w₁.1) ∧
      IsCyclicInductionAuxiliaryFactor p₂ w₂ hw₂ b χ hχ σ e₀ (μG p₂) (μH w₂.1) (f w₂.1) ∧
      A a ∧ HasNonzeroCuspidalGlobalTestTrace L r S f a ∧ HasUnitaryCentralCharacter T ∧
      (∀ w ∈ S, Character.distribution (μH w) (P.localComponent w).representation
        (hP w).2 (f w) ≠ 0) ∧
      (∀ t : (w₀.1.adicCompletion L)ˣ, Valued.v (t : w₀.1.adicCompletion L) = 1 → η t = 1) ∧
      (∀ t, ‖(η t : ℂ)‖ = 1) ∧
      Nonempty ((twist (η.comp GeneralLinear.determinant)
        (τ.comp (generalLinearRingEquiv θ hθ hθ').symm.toMonoidHom)).Equiv
        (P.localComponent w₀.1).representation)

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply local discrete-series selection to the summand detected by the kernel-class global
test. -/
theorem cyclicInductionAuxiliaryKernelDiscreteSeriesSelection :
    CyclicInductionAuxiliaryKernelDiscreteSeriesSelectionStatement.{u, v, uW} := by
  intro hsel K L _ _ _ _ _ _ _ r d σ hσ b χ hχ hnorm e₀ he₀ heig hInert B p₀ w₀
    E _ _ _ _ θ hθ hθ' W _ _ τ hI hsq μG _ μH _ A hA
  let e := generalLinearRingEquiv (n := r + 1) θ hθ hθ'
  let τ₀ : Representation ℂ (FiniteLocalGL L (r + 1) w₀.1) W := τ.comp e.symm.toMonoidHom
  have hτ₀I : τ₀.IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ e.symm.toMulEquiv).2 hI
  have hτ₀sq : IsSquareIntegrable τ₀ := hsq.comp_equiv e.symm
  obtain ⟨f₀, hdetect, hwindow⟩ :=
    hsel L w₀.1 r W τ₀ hτ₀sq.isAdmissible hτ₀I hτ₀sq
  obtain ⟨p₁, p₂, w₁, w₂, hw₁, hw₂, S, f, a, h01, h02, h12, hp₁, hp₂, hr₁, hr₂,
      hw₀S, hw₁S, hw₂S, hf₀, haux₁, haux₂, haA, htrace⟩ :=
    cyclicInductionAuxiliaryKernelGlobalTest K L r d σ hσ b χ hχ hnorm e₀ he₀ heig hInert
      B p₀ w₀ f₀ hwindow μG μH A hA
  obtain ⟨T, P, hP, hT, hloc⟩ := cyclicInductionAuxiliaryGlobalSummand.{u, u} L r S f a htrace
  have hdist (w : FinitePlace L) (hw : w ∈ S) :
      Character.distribution (μH w) (P.localComponent w).representation (hP w).2 (f w) ≠ 0 := by
    obtain ⟨μ, hμ, h⟩ := hloc w hw
    let := hμ
    let := LocalFieldTopology.generalLinear_secondCountableTopology (w.adicCompletion L) (r + 1)
    exact DiscreteSeriesSelection.distribution_ne_zero_of_haar μ (μH w) _ (hP w).2 (f w) h
  have hdist₀ := hdist w₀.1 hw₀S
  rw [hf₀] at hdist₀
  have hunit : IsUnitarizable (P.localComponent w₀.1).representation :=
    cuspidalUnitaryLocalUnitarity L r T hT P w₀.1 (hP w₀.1).1 (hP w₀.1).2
  have hgen := P.exists_generic_at_completion hT w₀.1 (hP w₀.1).1 (hP w₀.1).2
  obtain ⟨η, hη, hηunit, hiso⟩ :=
    hdetect _ (P.localComponent w₀.1).representation (hP w₀.1).2 (hP w₀.1).1
      hunit hgen (μH w₀.1) hdist₀
  exact ⟨p₁, p₂, w₁, w₂, hw₁, hw₂, S, f, a, T, P, hP, η, h01, h02, h12, hp₁, hp₂, hr₁, hr₂,
    hw₀S, hw₁S, hw₂S, haux₁, haux₂, haA, htrace, hT, hdist, hη, hηunit, hiso⟩

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the kernel-class selection with all smooth compactly supported kernels. -/
theorem cyclicInductionAuxiliaryDiscreteSeriesSelection :
    CyclicInductionAuxiliaryDiscreteSeriesSelectionStatement.{u, v, uW} := by
  intro hsel K L _ _ _ _ _ _ _ r d σ hσ b χ hχ hnorm e₀ he₀ heig hInert B p₀ w₀
    E _ _ _ _ θ hθ hθ' W _ _ τ hI hsq μG _ μH _
  obtain ⟨p₁, p₂, w₁, w₂, hw₁, hw₂, S, f, a, T, P, hP, η, h01, h02, h12, hp₁, hp₂, hr₁, hr₂,
      hw₀S, hw₁S, hw₂S, haux₁, haux₂, -, htrace, hT, hdist, hη, hηunit, hiso⟩ :=
    cyclicInductionAuxiliaryKernelDiscreteSeriesSelection hsel K L r d σ hσ b χ hχ hnorm e₀ he₀
      heig hInert B p₀ w₀ E θ hθ hθ' W τ hI hsq μG μH (fun _ => True) fun g₀ => by
        obtain ⟨a, ha_nn, ha_pos⟩ := exists_nonneg_kernel_pos L (r + 1) g₀
        exact ⟨a, trivial, ha_nn, ha_pos⟩
  exact ⟨p₁, p₂, w₁, w₂, hw₁, hw₂, S, f, a, T, P, hP, η, h01, h02, h12, hp₁, hp₂, hr₁, hr₂,
    hw₀S, hw₁S, hw₂S, haux₁, haux₂, htrace, hT, hdist, hη, hηunit, hiso⟩

end Langlands.TraceFormula
