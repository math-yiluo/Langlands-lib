import Langlands.BaseChange.SplitPlaceNormalizedHaar
import Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishing
import Langlands.TraceFormula.MatchedFiniteTestInsertion

/-! # Matched finite test arrays at a split place -/

noncomputable section

universe u uV

open MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : FinitePlace K) (σ : L ≃ₐ[K] L) (m : ℕ)

local notation "Fv" => p.adicCompletion K
local notation "Ev" => LocalBaseChangeAlgebra K L (Sum.inr p)
local notation "W" => FinitePlacesAbove L p

private local instance : TopologicalSpace (Fv ⊗[K] L) :=
  LocalBaseChangeAlgebra.topologicalSpace K L (.inr p)
private local instance : IsModuleTopology Fv (Fv ⊗[K] L) := ⟨rfl⟩
private local instance : IsTopologicalRing (Fv ⊗[K] L) :=
  IsModuleTopology.isTopologicalRing Fv _
private local instance : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance : Module.Finite Fv Ev := LocalBaseChangeAlgebra.moduleFinite K L (.inr p)
private local instance : IsModuleTopology Fv Ev := LocalBaseChangeAlgebra.isModuleTopology K L (.inr p)
private local instance : ValuativeRel Fv := FiniteCompletion.valuativeRel p
private local instance : IsNonarchimedeanLocalField Fv := FiniteCompletion.isNonarchimedeanLocalField p
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

/-- Split coordinates with their place labels and the cyclic action. -/
structure CyclicSplitFiniteCoordinates where
  place : Fin (m + 1) ≃ W
  algebraEquiv : (Fv ⊗[K] L) ≃ₐ[Fv] (Fin (m + 1) → Fv)
  component (x : Fv ⊗[K] L) (i : Fin (m + 1)) :
    finiteTensorMap p x (place i) = algebraMap Fv ((place i).1.adicCompletion L) (algebraEquiv x i)
  shift (x : Fv ⊗[K] L) :
    algebraEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl : Fv ≃ₐ[Fv] Fv) σ x) =
      splitCyclicShift Fv (m + 1) (algebraEquiv x)

/-- The actual completion maps enumerate any splitting with the cyclic shift. -/
theorem nonempty_cyclicSplitFiniteCoordinates (hs : IsCyclicShiftSplit K L Fv σ (m + 1)) :
    Nonempty (CyclicSplitFiniteCoordinates K L p σ m) := by
  obtain ⟨index, Θ, hindex, hΘ⟩ := splitPlaceCompletionCoordinates K L p σ (m + 1) hs
  exact ⟨⟨index, Θ, hindex, hΘ⟩⟩

variable [FiniteDimensional K L] (n : ℕ) (X : CyclicSplitFiniteCoordinates K L p σ m)

local notation "G" => GeneralLinear n Fv
local notation "GE" => GeneralLinear n Ev
local notation "μF" => finiteIntegralHaar K n p
local notation "μE" => finiteWeilProductHaar K L n p
local notation "μs" => Measure.map (Matrix.GeneralLinearGroup.map X.algebraEquiv.toRingHom (n := Fin n)) μE

private local instance : T2Space G := LocalFieldTopology.generalLinear_t2Space Fv n
private local instance : LocallyCompactSpace G := LocalFieldTopology.generalLinear_locallyCompactSpace Fv n
private local instance : TotallyDisconnectedSpace G :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv n
private local instance : T2Space GE := generalLinear_t2Space_of_finite Fv Ev n
private local instance : T2Space (GeneralLinear n (Fv ⊗[K] L)) := by
  change T2Space GE
  infer_instance

/-- The normalized measures agree in split coordinates. -/
theorem CyclicSplitFiniteCoordinates.isSplitProductHaar : IsSplitProductHaar μF μs :=
  (splitPlaceNormalizedHaar.{u} K L p n (m + 1) X.place X.algebraEquiv X.component μE rfl).2

private local instance : (μs).IsHaarMeasure := by
  have hmap : μs = Measure.map (splitCoordinatesGLEquiv p X.algebraEquiv n) μE :=
    congrArg (Measure.map · μE) (funext fun g => (splitCoordinatesGLEquiv_apply p X.algebraEquiv g).symm)
  rw [hmap]
  exact (splitCoordinatesGLEquiv p X.algebraEquiv n).isHaarMeasure_map μE

/-- A matched upper tensor for a lower test `f`, with the consequences of vanishing
constant terms or elliptic support recorded for the actual completion tests. -/
structure CyclicSplitFiniteTest (f : SchwartzBruhat G) where
  factors : Fin (m + 1) → SchwartzBruhat G
  upper : ∀ w : W, SchwartzBruhat (FiniteLocalGL L n w.1)
  matched : IsSplitPlaceMatchedArray p σ X.place X.algebraEquiv μF μE f factors upper
    (finiteWeilProductTest K L n p upper)
  cusp : HasVanishingConstantTerms (f : G → ℂ) →
    HasVanishingConstantTerms (upper (X.place 0) : FiniteLocalGL L n (X.place 0).1 → ℂ)
  elliptic : IsEllipticSupported (f : G → ℂ) →
    IsSigmaEllipticSupported (F := Fv) (localGalois K L σ (.inr p)) (m + 1)
      (finiteWeilProductTest K L n p upper)

private def splitFiniteTest_of_tensor (f : SchwartzBruhat G) (M : SplitMatchedTensor μF μs f) :
    CyclicSplitFiniteTest K L p σ m n X f := by
  obtain ⟨hA, hC, hE⟩ := isSplitPlaceMatchedArray_of_splitMatchedTensor p σ X.place X.algebraEquiv
    X.component X.shift μF μE f M
  let a (w : W) := completedInclusionTest p w
    (algebraMap_surjective_of_coordinates p X.place X.algebraEquiv X.component w) (M.factors (X.place.symm w))
  have heq : finiteWeilProductTest K L n p a = splitGroupedTest p X.algebraEquiv M.test := by
    ext g
    change (∏ w : W, a w (finiteTensorGLCoordinates K L p n g w)) = _
    rw [hA.2.2.2.1]
    simp only [finiteWeilMatrixCoordinates_apply]
    rfl
  refine ⟨M.factors, a, ?_, hC (X.place 0) rfl, ?_⟩
  · rw [heq]
    exact hA
  · intro hf
    rw [heq]
    exact hE hf

/-- Every lower test at a split place has a matched upper array, formed by
padding with compact open units in the split coordinates. -/
theorem nonempty_cyclicSplitFiniteTest (f : SchwartzBruhat G) :
    Nonempty (CyclicSplitFiniteTest K L p σ m n X f) := by
  obtain ⟨ψ, hfirst, hconv, hcon, hell⟩ := splitMatchingUnitPadding Fv n m μF μs
    (CyclicSplitFiniteCoordinates.isSplitProductHaar K L p σ m n X) f
  have htest := splitTensorCuspForm Fv n (m + 1) ψ
  let M : SplitMatchedTensor μF μs f :=
    ⟨ψ, ⟨_, htest.1⟩, hfirst, fun _ => rfl, hconv, hcon,
      fun hf => htest.2 0 (hfirst.symm ▸ hf), hell⟩
  exact ⟨splitFiniteTest_of_tensor K L p σ m n X f M⟩

/-- Both auxiliary trace-formula tests can be chosen at a lower supercuspidal
factor. Each gives a nonzero trace against that factor. -/
def CyclicSplitFiniteAuxiliaryTestsStatement : Prop :=
  0 < n → ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (hπ : GeneralLinear.IsSupercuspidal π), π.IsIrreducible →
    (∃ f : SchwartzBruhat G, Nonempty (CyclicSplitFiniteTest K L p σ m n X f) ∧
      HasVanishingConstantTerms (f : G → ℂ) ∧ Character.distribution μF π hπ.1 f = 1) ∧
    (∃ f : SchwartzBruhat G, Nonempty (CyclicSplitFiniteTest K L p σ m n X f) ∧
      IsEllipticSupported (f : G → ℂ) ∧ Character.distribution μF π hπ.1 f ≠ 0)

theorem cyclicSplitFiniteAuxiliaryTests : CyclicSplitFiniteAuxiliaryTestsStatement.{u,uV} K L p σ m n X := by
  intro hn V _ _ π hπ hirr
  let : CharZero Fv := charZero_of_injective_algebraMap (algebraMap K Fv).injective
  have H := splitSupercuspidalAuxiliaryTests.{u, uV} Fv n m hn μF μs
    (CyclicSplitFiniteCoordinates.isSplitProductHaar K L p σ m n X) V π hπ hirr
  obtain ⟨f, ⟨M⟩, hf, htr⟩ := H.1
  obtain ⟨g, ⟨N⟩, hg, htr'⟩ := H.2 twistedSupercuspidalEllipticNonvanishing
  exact ⟨⟨f, ⟨splitFiniteTest_of_tensor K L p σ m n X f M⟩, hf, htr⟩,
    ⟨g, ⟨splitFiniteTest_of_tensor K L p σ m n X g N⟩, hg, htr'⟩⟩

/-- The split upper tensor provides a finite local test pair for normalized Haar data. -/
def CyclicSplitFiniteTest.toPair {r : ℕ} (H : CyclicLocalHaarData K L (r + 1))
    (hH : H.base (.inr p) = finiteIntegralHaar K (r + 1) p ∧
      H.upper (.inr p) = finiteWeilProductHaar K L (r + 1) p)
    {f : SchwartzBruhat (GeneralLinear (r + 1) Fv)}
    (A : CyclicSplitFiniteTest K L p σ m (r + 1) X f) : CyclicFiniteTestPair K L r σ (m + 1) H p :=
  ⟨f, A.upper, by rw [hH.1, hH.2]; exact A.matched.2.2.2.2.2⟩

end Langlands.TraceFormula
