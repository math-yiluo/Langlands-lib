import Langlands.TraceFormula.CyclicTraceLocalHaar
import Langlands.HarmonicAnalysis.SchwartzBruhatLocalizedTensor
import Langlands.BaseChange.RegularTransfer
import Langlands.BaseChange.TwistedTraceRegularNonvanishingStatement

/-! # A concordant finite tensor test detected by a twisted trace -/

noncomputable section

universe u w

open MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.Hecke
open scoped NumberField

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ) (v : FinitePlace K)

section Local

local notation "Fv" => v.adicCompletion K
local notation "Ev" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "Q" => FinitePlacesAbove L v
local notation "PF" => GeneralLinear n Fv
local notation "PE" => GeneralLinear n Ev

private local instance regularFiniteTensor_algebra : Algebra Fv Ev :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance regularFiniteTensor_moduleTopology : IsModuleTopology Fv Ev :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)

/-- The tensor of actual finite-place tests above a single base place, read on the
completed local algebra. -/
abbrev finiteWeilProductTest (a : ∀ q : Q, SchwartzBruhat (FiniteLocalGL L n q.1)) :
    SchwartzBruhat PE :=
  TestFunction.pullback (finiteTensorGLCoordinates K L v n).toHomeomorph (SchwartzBruhat.piTensor a)

/-- At a place with one extension place, any test on the completed local algebra is the
product test of a single actual completion factor. -/
theorem exists_finiteWeilProductTest_eq_of_unique (q : Q) (hq : ∀ q' : Q, q' = q)
    (f : SchwartzBruhat PE) :
    ∃ a : ∀ q' : Q, SchwartzBruhat (FiniteLocalGL L n q'.1), finiteWeilProductTest K L n v a = f := by
  classical
  let : Unique Q := ⟨⟨q⟩, hq⟩
  let p : (∀ q' : Q, FiniteLocalGL L n q'.1) ≃ₜ FiniteLocalGL L n q.1 :=
    { toEquiv := Equiv.piUnique _
      continuous_toFun := continuous_apply q
      continuous_invFun := continuous_pi fun j => by
        have h := hq j
        subst j
        exact continuous_id }
  let c := (finiteTensorGLCoordinates K L v n).toHomeomorph.trans p
  let b := TestFunction.pullback c.symm f
  let a (j : Q) : SchwartzBruhat (FiniteLocalGL L n j.1) := (hq j).symm ▸ b
  refine ⟨a, ?_⟩
  ext x
  change (∏ j, a j (finiteTensorGLCoordinates K L v n x j)) = f x
  rw [Fintype.prod_unique]
  change a q (finiteTensorGLCoordinates K L v n x q) = f x
  have ha : a q = b := by simp only [a]
  rw [ha]
  change f (c.symm (c x)) = f x
  rw [Homeomorph.symm_apply_apply]

variable (σ : L ≃ₐ[K] L) (l : ℕ)

local notation "τv" => (localGalois K L σ (Sum.inr v) : Ev ≃ₐ[Fv] Ev)

/-- A nonzero value of a linear functional on a σ-regularly supported test at a finite
place yields a concordant pair with a pure upper tensor and the same support restriction. -/
def RegularMatchedFiniteTensorStatement : Prop :=
  IsCyclicAlgebra σ l →
  ∀ (μF : Measure PF) (μE : Measure PE), μF.IsHaarMeasure → μE.IsHaarMeasure →
  ∀ (D : SchwartzBruhat PE →ₗ[ℂ] ℂ) (f : SchwartzBruhat PE),
    IsSigmaRegularSupported (F := Fv) τv l f → D f ≠ 0 →
    ∃ (a : ∀ q : Q, SchwartzBruhat (FiniteLocalGL L n q.1)) (g : SchwartzBruhat PF),
      Function.support (finiteWeilProductTest K L n v a) ⊆ Function.support f ∧
      IsRegularSupported g ∧
      AreConcordant (F := Fv) τv l μF μE (finiteWeilProductTest K L n v a) g ∧
      D (finiteWeilProductTest K L n v a) ≠ 0

theorem regularMatchedFiniteTensor : RegularMatchedFiniteTensorStatement K L n v σ l := by
  intro hσ μF μE hF hE D f hf hne
  let : ValuativeRel Fv := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField Fv := FiniteCompletion.isNonarchimedeanLocalField v
  let : CharZero Fv := charZero_of_injective_algebraMap (algebraMap K Fv).injective
  let : μF.IsHaarMeasure := hF
  let : μE.IsHaarMeasure := hE
  let : ∀ q : Q, T2Space (FiniteLocalGL L n q.1) := fun q => by
    let := FiniteCompletion.valuativeRel q.1
    let := FiniteCompletion.isNonarchimedeanLocalField q.1
    exact LocalFieldTopology.generalLinear_t2Space (q.1.adicCompletion L) n
  let c := (finiteTensorGLCoordinates K L v n).toHomeomorph
  let P := TestFunction.pullback c
  let f' := TestFunction.pullback c.symm f
  have hp : P f' = f := by
    ext x
    exact congrArg f (c.symm_apply_apply x)
  obtain ⟨a, hsub, ha⟩ := SchwartzBruhat.schwartzBruhatLocalizedTensor
    (D.comp P.toLinearMap) f' (by
      change D (P f') ≠ 0
      rwa [hp])
  let φ := finiteWeilProductTest K L n v a
  have hφ : Function.support φ ⊆ Function.support f := by
    intro x hx
    have hx' : SchwartzBruhat.piTensor a (c x) ≠ 0 := hx
    have hs : f (c.symm (c x)) ≠ 0 := hsub hx'
    change f x ≠ 0
    simpa only [c.symm_apply_apply] using hs
  let τ : Ev ≃ₐ[Fv] Ev := localGalois K L σ (.inr v)
  have hτ : IsCyclicAlgebra τ l := isCyclicAlgebra_localGalois K L σ l (.inr v) hσ
  have hreg : IsSigmaRegularSupported τ l φ := fun x hx => hf x (hφ hx)
  obtain ⟨g, hg, hmatch⟩ := (regularTransfer Fv Ev τ l n hτ μF μE).1 φ hreg
  exact ⟨a, g, hφ, hg, hmatch, ha⟩

private local instance regularFiniteTensor_moduleFinite : Module.Finite Fv Ev :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr v)

private local instance regularFiniteTensor_upperT2 : T2Space PE := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_t2Space_of_finite Fv Ev n

private local instance regularFiniteTensor_upperLC : LocallyCompactSpace PE := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_locallyCompactSpace_of_finite Fv Ev n

private local instance regularFiniteTensor_upperTD : TotallyDisconnectedSpace PE := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_totallyDisconnectedSpace_of_finite Fv Ev n

/-- The σ-regular nonvanishing input supplies a concordant finite tensor test with
nonzero twisted trace. The pure tensor selection is valid at split places as well. -/
theorem exists_regularMatchedFiniteTensor_twistedDistribution_ne_zero
    (hNV : TwistedTraceRegularNonvanishingStatement.{u, u, w}) (hσ : IsCyclicAlgebra σ l)
    {V : Type w} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ PE V)
    (hρ : IsAdmissible ρ) (hI : ρ.IsIrreducible)
    (A : SigmaIntertwiner τv n ρ)
    (μF : Measure PF) [μF.IsHaarMeasure] (μE : Measure PE) [μE.IsHaarMeasure] :
    ∃ (a : ∀ q : Q, SchwartzBruhat (FiniteLocalGL L n q.1)) (g : SchwartzBruhat PF),
      IsSigmaRegularSupported (F := Fv) τv l (finiteWeilProductTest K L n v a) ∧
      IsRegularSupported g ∧
      AreConcordant (F := Fv) τv l μF μE (finiteWeilProductTest K L n v a) g ∧
      twistedDistribution μE ρ hρ A.toLinearMap (finiteWeilProductTest K L n v a) ≠ 0 := by
  let : ValuativeRel Fv := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField Fv := FiniteCompletion.isNonarchimedeanLocalField v
  let : CharZero Fv := charZero_of_injective_algebraMap (algebraMap K Fv).injective
  let τ : Ev ≃ₐ[Fv] Ev := localGalois K L σ (.inr v)
  have hτ : IsCyclicAlgebra τ l := isCyclicAlgebra_localGalois K L σ l (.inr v) hσ
  obtain ⟨f, hf, hne⟩ := hNV Fv Ev τ l n hτ ρ hρ hI A μE
  obtain ⟨a, g, hs, hg, hm, hd⟩ := regularMatchedFiniteTensor K L n v σ l hσ
    μF μE inferInstance inferInstance (twistedDistribution μE ρ hρ A.toLinearMap) f hf hne
  exact ⟨a, g, fun x hx => hf x (hs hx), hg, hm, hd⟩

end Local

section Reindex

variable (s : Finset (FinitePlace K))

/-- Assemble groups of upper tests indexed by base places into one family indexed by
extension places. -/
def upperFiniteTestFamily
    (a : ∀ p : s, ∀ q : FinitePlacesAbove L p.1, SchwartzBruhat (FiniteLocalGL L n q.1)) :
    ∀ q : numberFieldExceptionalPreimage (L := L) s, SchwartzBruhat (FiniteLocalGL L n q.1) :=
  fun q => a ⟨q.1.under (NumberField.RingOfIntegers K),
    (mem_numberFieldExceptionalPreimage s q.1).mp q.2⟩ ⟨q.1, inferInstance⟩

omit [FiniteDimensional K L] in
@[simp]
theorem upperFiniteTestFamily_apply
    (a : ∀ p : s, ∀ q : FinitePlacesAbove L p.1, SchwartzBruhat (FiniteLocalGL L n q.1))
    (p : s) (q : FinitePlacesAbove L p.1) :
    upperFiniteTestFamily K L n s a (finitePreimagePlace K L s p q) = a p q := by
  rcases p with ⟨v, hv⟩
  rcases q with ⟨q, hq⟩
  let := hq
  have he : q.under (NumberField.RingOfIntegers K) = v := finitePlacesAbove_under v ⟨q, hq⟩
  subst v
  rfl

/-- In the adelic tensor the grouped test at each selected place is the originally chosen
finite product test. -/
theorem finiteWeilLocalTensorTest_upperFiniteTestFamily
    (a : ∀ p : s, ∀ q : FinitePlacesAbove L p.1, SchwartzBruhat (FiniteLocalGL L n q.1))
    (p : s) : finiteWeilLocalTensorTest K L n s (upperFiniteTestFamily K L n s a) p =
      finiteWeilProductTest K L n p.1 (a p) := by
  ext x
  simp only [finiteWeilLocalTensorTest, finiteWeilProductTest, TestFunction.pullback_apply,
    SchwartzBruhat.piTensor_apply, upperFiniteTestFamily_apply]

end Reindex

end Langlands.TraceFormula
