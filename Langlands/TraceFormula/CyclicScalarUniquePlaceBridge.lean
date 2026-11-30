import Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionStatement
import Langlands.TraceFormula.AuxiliaryCuspFormTensor
import Langlands.TraceFormula.CyclicTraceLocalHaar
import Langlands.TraceFormula.MatchedFiniteTestInsertion

/-!
# The place with one place above: completed tensor algebra coordinates

At a finite place `v` of `F` with exactly one place `w` of `E` above it, the Library's
trace factors of the cyclic comparison use the completed tensor algebra
`LocalBaseChangeAlgebra F E (.inr v)`, the matrix equivalence `uniqueFiniteLocalMatrixEquiv`
with `GL_{r+1}(E_w)`, and the normalized finite Haar measures `finiteIntegralHaar` and
`finiteWeilProductHaar`. The spectral comparison statements use `F_v ⊗_F E` with its module
topology and the `w`-coordinate of `finiteTensorMap v`. This module passes between the two:

* `heckeExpansionConclusion_of_uniquePlace` turns a Hecke-weighted comparison in the first
  coordinates into the conclusion of `CyclicStableCuspidalHeckeExpansionStatement`;
* `uniquePlaceCyclicFiniteTestPair` (statement `UniquePlaceCyclicFiniteTestPairStatement`)
  turns a concordant pair on the completed tensor algebra into a `CyclicFiniteTestPair` at `v`.

See the paired Markdown.
-/

noncomputable section

universe u uV uW

set_option autoImplicit false

open IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.HarmonicAnalysis
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

private local instance uniquePlaceMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance uniquePlaceBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
  (σ : E ≃ₐ[F] E) (l : ℕ) (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v)
  (hw : ∀ w' : FinitePlacesAbove E v, w' = w) (r : ℕ) {T : CuspidalOperatorRealization E r}
  (P : CuspidalSpectralPresentation.{u, uW} T)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "Fv" => v.adicCompletion F
set_option hygiene false in
local notation "Ev" => LocalBaseChangeAlgebra F E (.inr v)

private local instance uniquePlaceAlgebra : Algebra Fv Ev :=
  LocalBaseChangeAlgebra.algebra F E (.inr v)
private local instance uniquePlaceModuleFinite [FiniteDimensional F E] : Module.Finite Fv Ev :=
  LocalBaseChangeAlgebra.moduleFinite F E (.inr v)
private local instance uniquePlaceModuleTopology : IsModuleTopology Fv Ev :=
  LocalBaseChangeAlgebra.isModuleTopology F E (.inr v)
private local instance uniquePlaceUpperT2 [FiniteDimensional F E] :
    T2Space (GeneralLinear n Ev) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_t2Space_of_finite Fv Ev n
private local instance uniquePlaceUpperLC [FiniteDimensional F E] :
    LocallyCompactSpace (GeneralLinear n Ev) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_locallyCompactSpace_of_finite Fv Ev n
private local instance uniquePlaceUpperTD [FiniteDimensional F E] :
    TotallyDisconnectedSpace (GeneralLinear n Ev) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_totallyDisconnectedSpace_of_finite Fv Ev n
private local instance uniquePlaceLowerT2 : T2Space (GeneralLinear n Fv) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact LocalFieldTopology.generalLinear_t2Space Fv n
private local instance uniquePlaceLowerLC : LocallyCompactSpace (GeneralLinear n Fv) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact LocalFieldTopology.generalLinear_locallyCompactSpace Fv n
private local instance uniquePlaceLowerTD : TotallyDisconnectedSpace (GeneralLinear n Fv) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv n

set_option hygiene false in
local notation "τw" => (P.localComponent w.1).representation.comp
  (uniqueFiniteLocalMatrixEquiv F E n v w hw).toMonoidHom
set_option hygiene false in
local notation "αv" => localGalois F E σ (.inr v)

/-- A Hecke-weighted comparison at `v` in the coordinates of the Library's cyclic trace factors
(the representation `τw` of `GL_{r+1}` of the completed tensor algebra obtained from the
component at `w` through `uniqueFiniteLocalMatrixEquiv`, the automorphism `localGalois`, and
the normalized finite Haar measures) gives the conclusion of `CyclicStableCuspidalHeckeExpansionStatement`
for `PiV`, the same component pulled back by the `w`-coordinate of `finiteTensorMap v`. The
two sides agree definitionally; the comparison is used with the same admissibility proof,
intertwiner and Haar measures. -/
theorem heckeExpansionConclusion_of_uniquePlace [FiniteDimensional F E]
    (h : ∃ (hτ : Langlands.IsAdmissible (τw)) (B : SigmaIntertwiner (F := Fv) (αv) n (τw)),
      HasCuspidalHeckeTraceComparison.{u, u, uV, uW, u, u, u, u} v T P
        (finiteIntegralHaar F n v)
        (fun x : RegularNormConcordantPair (K := Fv) (L := Ev) (αv) l (finiteIntegralHaar F n v)
          (finiteWeilProductHaar F E n v) => x.val.2)
        (fun x => twistedDistribution (finiteWeilProductHaar F E n v) (τw) hτ B.toLinearMap
          x.val.1)) :
      letI : ValuativeRel (v.adicCompletion F) :=
        (CompletionPadic.topologicalData v).valuativeRel
      haveI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
        (CompletionPadic.topologicalData v).localField
      letI : TopologicalSpace (v.adicCompletion F ⊗[F] E) :=
        moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
      haveI : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) := ⟨rfl⟩
      haveI : IsTopologicalRing (v.adicCompletion F ⊗[F] E) :=
        IsModuleTopology.isTopologicalRing (v.adicCompletion F) _
      haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion F) (r + 1)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion F) (r + 1)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (v.adicCompletion F) (r + 1)
      haveI := generalLinear_t2Space_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) (r + 1)
      haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) (r + 1)
      haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) (r + 1)
      let σv : (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F]
          (v.adicCompletion F ⊗[F] E) :=
        Algebra.TensorProduct.congr AlgEquiv.refl σ
      let PiV : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))
          (P.localComponent w.1).Space :=
        (P.localComponent w.1).representation.comp
          (Matrix.GeneralLinearGroup.map
            ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
              (finiteTensorMap v).toRingHom))
      letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := borel _
      haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := borel _
      haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := ⟨rfl⟩
      ∃ (hP : Langlands.IsAdmissible PiV) (A : SigmaIntertwiner σv (r + 1) PiV)
        (μF : Measure (GeneralLinear (r + 1) (v.adicCompletion F))) (_ : μF.IsHaarMeasure)
        (μE : Measure (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))) (_ : μE.IsHaarMeasure),
        HasCuspidalHeckeTraceComparison.{u, u, uV, uW, u, u, u, u} v T P μF
          (fun x : RegularNormConcordantPair σv l μF μE => x.val.2)
          (fun x => twistedDistribution μE PiV hP A.toLinearMap x.val.1) := by
  intro σv PiV
  refine h.elim fun hτ h => h.elim fun B hB => ?_
  exact ⟨hτ, B, finiteIntegralHaar F n v, finiteIntegralHaar_isHaar F n v,
    finiteWeilProductHaar F E n v, finiteWeilProductHaar_isHaar F E n v, hB⟩

/-- At a finite place `v` with exactly one place above it, and for local Haar data `H`
equal to the normalized finite Haar measures at `v`, every pair of Schwartz–Bruhat functions
`φ` on `GL_{r+1}` of the completed tensor algebra and `f` on `GL_{r+1}(F_v)` that is
concordant for `localGalois`, `l` and the normalized measures is a `CyclicFiniteTestPair` at
`v` with lower test `f` and grouped upper test `φ`. -/
def UniquePlaceCyclicFiniteTestPairStatement [FiniteDimensional F E]
    (H : CyclicLocalHaarData F E n) : Prop :=
  (∃ w : FinitePlacesAbove E v, ∀ w' : FinitePlacesAbove E v, w' = w) →
  H.base (.inr v) = finiteIntegralHaar F n v →
  H.upper (.inr v) = finiteWeilProductHaar F E n v →
  ∀ (φ : SchwartzBruhat (GeneralLinear n Ev)) (f : SchwartzBruhat (FiniteLocalGL F n v)),
    AreConcordant (F := Fv) (αv) l (finiteIntegralHaar F n v)
      (finiteWeilProductHaar F E n v) (φ : GeneralLinear n Ev → ℂ) f →
    ∃ B : CyclicFiniteTestPair F E r σ l H v,
      B.lower = f ∧ finiteWeilProductTest F E n v B.upper = φ

omit [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)] in
/-- Proof of `UniquePlaceCyclicFiniteTestPairStatement`: the upper factor at the unique place
`w` above `v` is `φ` transported by the inverse of `uniqueFiniteLocalMatrixEquiv`. -/
theorem uniquePlaceCyclicFiniteTestPair [FiniteDimensional F E]
    (H : CyclicLocalHaarData F E n) :
    UniquePlaceCyclicFiniteTestPairStatement σ l v r H := by
  classical
  rintro ⟨w, hw⟩ hHb hHu φ f hc
  let c := uniqueFiniteLocalMatrixEquiv F E n v w hw
  let b : SchwartzBruhat (FiniteLocalGL E n w.1) :=
    Langlands.Hecke.TestFunction.pullback c.symm.toHomeomorph φ
  let a (q : FinitePlacesAbove E v) : SchwartzBruhat (FiniteLocalGL E n q.1) := (hw q).symm ▸ b
  have ha : a w = b := by simp only [a]
  have hprod : finiteWeilProductTest F E n v a = φ := by
    let : Unique (FinitePlacesAbove E v) := ⟨⟨w⟩, hw⟩
    ext x
    change (∏ j, a j (finiteTensorGLCoordinates F E v n x j)) = φ x
    rw [Fintype.prod_unique]
    change a w (finiteTensorGLCoordinates F E v n x w) = φ x
    rw [ha, ← uniqueFiniteLocalMatrixEquiv_apply F E n v w hw]
    exact congrArg φ (c.symm_apply_apply x)
  have hc' : AreConcordant (F := Fv) (αv) l (H.base (.inr v)) (H.upper (.inr v))
      (finiteWeilProductTest F E n v a : GeneralLinear n Ev → ℂ) f := by
    rw [hHb, hHu, hprod]
    exact hc
  exact ⟨⟨f, a, hc'⟩, rfl, hprod⟩

end Langlands.TraceFormula
