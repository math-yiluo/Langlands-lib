import Langlands.TraceFormula.AdelicOrbitIsolation
import Langlands.TraceFormula.SplitFiniteConcordance
import Langlands.TraceFormula.CyclicAdelicTests
import Langlands.TraceFormula.GlobalizationTensor
import Langlands.BaseChange.ConcordanceConjugateTest
import Langlands.BaseChange.EllipticCharacterOrthogonalityReduction

/-! # Split adelic cutoffs in the actual local groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexOrder

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open AdelicGroupAutomorphism

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance {C : Type u} [CommRing C] [TopologicalSpace C] (n : ℕ) :
    MeasurableSpace (Langlands.GeneralLinear n C) := borel _
private local instance {C : Type u} [CommRing C] [TopologicalSpace C] (n : ℕ) :
    BorelSpace (Langlands.GeneralLinear n C) := ⟨rfl⟩

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (m n : ℕ) (v : FinitePlace K)

local notation "G" => cyclicBaseGroup K n
local notation "W" => cyclicWeilGroup K L n
local notation "HG" => normOneSubgroup K G
local notation "HW" => normOneSubgroup K W
local notation "RG" => rationalNormOneSubgroup K G
local notation "RW" => rationalNormOneSubgroup K W
local notation "A" => FiniteCompletion K v
local notation "B" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "C" => Fin (m + 1) → A
local notation "GLA" => Langlands.GeneralLinear n A
local notation "GLB" => Langlands.GeneralLinear n B
local notation "GLC" => Langlands.GeneralLinear n C

private local instance : Algebra A B := LocalBaseChangeAlgebra.algebra K L (.inr v)

/-- Compact elliptic bounds in the adelic norm-one groups give matching
cutoff tests in the actual local groups. The lower test can be translated
by inner conjugation so it is positive at the rational norm. The orbit
isolation property tests the ordinary factor before that conjugation. -/
def RationalSplitAdelicCutoffStatement : Prop :=
  GeneralLinearWeilAdelicTwistStatement.{u} →
  ∀ (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ (m + 1) →
    ∀ (c : B ≃ₐ[A] C),
    (∀ x, c (localGalois K L σ (.inr v) x) = splitCyclicShift A (m + 1) (c x)) →
    let κ := splitGLCoordinates A n (m + 1)
    let e := localSplitGLHomeomorph K L v m n c
    let θ := normOneAut K (unitGaloisAut K L G σ)
    let Φ := cyclicWeilAdelicMap K L n
    let N := fun x : AdelicGroupPoints K W =>
      ((List.range (m + 1)).map fun j => adelicAut K (unitGaloisAut K L G (σ ^ j)) x).prod
    ∀ (w : FinitePlace L) (CG : Set HG) (CW : Set HW), IsCompact CG → IsCompact CW →
      (∀ x ∈ CG, IsRegularElliptic (show GLA from localGLEquiv K n (.inr v) (atPlace K G (.inr v) x))) →
      (∀ x ∈ CW, IsRegularElliptic (FiniteAdelicGL.localProjection L n w
        (AdelicGL.finite L n (Φ (N x))))) →
    ∀ (delta : Langlands.GeneralLinear n L) (gamma : Langlands.GeneralLinear n K),
      IsNormAssociated σ (m + 1) delta gamma → IsRegularSemisimple gamma →
    let D := rationalNormOne K W ((rationalWeilGLEquiv K L n).symm delta)
    let Q := rationalNormOne K G ((GeneralLinearGroupPoints.rationalEquiv K n).symm gamma)
    let deltaLocal := Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L (.inr v)).toRingHom delta
    let gammaLocal := Matrix.GeneralLinearGroup.map (algebraMap K A) gamma
    let tuple := κ (e deltaLocal)
    ∀ (a : GLA) (upper : Set (Fin (m + 1) → GLA)) (lower : Set GLA),
      a * gammaLocal * a⁻¹ = (List.ofFn tuple).prod →
      IsOpen upper → tuple ∈ upper → IsOpen lower → (List.ofFn tuple).prod ∈ lower →
      (∀ x ∈ lower, IsRegularElliptic x) →
    ∀ (ρF : Measure GLA) [ρF.IsHaarMeasure] (ρE : Measure GLC) [ρE.IsHaarMeasure],
      IsSplitProductHaar ρF ρE →
    let ρB := finiteSplitHaar K L v m n c ρE
    ∃ (φ : SchwartzBruhat GLB) (f : SchwartzBruhat GLA),
      let shift := conjugateOrdinaryTest a f
      ρB.IsHaarMeasure ∧
      AreConcordant (F := A) (localGalois K L σ (.inr v)) (m + 1) ρF ρB φ shift ∧
      φ deltaLocal = 1 ∧ tsupport (φ : GLB → ℂ) ⊆ (fun x => κ (e x)) ⁻¹' upper ∧
      tsupport (f : GLA → ℂ) ⊆ lower ∧
      (∀ x ∈ tsupport (shift : GLA → ℂ), IsRegularElliptic x) ∧
      (∀ x, 0 ≤ shift x) ∧ 0 < shift gammaLocal ∧
      (∀ fOne : HG → ℂ, Function.support fOne ⊆ CG →
        (∀ x, fOne x ≠ 0 → f (localGLEquiv K n (.inr v) (atPlace K G (.inr v) x)) ≠ 0) →
        ∀ q : RG, (∃ x : HG, fOne (x⁻¹ * q.val * x) ≠ 0) →
          IsTwistedConjugate RG (MonoidHom.id HG) q.val Q) ∧
      (∀ φOne : HW → ℂ, Function.support φOne ⊆ CW →
        (∀ x, φOne x ≠ 0 → φ (localPointsEquiv K L n (.inr v) (atPlace K W (.inr v) x)) ≠ 0) →
        ∀ r : RW, (∃ x : HW, φOne (x⁻¹ * r.val * θ x) ≠ 0) →
          IsTwistedConjugate RW θ r.val D)

set_option maxHeartbeats 8500000 in
theorem rationalSplitAdelicCutoff : RationalSplitAdelicCutoffStatement K L m n v := by
  intro hAdelic σ hCyc c hShift κ e θ Φ N w CG CW hCG hCW hG hW delta gamma hAssoc hReg
    D Q deltaLocal gammaLocal tuple a upper lower hConj hU hTuple hV hProd hEll ρF _ ρE _ hProduct ρB
  let : ValuativeRel A := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField A := (CompletionPadic.topologicalData v).localField
  let rG := (GeneralLinearGroupPoints.rationalEquiv K n).symm gamma
  let rW := (rationalWeilGLEquiv K L n).symm delta
  let eW := (localPointsEquiv K L n (.inr v)).trans (localSplitGLEquiv K L v m n c)
  have hAtW : eW (atPlace K W (.inr v) (D : AdelicGroupPoints K W)) = e deltaLocal := by
    change e (localPointsEquiv K L n (.inr v) (atPlace K W (.inr v) (rational K W rW))) = e deltaLocal
    rw [localPointsEquiv_atPlace_rational]
    exact congrArg (fun z => e (Matrix.GeneralLinearGroup.map
      (upperRationalLocalMap K L (.inr v)).toRingHom z)) ((rationalWeilGLEquiv K L n).apply_symm_apply delta)
  have hEllG (x : HG) (hx : x ∈ CG) :
      IsRegularElliptic (FiniteAdelicGL.localProjection K n v
        (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n x))) := by
    change IsRegularElliptic (GlobalizationTensor.finiteComponent K n v
      (GeneralLinearGroupPoints.adelicHomeomorph K n (x : AdelicGroupPoints K G)))
    rw [GlobalizationTensor.finiteComponent_adelicHomeomorph]
    exact hG x hx
  have hReg' : IsRegularSemisimple (GeneralLinearGroupPoints.rationalEquiv K n rG) := by
    simpa only [rG, MulEquiv.apply_symm_apply] using hReg
  have hAssoc' : IsNormAssociated σ (m + 1) (rationalWeilGLEquiv K L n rW)
      (GeneralLinearGroupPoints.rationalEquiv K n rG) := by
    simpa only [rW, rG, MulEquiv.apply_symm_apply] using hAssoc
  have hTuple' : κ (eW (atPlace K W (.inr v) (D : AdelicGroupPoints K W))) ∈ upper := by
    rw [hAtW]
    exact hTuple
  have hProd' : (List.ofFn (κ (eW (atPlace K W (.inr v) (D : AdelicGroupPoints K W))))).prod ∈ lower := by
    rw [hAtW]
    exact hProd
  obtain ⟨ψ, hMatch, hValue, hSupportW, hSupportG, hNN, hPos, hIsoG, hIsoW⟩ :=
    adelicOrbitIsolation hAdelic K L v w m n σ hCyc c hShift CG CW hCG hCW hEllG hW
      rG rW hReg' hAssoc' ρF ρE hProduct upper lower hU hTuple' hV hProd'
  let φ := finiteSplitTensor K L v m n c ψ
  let f := convolutionProduct ρF ψ
  let splitTest := splitTensor fun j => (ψ j : GLA → ℂ)
  have hPhi : (φ : GLB → ℂ) = splitTest ∘ e := rfl
  obtain ⟨hB, _, hTransport⟩ := splitFiniteConcordance K L v m n σ c hShift ρF ρE
  have hMatch' : AreConcordant (F := A) (localGalois K L σ (.inr v)) (m + 1) ρF ρB φ f := by
    rw [hPhi]
    exact hTransport splitTest f hMatch
  have hMatchShift := concordanceConjugateTest A B (localGalois K L σ (.inr v))
    (m + 1) n ρF ρB φ f a hMatch'
  have hφSupport : tsupport (φ : GLB → ℂ) ⊆ e ⁻¹' tsupport splitTest := by
    apply closure_minimal _ ((isClosed_tsupport splitTest).preimage e.continuous)
    intro x hx
    exact subset_tsupport _ (show splitTest (e x) ≠ 0 from hx)
  refine ⟨φ, f, hB, hMatchShift, ?_, hφSupport.trans (Set.preimage_mono hSupportW), hSupportG,
    ?_, fun x => hNN (a * x * a⁻¹), ?_, hIsoG, ?_⟩
  · rw [hPhi, Function.comp_apply, ← hAtW]
    exact hValue
  · intro x hx
    have hmem := hSupportG (conjugateOrdinaryTest_tsupport_subset a f hx)
    exact (isRegularElliptic_mul_conj_inv_iff a x).mp (hEll _ hmem)
  · rw [conjugateOrdinaryTest_apply, hConj]
    rwa [hAtW] at hPos
  · intro φOne hφOne hLocal
    apply hIsoW φOne hφOne
    intro x hx
    exact hLocal x hx

end Langlands.TraceFormula
