import Langlands.TraceFormula.CyclicInductionTensorTraceComparison
import Langlands.TraceFormula.GeneralLinearCuspidalSphericalExpansion
import Langlands.TraceFormula.GeneralLinearDeterminantSphericalExpansion
import Langlands.TraceFormula.CyclicRestrictedSpectralTest
import Langlands.TraceFormula.GeneralLinearTensorSimpleTraceFormulaReduction
import Langlands.TraceFormula.SchemeArchimedeanTraceTransport
import Langlands.TraceFormula.CuspidalArchimedeanTraceClass
import Langlands.TraceFormula.ArchimedeanTensorSmooth

/-!
# Level trace comparison for the factored spectral comparison of cyclic induction

For an extension `L/K` of number fields of degree `l + 1` (cyclic in the application),
`H = GL_{m+1}` over `L` and `G = GL_{(m+1)(l+1)}` over `K`, this file prepares the factored
spectral comparison (`CyclicInductionFactoredSpectralComparison`). It states the summation
clauses of the spherical expansions of the ordinary cuspidal trace of `GL_{r+1}`
(`CuspidalSphericalExpansionSums`) and of the determinant-twisted cuspidal trace
(`DeterminantSphericalExpansionSums`); it builds the tensor tests at the enlarged level `s ∪ T`
obtained by inserting spherical tests at a finite set `T` of places outside `s`, identifies them
with the restricted tests of the spherical expansions, and applies the trace identity for tensor
tests (`CyclicInductionTensorTraceComparison`) at that level (`levelTraceComparison`). See
`CyclicInductionFactoredSpectralLevel.md`.
-/

noncomputable section

universe u uι

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.BaseChange Langlands.Hecke Langlands.HarmonicAnalysis Langlands.Unramified

namespace Langlands.TraceFormula.CyclicInductionFactored

open GlobalizationTensor
open scoped Langlands.TraceFormula.PlaceCompletion

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

local instance factoredSpectralAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (cyclicBaseGroup F n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
local instance factoredSpectralSmooth (F : Type u) [Field F] (n : ℕ) :
    Smooth (cyclicBaseGroup F n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
local instance factoredSpectralMeasurable (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (PlaceGroupPoints F (cyclicBaseGroup F n) (.inr p)) := borel _
local instance factoredSpectralBorel (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (PlaceGroupPoints F (cyclicBaseGroup F n) (.inr p)) := ⟨rfl⟩
local instance factoredSpectralLocallyCompact (F : Type u) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    LocallyCompactSpace (PlaceGroupPoints F (cyclicBaseGroup F n) (.inr p)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact (localMatrixHomeomorph F n p).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (FiniteCompletion F p) n)
local instance factoredSpectralTotallyDisconnected (F : Type u) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    TotallyDisconnectedSpace (PlaceGroupPoints F (cyclicBaseGroup F n) (.inr p)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (FiniteCompletion F p) n
  exact (localMatrixHomeomorph F n p).symm.totallyDisconnectedSpace
local instance factoredSpectralHaar (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) : (baseSpectralFiniteHaar F n p).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar F n p

section Expansions

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "G" => cyclicBaseGroup F n
set_option hygiene false in
local notation "Places" => Langlands.Global.FinitePlace F
set_option hygiene false in
local notation "U" => baseSpectralIntegralSubgroup F n
set_option hygiene false in
local notation "μ" => baseSpectralFiniteHaar F n
set_option hygiene false in
local notation "hUc" => isCompact_glIntegralSubgroup F n

variable (hPD : ParabolicDynamicStatement.{u})
  (Z : CommGroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : Z.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  (mInf : Measure (InfiniteAdelicGroupPoints F G)) (ν : Measure (AdelicGroupPoints F G))
  [ν.IsHaarMeasure] (s : Finset Places)

set_option hygiene false in
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG Z i hi I e hc
set_option hygiene false in
local notation "Factors" P => RestrictedCuspidalTraceFactors F G hPD hG Z i hi I e hc U μ mInf ν P
set_option hygiene false in
local notation "Tail" => {p : Places // p ∉ s}
set_option hygiene false in
local notation "H[" p "]" => SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r
set_option hygiene false in
local notation "sph" => fun p : Tail => baseSpectralSphericalTest F r p.1
set_option hygiene false in
local notation "unit" => fun p : Places => TestFunction.characteristic (U p).isClopen (hUc p)
set_option hygiene false in
local notation "arch[" C "," b "," hb "]" =>
  integratedIsometricAction mInf (C).σ (C).archNorm (C).archMeas b hb

omit [(characterRestrict i).range.FiniteIndex] in
/-- The archimedean weight of the local factors `C` of a cuspidal summand `P` against an
integrable archimedean test `b`: the trace of the integrated operator `∫ b(g) σ(g) dg` of the
archimedean representation `σ` of `C`. -/
def archimedeanFactorTrace {P : Submodule ℂ S} [CompleteSpace P] (C : Factors P)
    {b : InfiniteAdelicGroupPoints F G → ℂ} (hb : Integrable b mInf) : ℂ :=
  operatorTrace (E := C.H) arch[C, b, hb]

set_option maxHeartbeats 4000000 in
/-- The summation clause of `GeneralLinearCuspidalSphericalExpansionStatement` for given
summands `D`, local factors `C` and algebra characters `χ` of the spherical Hecke algebras.
For every archimedean test
whose archimedean operators are trace class, every family of fixed local tests and every
finite set `t` of places outside `s` with spherical Hecke elements `h`, the summands spherical
outside `s` have the weights of the unit-tail tests times the character values at `t`.
These weights sum to the trace of the integrated cuspidal operator. The full expansion
identifies the character values with spherical traces. -/
def CuspidalSphericalExpansionSums (D : Set (Submodule ℂ S)) [∀ Q : D, CompleteSpace Q.val]
    (C : ∀ Q : D, Factors Q.val)
    (χ : ∀ (_ : {Q : D // ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥})
      (p : Tail), H[p] →ₐ[ℂ] ℂ) : Prop :=
  ∀ (b : InfiniteAdelicGroupPoints F G → ℂ) (hb : Integrable b mInf),
    (∀ Q, IsTraceClass arch[C Q, b, hb]) →
    ∀ (fixed : ∀ p : Places, SchwartzBruhat (PlaceGroupPoints F G (.inr p))) (t : Finset Tail)
      (h : ∀ p : Tail, H[p]),
      let level := restrictedSphericalLevel F s t
      let f := restrictedSphericalFiniteTests F U hUc s sph fixed t h
      ∀ (hf : Integrable (restrictedSpectralTest F level U b f) ν),
        let R := haarQuotientL2IntegratedAction F G Z i hi I e hc ν _ hf
        IsTraceClass R → (∀ x, R x ∈ S) →
        HasSum (fun Q : {Q : D // ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥} =>
          (((C Q.1).scale : ℂ) * archimedeanFactorTrace (C := C Q.1) (hb := hb) *
            ∏ p ∈ s ∪ (C Q.1).exceptional,
              Character.distribution (μ p) ((C Q.1).ρ p) ((C Q.1).admissible p)
                (paddedSphericalTests s fixed unit sph ∅ (fun _ => 1) p)) *
            ∏ p ∈ t, χ Q p (h p)) (operatorTrace R)

variable (detChar : HeckeCharacter F) (hdetChar : detChar.HasFiniteOrder)

set_option hygiene false in
local notation "ω" => (adelicUnitaryDeterminant F n detChar hdetChar).toMonoidHom
set_option hygiene false in
local notation "hΓ" => adelicUnitaryDeterminant_trivial_positiveRational F n detChar hdetChar Z i I e
set_option hygiene false in
local notation "hω" => (adelicUnitaryDeterminant F n detChar hdetChar).continuous
set_option hygiene false in
local notation "hN" => adelicUnitaryDeterminant_trivial_radical F n detChar hdetChar hPD
set_option hygiene false in
local notation "Spectra" => GeneralLinearCharacterCuspidalSpectra F n hPD Z i hi I e hc ω hΓ hω hN
set_option hygiene false in
local notation "J" => positiveQuotientCharacterMultiplier F G Z i hi I e hc ω hΓ hω
set_option hygiene false in
local notation "Fixed" D => {Q : (D).summands // (D).perm Q = Q}

set_option maxHeartbeats 4000000 in
/-- The summation clause of `GeneralLinearDeterminantSphericalExpansionStatement` for given
spectra `D`, local factors `C`, finite sets `bad`, complex-linear automorphisms `A`, scalars `c`
and algebra characters `χ` of the spherical Hecke algebras. The twisted weights of the
unit-tail tests times the character values at `t` sum to the trace of the integrated cuspidal
operator composed with the character multiplier `J`. The full expansion supplies local
covariance for `A` and identifies the character values with spherical traces. -/
def DeterminantSphericalExpansionSums (D : Spectra) [∀ Q : D.summands, CompleteSpace Q.val]
    (C : ∀ Q : Fixed D, Factors Q.val.val)
    (bad : (Fixed D) → Finset Places)
    (A : ∀ (Q : Fixed D) p, (C Q).V p ≃ₗ[ℂ] (C Q).V p) (c : (Fixed D) → ℂ)
    (χ : ∀ (_ : {Q : Fixed D // ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥})
      (p : Tail), H[p] →ₐ[ℂ] ℂ) : Prop :=
  ∀ (b : InfiniteAdelicGroupPoints F G → ℂ) (hb : Integrable b mInf),
    (∀ Q, IsTraceClass arch[C Q, b, hb]) →
    ∀ (fixed : ∀ p : Places, SchwartzBruhat (PlaceGroupPoints F G (.inr p))) (t : Finset Tail)
      (h : ∀ p : Tail, H[p]),
      let level := restrictedSphericalLevel F s t
      let f := restrictedSphericalFiniteTests F U hUc s sph fixed t h
      ∀ (hf : Integrable (restrictedSpectralTest F level U b f) ν),
        let R := haarQuotientL2IntegratedAction F G Z i hi I e hc ν _ hf
        IsTraceClass R → (∀ x, R x ∈ S) →
        HasSum (fun Q : {Q : Fixed D // ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥} =>
          (c Q.1 * archimedeanFactorTrace (C := C Q.1) (hb := hb) *
            ∏ p ∈ s ∪ bad Q.1,
              twistedDistribution (μ p) ((C Q.1).ρ p) ((C Q.1).admissible p) (A Q.1 p).toLinearMap
                (paddedSphericalTests s fixed unit sph ∅ (fun _ => 1) p)) *
            ∏ p ∈ t, χ Q p (h p))
          (operatorTrace (R ∘L (J).toContinuousLinearEquiv.toContinuousLinearMap))

end Expansions

section Helpers

/-- A place of `s` lies in the enlarged level `s ∪ T`. -/
theorem mem_level_of_mem {F : Type u} [Field F] [NumberField F]
    {s : Finset (Langlands.Global.FinitePlace F)}
    (T : Finset {p : Langlands.Global.FinitePlace F // p ∉ s})
    {v : Langlands.Global.FinitePlace F} (hv : v ∈ s) : v ∈ restrictedSphericalLevel F s T :=
  Finset.mem_union_left _ hv

/-- A place of `T` lies in the enlarged level `s ∪ T`. -/
theorem mem_level_of_tail {F : Type u} [Field F] [NumberField F]
    {s : Finset (Langlands.Global.FinitePlace F)}
    {T : Finset {p : Langlands.Global.FinitePlace F // p ∉ s}} (p : T) :
    p.1.1 ∈ restrictedSphericalLevel F s T :=
  Finset.mem_union_right _ (Finset.mem_map_of_mem _ p.2)

/-- A place of the enlarged level `s ∪ T` outside `s` lies in `T`. -/
theorem tail_mem_of_mem_level {F : Type u} [Field F] [NumberField F]
    {s : Finset (Langlands.Global.FinitePlace F)}
    {T : Finset {p : Langlands.Global.FinitePlace F // p ∉ s}}
    {v : Langlands.Global.FinitePlace F} (hv : v ∈ restrictedSphericalLevel F s T) (hvs : v ∉ s) :
    (⟨v, hvs⟩ : {p : Langlands.Global.FinitePlace F // p ∉ s}) ∈ T := by
  rcases Finset.mem_union.mp hv with h | h
  · exact absurd h hvs
  · obtain ⟨p, hp, hpv⟩ := Finset.mem_map.mp h
    have : p = ⟨v, hvs⟩ := Subtype.ext hpv
    exact this ▸ hp

/-- A product over the enlarged level `s ∪ T` splits into the products over `s` and over `T`. -/
theorem prod_restrictedSphericalLevel {M : Type*} [CommMonoid M] (F : Type u) [Field F]
    [NumberField F] (s : Finset (Langlands.Global.FinitePlace F))
    (T : Finset {p : Langlands.Global.FinitePlace F // p ∉ s})
    (f : restrictedSphericalLevel F s T → M) :
    ∏ v, f v = (∏ v : s, f ⟨v.1, mem_level_of_mem T v.2⟩) *
      ∏ p : T, f ⟨p.1.1, mem_level_of_tail p⟩ := by
  let g : Langlands.Global.FinitePlace F → M := fun v =>
    if hv : v ∈ restrictedSphericalLevel F s T then f ⟨v, hv⟩ else 1
  have hdisj : Disjoint s (T.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    rw [Finset.disjoint_left]
    intro v hv hvT
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hvT
    exact p.2 hv
  calc ∏ v, f v = ∏ v : restrictedSphericalLevel F s T, g v.1 :=
        Finset.prod_congr rfl fun v _ => by simp only [g, dif_pos v.2]
    _ = ∏ v ∈ restrictedSphericalLevel F s T, g v := Finset.prod_coe_sort _ g
    _ = (∏ v ∈ s, g v) * ∏ v ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, g v :=
        Finset.prod_union hdisj
    _ = (∏ v : s, g v.1) * ∏ p : T, g p.1.1 := by
        congr 1
        · exact (Finset.prod_coe_sort s g).symm
        · rw [Finset.prod_map]
          exact (Finset.prod_coe_sort T (fun p => g p.1)).symm
    _ = _ := by
        congr 1
        · exact Finset.prod_congr rfl fun v _ => dif_pos _
        · exact Finset.prod_congr rfl fun p _ => dif_pos _

/-- Expanding a product over `T` of finitely supported sums into a sum over the choices of one
element of each support. -/
theorem sum_prod_finsupp_expand {Ix τ : Type*} [Fintype Ix] [DecidableEq τ]
    {β : τ → Type*} (T : Finset τ) (u : ∀ p, β p →₀ ℂ) (c X : Ix → ℂ) (Y : ∀ p : T, β p.1 → ℂ) :
    ∑ k : Ix × (∀ p : T, (u p.1).support),
        (c k.1 * ∏ p, u p.1 (k.2 p).1) * (X k.1 * ∏ p, Y p (k.2 p).1) =
      (∑ k, c k * X k) * ∏ p : T, (u p.1).sum fun a z => z * Y p a := by
  have h1 (p : T) : (u p.1).sum (fun a z => z * Y p a) =
      ∑ a : (u p.1).support, u p.1 a.1 * Y p a.1 :=
    (Finset.sum_coe_sort (u p.1).support (fun a => u p.1 a * Y p a)).symm
  have hprod : ∏ p : T, (u p.1).sum (fun a z => z * Y p a) =
      ∑ α : ∀ p : T, (u p.1).support, ∏ p, (u p.1 (α p).1 * Y p (α p).1) :=
    calc ∏ p : T, (u p.1).sum (fun a z => z * Y p a)
        = ∏ p : T, ∑ a : (u p.1).support, u p.1 a.1 * Y p a.1 :=
          Finset.prod_congr rfl fun p _ => h1 p
      _ = _ := Fintype.prod_sum _
  rw [hprod, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.prod_mul_distrib]
  dsimp only
  ring

/-- The trace of the integrated operator of a finite linear combination of weights whose
integrated operators are trace class. -/
theorem operatorTrace_integratedIsometricAction_linearCombination
    {G : Type*} [Group G] [MeasurableSpace G]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ν₀ : Measure G) (π : G →* (E →L[ℂ] E)) (hπnorm : ∀ (g : G) (x : E), ‖π g x‖ = ‖x‖)
    (hπmeas : ∀ x : E, AEStronglyMeasurable (fun g => π g x) ν₀) {Ix : Type*} [Fintype Ix]
    (a : Ix → ℂ) (f : Ix → G → ℂ) (hf : ∀ i, Integrable (f i) ν₀)
    (htc : ∀ i, IsTraceClass (integratedIsometricAction ν₀ π hπnorm hπmeas (f i) (hf i)))
    (hF : Integrable (fun g => ∑ i, a i * f i g) ν₀) :
    operatorTrace (integratedIsometricAction ν₀ π hπnorm hπmeas (fun g => ∑ i, a i * f i g) hF) =
      ∑ i, a i * operatorTrace (integratedIsometricAction ν₀ π hπnorm hπmeas (f i) (hf i)) := by
  have hop : integratedIsometricAction ν₀ π hπnorm hπmeas (fun g => ∑ i, a i * f i g) hF =
      ∑ i, a i • integratedIsometricAction ν₀ π hπnorm hπmeas (f i) (hf i) := by
    ext x
    rw [integratedIsometricAction_apply, _root_.sum_apply]
    simp only [_root_.smul_apply, integratedIsometricAction_apply, Finset.sum_smul, mul_smul]
    rw [integral_finset_sum _ fun i _ => ?_]
    · exact Finset.sum_congr rfl fun i _ => integral_smul _ _
    · exact (isometricActionIntegrand_integrable ν₀ π hπnorm hπmeas (f i) (hf i) x).smul (a i)
  rw [hop, (operatorTrace_finsetSum Finset.univ _ fun i _ => isTraceClass_smul _ _ (htc i)).2]
  exact Finset.sum_congr rfl fun i _ => operatorTrace_smul _ _ (htc i)

end Helpers

section Comparison

open Langlands.JacquetLanglands

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel

local instance factoredSpectralMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
local instance factoredSpectralMatrixBorel {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- A place of `L` above a finite place `p ∉ s` of `K` lies outside the places of `L` above
`s`. -/
abbrev tailPlaceAbove {s : Finset (Langlands.Global.FinitePlace K)}
    (p : {p : Langlands.Global.FinitePlace K // p ∉ s}) (q : FinitePlacesAbove L p.1) :
    {w : Langlands.Global.FinitePlace L // w ∉ numberFieldExceptionalPreimage (L := L) s} :=
  ⟨q.1, fun hq => p.2 (by
    have hq' := (mem_numberFieldExceptionalPreimage s q.1).mp hq
    rwa [finitePlacesAbove_under] at hq')⟩

variable [FiniteDimensional K L] (l : ℕ) (b : Module.Basis (Fin (l + 1)) K L) (m : ℕ)

section TailPlaces

set_option hygiene false in
local notation "Tl[" s "]" => {p : Langlands.Global.FinitePlace K // p ∉ s}
set_option hygiene false in
local notation "Tu[" s "]" =>
  {w : Langlands.Global.FinitePlace L // w ∉ numberFieldExceptionalPreimage (L := L) s}
set_option hygiene false in
local notation "SHA[" q "]" => SphericalHeckeAlgebra (CompletionPadic.padicField q) m

/-- The place of `K` below a place of `L` outside the places above `s`. -/
abbrev tailPlaceBelow {s : Finset (Langlands.Global.FinitePlace K)} (w : Tu[s]) : Tl[s] :=
  ⟨w.1.under (NumberField.RingOfIntegers K), fun hw =>
    w.2 ((mem_numberFieldExceptionalPreimage s w.1).mpr hw)⟩

theorem tailPlaceBelow_tailPlaceAbove {s : Finset (Langlands.Global.FinitePlace K)}
    (p : Tl[s]) (q : FinitePlacesAbove L p.1) : tailPlaceBelow K L (tailPlaceAbove K L p q) = p :=
  Subtype.ext (finitePlacesAbove_under p.1 q)

/-- A place of `L` outside the places above `s`, as a place above the place of `K` below it. -/
abbrev tailPlaceAsAbove {s : Finset (Langlands.Global.FinitePlace K)} (w : Tu[s]) :
    FinitePlacesAbove L (tailPlaceBelow K L w).1 :=
  ⟨w.1, ⟨rfl⟩⟩

/-- At a place `w` of `L` above a place `p ∈ T`, the component at `w` of the chosen element
`α p` of the support of `u p`; the unit above the places outside `T`. -/
def tailSphericalElement {s : Finset (Langlands.Global.FinitePlace K)} {T : Finset Tl[s]}
    (u : ∀ p : Tl[s], (∀ q : FinitePlacesAbove L p.1, SHA[q.1]) →₀ ℂ)
    (α : ∀ p : T, (u p.1).support) (w : Tu[s]) : SHA[w.1] :=
  if hw : tailPlaceBelow K L w ∈ T then (α ⟨_, hw⟩).1 (tailPlaceAsAbove K L w) else 1

theorem tailSphericalElement_tailPlaceAbove {s : Finset (Langlands.Global.FinitePlace K)}
    {T : Finset Tl[s]} (u : ∀ p : Tl[s], (∀ q : FinitePlacesAbove L p.1, SHA[q.1]) →₀ ℂ)
    (α : ∀ p : T, (u p.1).support) (p : T) (q : FinitePlacesAbove L p.1.1) :
    tailSphericalElement K L m u α (tailPlaceAbove K L p.1 q) = (α p).1 q := by
  have e : tailPlaceBelow K L (tailPlaceAbove K L p.1 q) = p.1 :=
    tailPlaceBelow_tailPlaceAbove K L p.1 q
  have hT : tailPlaceBelow K L (tailPlaceAbove K L p.1 q) ∈ T := by rw [e]; exact p.2
  have key : ∀ (p₁ p₂ : T), p₁ = p₂ → ∀ (h₁ : q.1.asIdeal.LiesOver p₁.1.1.asIdeal)
      (h₂ : q.1.asIdeal.LiesOver p₂.1.1.asIdeal), (α p₁).1 ⟨q.1, h₁⟩ = (α p₂).1 ⟨q.1, h₂⟩ := by
    rintro p₁ p₂ rfl h₁ h₂
    rfl
  rw [tailSphericalElement, dif_pos hT]
  exact key _ p (Subtype.ext e) _ q.2

/-- The places of `L` above a finite set `T` of places of `K` outside `s`. -/
def tailPlacesAbove {s : Finset (Langlands.Global.FinitePlace K)} (T : Finset Tl[s]) :
    Finset Tu[s] :=
  (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T)).subtype
    (· ∉ numberFieldExceptionalPreimage (L := L) s)

theorem mem_tailPlacesAbove {s : Finset (Langlands.Global.FinitePlace K)}
    {T : Finset Tl[s]} (w : Tu[s]) : w ∈ tailPlacesAbove K L T ↔ tailPlaceBelow K L w ∈ T := by
  rw [tailPlacesAbove, Finset.mem_subtype, mem_numberFieldExceptionalPreimage]
  constructor
  · intro hw
    exact tail_mem_of_mem_level hw (tailPlaceBelow K L w).2
  · intro hw
    exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ hw)

/-- The places of `L` above the enlarged level `s ∪ T` are the places above `s` together with
the places above `T`. -/
theorem preimage_restrictedSphericalLevel {s : Finset (Langlands.Global.FinitePlace K)}
    (T : Finset Tl[s]) :
    numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T) =
      restrictedSphericalLevel L (numberFieldExceptionalPreimage (L := L) s)
        (tailPlacesAbove K L T) := by
  ext w
  show _ ↔ w ∈ _ ∪ _
  rw [Finset.mem_union, Finset.mem_map]
  constructor
  · intro hw
    by_cases hs : w ∈ numberFieldExceptionalPreimage (L := L) s
    · exact Or.inl hs
    · exact Or.inr ⟨⟨w, hs⟩, Finset.mem_subtype.mpr hw, rfl⟩
  · rintro (hs | ⟨w', hw', rfl⟩)
    · rw [mem_numberFieldExceptionalPreimage] at hs ⊢
      exact mem_level_of_mem T hs
    · exact Finset.mem_subtype.mp hw'

/-- A product over the places of `L` above `T`, grouped by the places of `T`. -/
theorem prod_tailPlacesAbove {M : Type*} [CommMonoid M]
    {s : Finset (Langlands.Global.FinitePlace K)} (T : Finset Tl[s]) (G : Tu[s] → M) :
    ∏ w ∈ tailPlacesAbove K L T, G w =
      ∏ p : T, ∏ q : FinitePlacesAbove L p.1.1, G (tailPlaceAbove K L p.1 q) := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := tailPlacesAbove K L T) (t := T)
    (g := tailPlaceBelow K L) (fun w hw => (mem_tailPlacesAbove K L w).mp hw) G,
    ← Finset.prod_coe_sort T]
  refine Finset.prod_congr rfl fun p _ => ?_
  symm
  refine Finset.prod_bij (fun q _ => tailPlaceAbove K L p.1 q) ?_ ?_ ?_ ?_
  · intro q _
    rw [Finset.mem_filter, mem_tailPlacesAbove, tailPlaceBelow_tailPlaceAbove]
    exact ⟨p.2, rfl⟩
  · intro q₁ _ q₂ _ hq
    have h' := congrArg Subtype.val hq
    exact Subtype.ext h'
  · intro w hw
    rw [Finset.mem_filter] at hw
    refine ⟨⟨w.1, ⟨?_⟩⟩, Finset.mem_univ _, rfl⟩
    rw [← hw.2]
    rfl
  · intro q _
    rfl

/-- The lower finite tests at the enlarged level `s ∪ T`: `fK` at the places of `s`, the
spherical test of `h p` at the places `p ∈ T`. -/
def levelLowerTests (r : ℕ) {s : Finset (Langlands.Global.FinitePlace K)}
    (T : Finset Tl[s]) (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K (r + 1) v))
    (h : ∀ p : Tl[s], SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r) :
    ∀ v : restrictedSphericalLevel K s T, SchwartzBruhat (FiniteLocalGL K (r + 1) v) := fun v =>
  if hv : v.1 ∈ s then fK ⟨v.1, hv⟩ else finiteSphericalTest v.1 r (h ⟨v.1, hv⟩)

theorem levelLowerTests_of_mem (r : ℕ) {s : Finset (Langlands.Global.FinitePlace K)}
    (T : Finset Tl[s]) (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K (r + 1) v))
    (h : ∀ p : Tl[s], SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r)
    (v : restrictedSphericalLevel K s T) (hv : v.1 ∈ s) :
    levelLowerTests K r T fK h v = fK ⟨v.1, hv⟩ :=
  dif_pos hv

theorem levelLowerTests_of_not_mem (r : ℕ) {s : Finset (Langlands.Global.FinitePlace K)}
    (T : Finset Tl[s]) (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K (r + 1) v))
    (h : ∀ p : Tl[s], SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r)
    (v : restrictedSphericalLevel K s T) (hv : v.1 ∉ s) :
    levelLowerTests K r T fK h v = finiteSphericalTest v.1 r (h ⟨v.1, hv⟩) :=
  dif_neg hv

/-- The upper finite tests at the places above `s ∪ T` for an index `k`: `fL k.1` at the places
above `s`, the spherical test of the component of `k.2` at the places above `T`. -/
def levelUpperTests {s : Finset (Langlands.Global.FinitePlace K)} (T : Finset Tl[s])
    {Idx : Type*}
    (fL : Idx → ∀ w : numberFieldExceptionalPreimage (L := L) s,
      SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (u : ∀ p : Tl[s], (∀ q : FinitePlacesAbove L p.1, SHA[q.1]) →₀ ℂ)
    (k : Idx × (∀ p : T, (u p.1).support)) :
    ∀ w : numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T),
      SchwartzBruhat (FiniteLocalGL L (m + 1) w) := fun w =>
  if hw : w.1 ∈ numberFieldExceptionalPreimage (L := L) s then fL k.1 ⟨w.1, hw⟩
  else finiteSphericalTest w.1 m (tailSphericalElement K L m u k.2 ⟨w.1, hw⟩)

theorem levelUpperTests_of_mem {s : Finset (Langlands.Global.FinitePlace K)}
    (T : Finset Tl[s]) {Idx : Type*}
    (fL : Idx → ∀ w : numberFieldExceptionalPreimage (L := L) s,
      SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (u : ∀ p : Tl[s], (∀ q : FinitePlacesAbove L p.1, SHA[q.1]) →₀ ℂ)
    (k : Idx × (∀ p : T, (u p.1).support))
    (w : numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
    (hw : w.1 ∈ numberFieldExceptionalPreimage (L := L) s) :
    levelUpperTests K L m T fL u k w = fL k.1 ⟨w.1, hw⟩ :=
  dif_pos hw

theorem levelUpperTests_of_not_mem {s : Finset (Langlands.Global.FinitePlace K)}
    (T : Finset Tl[s]) {Idx : Type*}
    (fL : Idx → ∀ w : numberFieldExceptionalPreimage (L := L) s,
      SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (u : ∀ p : Tl[s], (∀ q : FinitePlacesAbove L p.1, SHA[q.1]) →₀ ℂ)
    (k : Idx × (∀ p : T, (u p.1).support))
    (w : numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
    (hw : w.1 ∉ numberFieldExceptionalPreimage (L := L) s) :
    levelUpperTests K L m T fL u k w =
      finiteSphericalTest w.1 m (tailSphericalElement K L m u k.2 ⟨w.1, hw⟩) :=
  dif_neg hw

/-- The tensor over the places of `L` above `p` of the spherical tests of the components of
`α`, read on the local points of `GL_{m+1}(K_p ⊗_K L)`. -/
def tailTensorTest (p : Langlands.Global.FinitePlace K)
    (α : ∀ q : FinitePlacesAbove L p, SHA[q.1]) :
    SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr p))) :=
  TestFunction.pullback (finiteTensorGLCoordinates K L p (m + 1)).toHomeomorph
    (SchwartzBruhat.piTensor fun q => finiteSphericalTest q.1 m (α q))

/-- The grouped upper tests at the enlarged level: `FU` at the places of `s`, the combination
`u p` of spherical tensors at the places `p ∈ T`. -/
def levelMiddleTests {s : Finset (Langlands.Global.FinitePlace K)} (T : Finset Tl[s])
    (FU : ∀ v : s, SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1))))
    (u : ∀ p : Tl[s], (∀ q : FinitePlacesAbove L p.1, SHA[q.1]) →₀ ℂ) :
    ∀ v : restrictedSphericalLevel K s T,
      SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1))) := fun v =>
  if hv : v.1 ∈ s then FU ⟨v.1, hv⟩
  else (u ⟨v.1, hv⟩).sum fun α z => z • tailTensorTest K L m v.1 α

theorem levelMiddleTests_of_mem {s : Finset (Langlands.Global.FinitePlace K)}
    (T : Finset Tl[s])
    (FU : ∀ v : s, SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1))))
    (u : ∀ p : Tl[s], (∀ q : FinitePlacesAbove L p.1, SHA[q.1]) →₀ ℂ)
    (v : restrictedSphericalLevel K s T) (hv : v.1 ∈ s) :
    levelMiddleTests K L m T FU u v = FU ⟨v.1, hv⟩ :=
  dif_pos hv

theorem levelMiddleTests_coe_of_not_mem {s : Finset (Langlands.Global.FinitePlace K)}
    (T : Finset Tl[s])
    (FU : ∀ v : s, SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1))))
    (u : ∀ p : Tl[s], (∀ q : FinitePlacesAbove L p.1, SHA[q.1]) →₀ ℂ)
    (v : restrictedSphericalLevel K s T) (hv : v.1 ∉ s) :
    ((levelMiddleTests K L m T FU u v : SchwartzBruhat _) :
        GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1)) → ℂ) =
      fun x => (u ⟨v.1, hv⟩).sum fun α z => z * ∏ q : FinitePlacesAbove L v.1,
        finiteSphericalTest q.1 m (α q) (finiteTensorGLCoordinates K L v.1 (m + 1) x q) := by
  funext x
  have e : levelMiddleTests K L m T FU u v =
      (u ⟨v.1, hv⟩).sum fun α z => z • tailTensorTest K L m v.1 α := dif_neg hv
  rw [e]
  simp only [Finsupp.sum, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rfl

/-- The grouped upper tests at the enlarged level satisfy the summation hypothesis of the tensor
trace comparison when the original ones do at `s`. -/
theorem levelTensorSum {s : Finset (Langlands.Global.FinitePlace K)} (T : Finset Tl[s])
    {Idx : Type*} [Fintype Idx] (cU : Idx → ℂ)
    (fL : Idx → ∀ w : numberFieldExceptionalPreimage (L := L) s,
      SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (FU : ∀ v : s, SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1))))
    (u : ∀ p : Tl[s], (∀ q : FinitePlacesAbove L p.1, SHA[q.1]) →₀ ℂ)
    (hSum : ∀ x : ∀ v : s, GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1)),
      ∑ k, cU k * ∏ v, finiteWeilLocalTensorTest K L (m + 1) s (fL k) v (x v) =
        ∏ v, FU v (x v))
    (x : ∀ v : restrictedSphericalLevel K s T,
      GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1))) :
    ∑ k : Idx × (∀ p : T, (u p.1).support), (cU k.1 * ∏ p, u p.1 (k.2 p).1) *
        ∏ v, finiteWeilLocalTensorTest K L (m + 1) (restrictedSphericalLevel K s T)
          (levelUpperTests K L m T fL u k) v (x v) =
      ∏ v, levelMiddleTests K L m T FU u v (x v) := by
  have hA (k : Idx × (∀ p : T, (u p.1).support)) (v : s) :
      finiteWeilLocalTensorTest K L (m + 1) (restrictedSphericalLevel K s T)
          (levelUpperTests K L m T fL u k) ⟨v.1, mem_level_of_mem T v.2⟩
          (x ⟨v.1, mem_level_of_mem T v.2⟩) =
        finiteWeilLocalTensorTest K L (m + 1) s (fL k.1) v (x ⟨v.1, mem_level_of_mem T v.2⟩) := by
    simp only [finiteWeilLocalTensorTest, TestFunction.pullback_apply,
      SchwartzBruhat.piTensor_apply]
    refine Finset.prod_congr rfl fun q _ => ?_
    have hq : (finitePreimagePlace K L (restrictedSphericalLevel K s T)
        ⟨v.1, mem_level_of_mem T v.2⟩ q).1 ∈ numberFieldExceptionalPreimage (L := L) s :=
      (finitePreimagePlace K L s v q).2
    rw [levelUpperTests_of_mem K L m T fL u k _ hq]
    rfl
  have hB (k : Idx × (∀ p : T, (u p.1).support)) (p : T) :
      finiteWeilLocalTensorTest K L (m + 1) (restrictedSphericalLevel K s T)
          (levelUpperTests K L m T fL u k) ⟨p.1.1, mem_level_of_tail p⟩
          (x ⟨p.1.1, mem_level_of_tail p⟩) =
        ∏ q : FinitePlacesAbove L p.1.1, finiteSphericalTest q.1 m ((k.2 p).1 q)
          (finiteTensorGLCoordinates K L p.1.1 (m + 1) (x ⟨p.1.1, mem_level_of_tail p⟩) q) := by
    simp only [finiteWeilLocalTensorTest, TestFunction.pullback_apply,
      SchwartzBruhat.piTensor_apply]
    refine Finset.prod_congr rfl fun q _ => ?_
    have hq : (finitePreimagePlace K L (restrictedSphericalLevel K s T)
        ⟨p.1.1, mem_level_of_tail p⟩ q).1 ∉ numberFieldExceptionalPreimage (L := L) s :=
      (tailPlaceAbove K L p.1 q).2
    rw [levelUpperTests_of_not_mem K L m T fL u k _ hq,
      ← tailSphericalElement_tailPlaceAbove K L m u k.2 p q]
    rfl
  calc ∑ k : Idx × (∀ p : T, (u p.1).support), (cU k.1 * ∏ p, u p.1 (k.2 p).1) *
        ∏ v, finiteWeilLocalTensorTest K L (m + 1) (restrictedSphericalLevel K s T)
          (levelUpperTests K L m T fL u k) v (x v)
      = ∑ k : Idx × (∀ p : T, (u p.1).support), (cU k.1 * ∏ p, u p.1 (k.2 p).1) *
          ((∏ v : s, finiteWeilLocalTensorTest K L (m + 1) s (fL k.1) v
              (x ⟨v.1, mem_level_of_mem T v.2⟩)) *
            ∏ p : T, ∏ q : FinitePlacesAbove L p.1.1, finiteSphericalTest q.1 m ((k.2 p).1 q)
              (finiteTensorGLCoordinates K L p.1.1 (m + 1) (x ⟨p.1.1, mem_level_of_tail p⟩) q)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [prod_restrictedSphericalLevel K s T]
        congr 2
        · exact Finset.prod_congr rfl fun v _ => hA k v
        · exact Finset.prod_congr rfl fun p _ => hB k p
    _ = (∑ k, cU k * ∏ v : s, finiteWeilLocalTensorTest K L (m + 1) s (fL k) v
            (x ⟨v.1, mem_level_of_mem T v.2⟩)) *
          ∏ p : T, (u p.1).sum fun a z => z * ∏ q : FinitePlacesAbove L p.1.1,
            finiteSphericalTest q.1 m (a q)
              (finiteTensorGLCoordinates K L p.1.1 (m + 1) (x ⟨p.1.1, mem_level_of_tail p⟩) q) :=
        sum_prod_finsupp_expand T u cU
          (fun k₁ => ∏ v : s, finiteWeilLocalTensorTest K L (m + 1) s (fL k₁) v
            (x ⟨v.1, mem_level_of_mem T v.2⟩))
          (fun p a => ∏ q : FinitePlacesAbove L p.1.1, finiteSphericalTest q.1 m (a q)
            (finiteTensorGLCoordinates K L p.1.1 (m + 1) (x ⟨p.1.1, mem_level_of_tail p⟩) q))
    _ = ∏ v, levelMiddleTests K L m T FU u v (x v) := by
        rw [hSum (fun v => x ⟨v.1, mem_level_of_mem T v.2⟩), prod_restrictedSphericalLevel K s T]
        congr 1
        · exact Finset.prod_congr rfl fun v _ => by
            rw [levelMiddleTests_of_mem K L m T FU u _ v.2]
        · exact Finset.prod_congr rfl fun p _ => by
            rw [levelMiddleTests_coe_of_not_mem K L m T FU u ⟨p.1.1, mem_level_of_tail p⟩ p.1.2]

/-- The tensor test at the enlarged level `s ∪ T` is the restricted test of the spherical
insertion of `h` at `T` into the fixed tests `fK`. -/
theorem lowerLevelTest_eq (r : ℕ) {s : Finset (Langlands.Global.FinitePlace K)}
    (T : Finset Tl[s])
    (bK : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin (r + 1)) a.Completion, ℂ))
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K (r + 1) v))
    (h : ∀ p : Tl[s], SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r) :
    (fun g => test K (r + 1) (restrictedSphericalLevel K s T) (archimedeanTensorTest K (r + 1) bK)
        (levelLowerTests K r T fK h) (GeneralLinearGroupPoints.adelicHomeomorph K (r + 1) g)) =
      restrictedSpectralTest K (restrictedSphericalLevel K s T)
        (baseSpectralIntegralSubgroup K (r + 1))
        ((archimedeanTensorTest K (r + 1) bK : InfiniteAdelicGL K (r + 1) → ℂ) ∘
          GeneralLinearGroupPoints.infiniteHomeomorph K (r + 1))
        (restrictedSphericalFiniteTests K (baseSpectralIntegralSubgroup K (r + 1))
          (isCompact_glIntegralSubgroup K (r + 1)) s
          (fun p : Tl[s] => baseSpectralSphericalTest K r p.1)
          (fun p => if hp : p ∈ s then baseSpectralFiniteTest K (r + 1) p (fK ⟨p, hp⟩) else
            TestFunction.characteristic (baseSpectralIntegralSubgroup K (r + 1) p).isClopen
              (isCompact_glIntegralSubgroup K (r + 1) p))
          T h) := by
  rw [baseRestrictedSpectralTest]
  refine congrArg (restrictedSpectralTest K (restrictedSphericalLevel K s T)
    (baseSpectralIntegralSubgroup K (r + 1)) _) ?_
  funext v
  by_cases hv : v.1 ∈ s
  · rw [levelLowerTests_of_mem K r T fK h v hv]
    simp only [restrictedSphericalFiniteTests, paddedSphericalTests, dif_pos hv]
  · rw [levelLowerTests_of_not_mem K r T fK h v hv]
    simp only [restrictedSphericalFiniteTests, paddedSphericalTests, dif_neg hv,
      if_pos (tail_mem_of_mem_level v.2 hv)]
    exact (baseSpectralSphericalTest_eq_baseSpectralFiniteTest K r v.1 _).symm

/-- The upper tensor test at the places above `s ∪ T` for an index `k` is the restricted test of
the spherical insertion at the places above `T` into the fixed tests `fL k.1`. -/
theorem upperLevelTest_eq {s : Finset (Langlands.Global.FinitePlace K)} (T : Finset Tl[s])
    (bL : ∀ w : Langlands.Global.InfinitePlace L, C_c(GL (Fin (m + 1)) w.Completion, ℂ))
    {Idx : Type*}
    (fL : Idx → ∀ w : numberFieldExceptionalPreimage (L := L) s,
      SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (u : ∀ p : Tl[s], (∀ q : FinitePlacesAbove L p.1, SHA[q.1]) →₀ ℂ)
    (k : Idx × (∀ p : T, (u p.1).support)) :
    (fun g => test L (m + 1) (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
        (archimedeanTensorTest L (m + 1) bL) (levelUpperTests K L m T fL u k)
        (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g)) =
      restrictedSpectralTest L
        (restrictedSphericalLevel L (numberFieldExceptionalPreimage (L := L) s)
          (tailPlacesAbove K L T))
        (baseSpectralIntegralSubgroup L (m + 1))
        ((archimedeanTensorTest L (m + 1) bL : InfiniteAdelicGL L (m + 1) → ℂ) ∘
          GeneralLinearGroupPoints.infiniteHomeomorph L (m + 1))
        (restrictedSphericalFiniteTests L (baseSpectralIntegralSubgroup L (m + 1))
          (isCompact_glIntegralSubgroup L (m + 1)) (numberFieldExceptionalPreimage (L := L) s)
          (fun w : Tu[s] => baseSpectralSphericalTest L m w.1)
          (fun w => if hw : w ∈ numberFieldExceptionalPreimage (L := L) s then
            baseSpectralFiniteTest L (m + 1) w (fL k.1 ⟨w, hw⟩) else
            TestFunction.characteristic (baseSpectralIntegralSubgroup L (m + 1) w).isClopen
              (isCompact_glIntegralSubgroup L (m + 1) w))
          (tailPlacesAbove K L T) (tailSphericalElement K L m u k.2)) := by
  rw [baseRestrictedSpectralTest]
  have key : ∀ (s₁ s₂ : Finset (Langlands.Global.FinitePlace L)) (e : s₁ = s₂)
      (f₁ : ∀ v : s₁, SchwartzBruhat (PlaceGroupPoints L (cyclicBaseGroup L (m + 1)) (.inr v.1)))
      (f₂ : ∀ v : s₂, SchwartzBruhat (PlaceGroupPoints L (cyclicBaseGroup L (m + 1)) (.inr v.1))),
      (∀ w (h₁ : w ∈ s₁) (h₂ : w ∈ s₂), f₁ ⟨w, h₁⟩ = f₂ ⟨w, h₂⟩) →
      restrictedSpectralTest L s₁ (baseSpectralIntegralSubgroup L (m + 1))
          ((archimedeanTensorTest L (m + 1) bL : InfiniteAdelicGL L (m + 1) → ℂ) ∘
            GeneralLinearGroupPoints.infiniteHomeomorph L (m + 1)) f₁ =
        restrictedSpectralTest L s₂ (baseSpectralIntegralSubgroup L (m + 1))
          ((archimedeanTensorTest L (m + 1) bL : InfiniteAdelicGL L (m + 1) → ℂ) ∘
            GeneralLinearGroupPoints.infiniteHomeomorph L (m + 1)) f₂ := by
    rintro s₁ s₂ rfl f₁ f₂ hf
    have : f₁ = f₂ := funext fun v => hf v.1 v.2 v.2
    rw [this]
  refine key _ _ (preimage_restrictedSphericalLevel K L T) _ _ fun w h₁ h₂ => ?_
  by_cases hw : w ∈ numberFieldExceptionalPreimage (L := L) s
  · rw [levelUpperTests_of_mem K L m T fL u k ⟨w, h₁⟩ hw]
    simp only [restrictedSphericalFiniteTests, paddedSphericalTests, dif_pos hw]
  · have hwT : (⟨w, hw⟩ : Tu[s]) ∈ tailPlacesAbove K L T := Finset.mem_subtype.mpr h₁
    rw [levelUpperTests_of_not_mem K L m T fL u k ⟨w, h₁⟩ hw]
    simp only [restrictedSphericalFiniteTests, paddedSphericalTests, dif_neg hw, if_pos hwT]
    exact (baseSpectralSphericalTest_eq_baseSpectralFiniteTest L m w _).symm

end TailPlaces

set_option hygiene false in
local notation "N" => ((m + 1) * l + m + 1)
set_option hygiene false in
local notation "Hₙ" => cyclicBaseGroup L (m + 1)
set_option hygiene false in
local notation "Gₙ" => cyclicBaseGroup K N

variable (hPDL hPDK : ParabolicDynamicStatement.{u})
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₙ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH) [(Measure.haar : Measure (normOneSubgroup L Hₙ)).IsMulRightInvariant]
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₙ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG] (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG)
  (hcG : IsCentral iG) [(Measure.haar : Measure (normOneSubgroup K Gₙ)).IsMulRightInvariant]
  (detChar : HeckeCharacter K) (hdetChar : detChar.HasFiniteOrder)
  (μG : (i : Place K) → Measure (GeneralLinear N (placeCompletion K i)))
  (μH : (i : Place K) → Measure (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L i)))
  (Δ : (i : Place K) → GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L i) → ℂ)
  (νK : Measure (InfiniteAdelicGL K N)) (νL : Measure (InfiniteAdelicGL L (m + 1)))
  (s : Finset (Langlands.Global.FinitePlace K)) (c : ℝ)

set_option hygiene false in
local notation "SU" => numberFieldExceptionalPreimage (L := L) s
set_option hygiene false in
local notation "TailK" => {p : Langlands.Global.FinitePlace K // p ∉ s}
set_option hygiene false in
local notation "TailL" => {w : Langlands.Global.FinitePlace L // w ∉ SU}
set_option hygiene false in
local notation "dK" => GeneralLinearGroupPoints.infiniteHomeomorph K N
set_option hygiene false in
local notation "dL" => GeneralLinearGroupPoints.infiniteHomeomorph L (m + 1)
set_option hygiene false in
local notation "mInfK" => νK.map (dK).symm
set_option hygiene false in
local notation "mInfL" => νL.map (dL).symm
set_option hygiene false in
local notation "hGL" => isConnectedReductive_generalLinear L (Fin (m + 1))
set_option hygiene false in
local notation "hGK" => isConnectedReductive_generalLinear K (Fin N)
set_option hygiene false in
local notation "SL" => fullAEL2CuspidalSubmodule L Hₙ hPDL hGL TH iH hiH IH eH hcH
set_option hygiene false in
local notation "UL" => baseSpectralIntegralSubgroup L (m + 1)
set_option hygiene false in
local notation "UK" => baseSpectralIntegralSubgroup K N
set_option hygiene false in
local notation "FactorsL" P => RestrictedCuspidalTraceFactors L Hₙ hPDL hGL TH iH hiH IH eH hcH
  UL (baseSpectralFiniteHaar L (m + 1)) mInfL Measure.haar P
set_option hygiene false in
local notation "FactorsK" P => RestrictedCuspidalTraceFactors K Gₙ hPDK hGK TG iG hiG IG eG hcG
  UK (baseSpectralFiniteHaar K N) mInfK Measure.haar P
set_option hygiene false in
local notation "ωK" => (adelicUnitaryDeterminant K N detChar hdetChar).toMonoidHom
set_option hygiene false in
local notation "hΓK" =>
  adelicUnitaryDeterminant_trivial_positiveRational K N detChar hdetChar TG iG IG eG
set_option hygiene false in
local notation "SpectraK" => GeneralLinearCharacterCuspidalSpectra K N hPDK TG iG hiG IG eG hcG ωK
  hΓK (adelicUnitaryDeterminant K N detChar hdetChar).continuous
  (adelicUnitaryDeterminant_trivial_radical K N detChar hdetChar hPDK)
set_option hygiene false in
local notation "JL" => (positiveQuotientCharacterMultiplier K (cyclicBaseGroup K ((m + 1) * (l + 1)))
  TG iG hiG IG eG hcG ωK hΓK
  (adelicUnitaryDeterminant K N detChar hdetChar).continuous).toContinuousLinearEquiv.toContinuousLinearMap
set_option hygiene false in
local notation "JK" => (positiveQuotientCharacterMultiplier K Gₙ TG iG hiG IG eG hcG ωK hΓK
  (adelicUnitaryDeterminant K N detChar hdetChar).continuous).toContinuousLinearEquiv.toContinuousLinearMap
set_option hygiene false in
local notation "FixedK" D => {Q : (D).summands // (D).perm Q = Q}
set_option hygiene false in
local notation "emb[" i "]" => algebraRestrictionEmbedding
  (show Module.Basis (Fin (l + 1)) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
    b.baseChange (placeCompletion K i)) (m + 1)
set_option hygiene false in
local notation "ωloc[" i "]" => MonoidHom.comp ωK ((AdelicGroupPoints.ofPlace K Gₙ i).comp
  (localGLEquiv K N i).symm.toMonoidHom)
set_option hygiene false in
local notation "unitL" => fun w => TestFunction.characteristic (UL w).isClopen
  (isCompact_glIntegralSubgroup L (m + 1) w)
set_option hygiene false in
local notation "unitK" => fun p => TestFunction.characteristic (UK p).isClopen
  (isCompact_glIntegralSubgroup K N p)
set_option hygiene false in
local notation "G'" => cyclicBaseGroup K ((m + 1) * (l + 1))

set_option hygiene false in
local notation "hωK" => (adelicUnitaryDeterminant K N detChar hdetChar).continuous

/-- The facts about the lower tensor test at the rank `n` used by the expansion of the twisted
trace: integrability, trace class and cuspidal image of the integrated operator, and the value
`z` of the trace of its composite with the multiplier by `ω`. The rank is a parameter, so that
the equal ranks `(m + 1) * (l + 1)` of the tensor trace comparison and `(m + 1) * l + m + 1` of
the expansion are compared as parameters. -/
def LowerLevelPackage (n : ℕ) (hPD : ParabolicDynamicStatement.{u})
    (Z : CommGroupScheme (Spec (CommRingCat.of K))) (j : Z.toGrp ⟶ cyclicBaseGroup K n)
    (hj : Function.Injective (characterRestrict j)) [(characterRestrict j).range.FiniteIndex]
    (Iz : Type u) [Fintype Iz] (ez : Z.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) Iz)
    (hcz : IsCentral j)
    [(Measure.haar : Measure (normOneSubgroup K (cyclicBaseGroup K n))).IsMulRightInvariant]
    (ω : AdelicGroupPoints K (cyclicBaseGroup K n) →* Circle)
    (hΓ : ∀ g ∈ positiveRationalSubgroup K (cyclicBaseGroup K n) Z j, ω g = 1)
    (hω : Continuous ω) (s' : Finset (Langlands.Global.FinitePlace K))
    (bA : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin n) a.Completion, ℂ))
    (f : ∀ v : s', SchwartzBruhat (FiniteLocalGL K n v)) (z : ℂ) : Prop :=
  ∃ hφ : Integrable (fun g => test K n s' (archimedeanTensorTest K n bA) f
      (GeneralLinearGroupPoints.adelicHomeomorph K n g))
      (Measure.haar : Measure (AdelicGroupPoints K (cyclicBaseGroup K n))),
    IsTraceClass (haarQuotientL2IntegratedAction K (cyclicBaseGroup K n) Z j hj Iz ez hcz
      Measure.haar _ hφ) ∧
    (∀ x, haarQuotientL2IntegratedAction K (cyclicBaseGroup K n) Z j hj Iz ez hcz Measure.haar _
        hφ x ∈
      fullAEL2CuspidalSubmodule K (cyclicBaseGroup K n) hPD
        (isConnectedReductive_generalLinear K (Fin n)) Z j hj Iz ez hcz) ∧
    operatorTrace ((haarQuotientL2IntegratedAction K (cyclicBaseGroup K n) Z j hj Iz ez hcz
        Measure.haar _ hφ).comp
      (positiveQuotientCharacterMultiplier K (cyclicBaseGroup K n) Z j hj Iz ez hcz ω hΓ
        hω).toContinuousLinearEquiv.toContinuousLinearMap) = z

/-- The facts of `LowerLevelPackage` for the tensor test at the enlarged level `s ∪ T`, stated
for the restricted test of the spherical insertion of `h` at `T` into the fixed tests `fK`
(`lowerLevelTest_eq`), in the form used by the expansion of the twisted trace. -/
theorem lowerLevelPackage_restricted (r : ℕ) (hPD : ParabolicDynamicStatement.{u})
    (Z : CommGroupScheme (Spec (CommRingCat.of K))) (j : Z.toGrp ⟶ cyclicBaseGroup K (r + 1))
    (hj : Function.Injective (characterRestrict j)) [(characterRestrict j).range.FiniteIndex]
    (Iz : Type u) [Fintype Iz] (ez : Z.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) Iz)
    (hcz : IsCentral j)
    [(Measure.haar : Measure (normOneSubgroup K (cyclicBaseGroup K (r + 1)))).IsMulRightInvariant]
    (ω : AdelicGroupPoints K (cyclicBaseGroup K (r + 1)) →* Circle)
    (hΓ : ∀ g ∈ positiveRationalSubgroup K (cyclicBaseGroup K (r + 1)) Z j, ω g = 1)
    (hω : Continuous ω) {s : Finset (Langlands.Global.FinitePlace K)}
    (T : Finset {p : Langlands.Global.FinitePlace K // p ∉ s})
    (bK : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin (r + 1)) a.Completion, ℂ))
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K (r + 1) v))
    (h : ∀ p : {p : Langlands.Global.FinitePlace K // p ∉ s},
      SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r) (z : ℂ)
    (hpkg : LowerLevelPackage K (r + 1) hPD Z j hj Iz ez hcz ω hΓ hω
      (restrictedSphericalLevel K s T) bK (levelLowerTests K r T fK h) z) :
    ∃ hφ : Integrable (restrictedSpectralTest K (restrictedSphericalLevel K s T)
        (baseSpectralIntegralSubgroup K (r + 1))
        ((archimedeanTensorTest K (r + 1) bK : InfiniteAdelicGL K (r + 1) → ℂ) ∘
          GeneralLinearGroupPoints.infiniteHomeomorph K (r + 1))
        (restrictedSphericalFiniteTests K (baseSpectralIntegralSubgroup K (r + 1))
          (isCompact_glIntegralSubgroup K (r + 1)) s
          (fun p : {p : Langlands.Global.FinitePlace K // p ∉ s} => baseSpectralSphericalTest K r p.1)
          (fun p => if hp : p ∈ s then baseSpectralFiniteTest K (r + 1) p (fK ⟨p, hp⟩) else
            TestFunction.characteristic (baseSpectralIntegralSubgroup K (r + 1) p).isClopen
              (isCompact_glIntegralSubgroup K (r + 1) p))
          T h))
        (Measure.haar : Measure (AdelicGroupPoints K (cyclicBaseGroup K (r + 1)))),
      IsTraceClass (haarQuotientL2IntegratedAction K (cyclicBaseGroup K (r + 1)) Z j hj Iz ez hcz
        Measure.haar _ hφ) ∧
      (∀ x, haarQuotientL2IntegratedAction K (cyclicBaseGroup K (r + 1)) Z j hj Iz ez hcz
          Measure.haar _ hφ x ∈
        fullAEL2CuspidalSubmodule K (cyclicBaseGroup K (r + 1)) hPD
          (isConnectedReductive_generalLinear K (Fin (r + 1))) Z j hj Iz ez hcz) ∧
      operatorTrace ((haarQuotientL2IntegratedAction K (cyclicBaseGroup K (r + 1)) Z j hj Iz ez
          hcz Measure.haar _ hφ).comp
        (positiveQuotientCharacterMultiplier K (cyclicBaseGroup K (r + 1)) Z j hj Iz ez hcz ω hΓ
          hω).toContinuousLinearEquiv.toContinuousLinearMap) = z := by
  rw [← lowerLevelTest_eq K r T bK fK h]
  exact hpkg

set_option maxHeartbeats 8000000 in
/-- The tensor trace comparison at the enlarged level `s ∪ T`, with its lower conclusion stated
at the rank `(m + 1) * l + m + 1`. -/
theorem levelTraceComparison
    (hS : ∀ s' : Finset (Langlands.Global.FinitePlace K), s ⊆ s' →
      CyclicInductionLevelTests K L (l + 1) b (m + 1) hPDL hPDK hGL TH iH hiH IH eH hcH hGK TG
        iG hiG IG eG hcG ωK μG μH Δ (numberFieldLevelPlaces K s')
        (CyclicInductionTraceIdentity K L (l + 1) (m + 1) TH iH hiH IH eH hcH TG iG hiG IG eG hcG
          JL c))
    (hνK : νK.IsHaarMeasure) (hνL : νL.IsHaarMeasure)
    (bK : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin N) a.Completion, ℂ))
    (bL : ∀ w : Langlands.Global.InfinitePlace L, C_c(GL (Fin (m + 1)) w.Completion, ℂ))
    (aK aK' : ArchimedeanGL.SmoothCompactKernel K N)
    (aL aL' : ArchimedeanGL.SmoothCompactKernel L (m + 1))
    (hKconv : convolutionIntegral νK aK.val.val aK'.val.val =
      (archimedeanTensorTest K N bK : InfiniteAdelicGL K N → ℂ))
    (hLconv : convolutionIntegral νL aL.val.val aL'.val.val =
      (archimedeanTensorTest L (m + 1) bL : InfiniteAdelicGL L (m + 1) → ℂ))
    (hArch : ∀ a : Langlands.Global.InfinitePlace K,
      AreWeightedTransferMatching emb[.inl a] ωloc[.inl a] (Δ (.inl a)) (μG (.inl a))
        (μH (.inl a)) (bK a)
        (fun x => ∏ w : InfinitePlacesAbove L a,
          bL w.1 (infiniteWeilMatrixCoordinates K L a (m + 1) x w)))
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v)) {Idx : Type uι} [Fintype Idx]
    (cU : Idx → ℂ) (fL : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (FU : ∀ v : s, SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1))))
    (hSum : ∀ x : ∀ v : s, GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1)),
      ∑ k, cU k * ∏ v, finiteWeilLocalTensorTest K L (m + 1) s (fL k) v (x v) =
        ∏ v, FU v (x v))
    (hFin : ∀ v : s, AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1))
      (μG (.inr v.1)) (μH (.inr v.1)) (fK v) (FU v))
    (hv₀ : ∃ v₀ : s, (∀ g, fK v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ h, FU v₀ h ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] h))
    (hcK : ∃ v : s, HasVanishingConstantTerms (fK v : FiniteLocalGL K N v → ℂ))
    (hcL : ∃ w : SU, ∀ k, HasVanishingConstantTerms (fL k w : FiniteLocalGL L (m + 1) w → ℂ))
    (heK : ∃ v : s, ∀ g, fK v g ≠ 0 → IsRegularElliptic g)
    (heL : ∃ w : SU, ∀ k g, fL k w g ≠ 0 → IsRegularElliptic g)
    (T : Finset TailK)
    (h : ∀ p : TailK, SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m))
    (u : ∀ p : TailK,
      (∀ q : FinitePlacesAbove L p.1, SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m) →₀ ℂ)
    (hT : ∀ p ∈ T, AreWeightedTransferMatching emb[.inr p.1] ωloc[.inr p.1] (Δ (.inr p.1))
      (μG (.inr p.1)) (μH (.inr p.1)) (finiteSphericalTest p.1 ((m + 1) * l + m) (h p))
      (fun x : GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr p.1)) =>
        (u p).sum fun α z => z * ∏ q : FinitePlacesAbove L p.1,
          finiteSphericalTest q.1 m (α q) (finiteTensorGLCoordinates K L p.1 (m + 1) x q))) :
    (∀ k : Idx × (∀ p : T, (u p.1).support), ∃ hk : Integrable (fun g => test L (m + 1)
        (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
        (archimedeanTensorTest L (m + 1) bL) (levelUpperTests K L m T fL u k)
        (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g))
        (Measure.haar : Measure (AdelicGroupPoints L Hₙ)),
      IsTraceClass (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ hk) ∧
      ∀ x, haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ hk x ∈ SL) ∧
    ∃ (hF : Integrable (fun g => ∑ k : Idx × (∀ p : T, (u p.1).support),
        (cU k.1 * ∏ p, u p.1 (k.2 p).1) * test L (m + 1)
          (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
          (archimedeanTensorTest L (m + 1) bL) (levelUpperTests K L m T fL u k)
          (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g))
        (Measure.haar : Measure (AdelicGroupPoints L Hₙ))) (z : ℂ),
      LowerLevelPackage K N hPDK TG iG hiG IG eG hcG ωK hΓK hωK (restrictedSphericalLevel K s T)
        bK (levelLowerTests K ((m + 1) * l + m) T fK h) z ∧
      operatorTrace (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ hF) =
        ((l + 1 : ℕ) : ℂ) * (c : ℂ) * z := by
  have hss' : s ⊆ restrictedSphericalLevel K s T := Finset.subset_union_left
  have hSU (w : Langlands.Global.FinitePlace L) (hw : w ∈ SU) :
      w ∈ numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T) := by
    rw [mem_numberFieldExceptionalPreimage] at hw ⊢
    exact hss' hw
  -- the hypotheses of the tensor trace comparison at the level `s ∪ T`
  have hFin' (v : restrictedSphericalLevel K s T) :
      AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1)) (μG (.inr v.1))
        (μH (.inr v.1)) (levelLowerTests K ((m + 1) * l + m) T fK h v)
        (levelMiddleTests K L m T FU u v) := by
    by_cases hv : v.1 ∈ s
    · rw [levelLowerTests_of_mem K _ T fK h v hv, levelMiddleTests_of_mem K L m T FU u v hv]
      exact hFin ⟨v.1, hv⟩
    · rw [levelLowerTests_of_not_mem K _ T fK h v hv,
        levelMiddleTests_coe_of_not_mem K L m T FU u v hv]
      exact hT ⟨v.1, hv⟩ (tail_mem_of_mem_level v.2 hv)
  have hv₀' : ∃ v₀ : restrictedSphericalLevel K s T,
      (∀ g, levelLowerTests K ((m + 1) * l + m) T fK h v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ x, levelMiddleTests K L m T FU u v₀ x ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] x) := by
    obtain ⟨v₀, h₁, h₂⟩ := hv₀
    refine ⟨⟨v₀.1, hss' v₀.2⟩, ?_, ?_⟩
    · rw [levelLowerTests_of_mem K _ T fK h ⟨v₀.1, hss' v₀.2⟩ v₀.2]
      exact h₁
    · rw [levelMiddleTests_of_mem K L m T FU u ⟨v₀.1, hss' v₀.2⟩ v₀.2]
      exact h₂
  have hcK' : ∃ v : restrictedSphericalLevel K s T, HasVanishingConstantTerms
      (levelLowerTests K ((m + 1) * l + m) T fK h v : FiniteLocalGL K N v → ℂ) := by
    obtain ⟨v, hv⟩ := hcK
    refine ⟨⟨v.1, hss' v.2⟩, ?_⟩
    rw [levelLowerTests_of_mem K _ T fK h ⟨v.1, hss' v.2⟩ v.2]
    exact hv
  have hcL' : ∃ w : numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T),
      ∀ k, HasVanishingConstantTerms
        (levelUpperTests K L m T fL u k w : FiniteLocalGL L (m + 1) w → ℂ) := by
    obtain ⟨w, hw⟩ := hcL
    refine ⟨⟨w.1, hSU w.1 w.2⟩, fun k => ?_⟩
    rw [levelUpperTests_of_mem K L m T fL u k ⟨w.1, hSU w.1 w.2⟩ w.2]
    exact hw k.1
  have heK' : ∃ v : restrictedSphericalLevel K s T,
      ∀ g, levelLowerTests K ((m + 1) * l + m) T fK h v g ≠ 0 → IsRegularElliptic g := by
    obtain ⟨v, hv⟩ := heK
    refine ⟨⟨v.1, hss' v.2⟩, ?_⟩
    rw [levelLowerTests_of_mem K _ T fK h ⟨v.1, hss' v.2⟩ v.2]
    exact hv
  have heL' : ∃ w : numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T),
      ∀ k g, levelUpperTests K L m T fL u k w g ≠ 0 → IsRegularElliptic g := by
    obtain ⟨w, hw⟩ := heL
    refine ⟨⟨w.1, hSU w.1 w.2⟩, fun k => ?_⟩
    rw [levelUpperTests_of_mem K L m T fL u k ⟨w.1, hSU w.1 w.2⟩ w.2]
    exact hw k.1
  -- the tensor trace comparison at the level `s ∪ T`
  have key := cyclicInductionTensorTraceComparison K L (l + 1) b (m + 1) hPDL hPDK hGL TH iH hiH
    IH eH hcH hGK TG iG hiG IG eG hcG ωK μG μH Δ JL (restrictedSphericalLevel K s T) bK bL
    (levelLowerTests K ((m + 1) * l + m) T fK h)
    (fun k : Idx × (∀ p : T, (u p.1).support) => cU k.1 * ∏ p, u p.1 (k.2 p).1)
    (levelUpperTests K L m T fL u) (levelMiddleTests K L m T FU u) c (hS _ hss')
    (Nat.succ_pos m) (Nat.succ_pos l) νK νL hνK hνL aK aK' aL aL' hKconv hLconv hArch
    (levelTensorSum K L m T cU fL FU u hSum) hFin' hv₀' hcK' hcL' heK' heL'
  obtain ⟨hfk, ⟨hφi, hφtc, hφcusp⟩, hF, hφ2, -, -, heq⟩ := key
  -- the lower conclusion at the rank `(m + 1) * (l + 1)` of the tensor trace comparison
  have hpkg : LowerLevelPackage K ((m + 1) * (l + 1)) hPDK TG iG hiG IG eG hcG ωK hΓK hωK
      (restrictedSphericalLevel K s T) bK (levelLowerTests K ((m + 1) * l + m) T fK h)
      (operatorTrace ((haarQuotientL2IntegratedAction K G' TG iG hiG IG eG hcG Measure.haar _
        hφ2).comp JL)) :=
    ⟨hφi, hφtc, hφcusp, rfl⟩
  exact ⟨hfk, hF, _, hpkg, heq⟩

end Comparison

end Langlands.TraceFormula.CyclicInductionFactored
