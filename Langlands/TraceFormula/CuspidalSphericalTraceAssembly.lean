import Langlands.BaseChange.UnramifiedBaseChangeAdjoint
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.TraceFormula.CuspidalHeckeTraceAssembly
import Langlands.TraceFormula.PureHeckeTraceWeights

/-! # Cuspidal trace comparison from pure spherical arrays -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Langlands.TraceFormula

open Langlands.Automorphic Langlands.Automorphic.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.HarmonicAnalysis Langlands.Unramified
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u uV uW uX uI uJ

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

local instance sphericalTraceRationalGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance sphericalTraceContinuousGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance sphericalTraceSmoothGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance sphericalTraceFormsGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance sphericalTraceLocalGroup {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : FinitePlace F} (D : LocalRealization F n v) : AddCommGroup D.Space :=
  Submodule.addCommGroup _

/-- The character of a pure tensor multiplies the individual character values. -/
def productSphericalCharacter {Q : Type*} [Fintype Q] {H : Q → Type*}
    [∀ q, Semiring (H q)] [∀ q, Algebra ℂ (H q)]
    (χ : ∀ q, H q →ₐ[ℂ] ℂ) : ((q : Q) → H q) →* ℂ where
  toFun h := ∏ q, χ q (h q)
  map_one' := by simp
  map_mul' h k := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

/-- The product character determines all its coordinate characters. -/
theorem productSphericalCharacter_injective {Q : Type*} [Fintype Q] {H : Q → Type*}
    [∀ q, Semiring (H q)] [∀ q, Algebra ℂ (H q)] :
    Function.Injective (productSphericalCharacter (H := H)) := by
  classical
  intro χ η heq
  funext q
  apply AlgHom.ext
  intro h
  have hvalue (ν : ∀ q, H q →ₐ[ℂ] ℂ) :
      productSphericalCharacter ν (Pi.mulSingle q h) = ν q h := by
    change (∏ j, ν j (Pi.mulSingle q h j)) = _
    rw [Finset.prod_eq_single_of_mem q (Finset.mem_univ q)]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one]
  exact (hvalue χ).symm.trans ((DFunLike.congr_fun heq _).trans (hvalue η))

section Assembly

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
  {r : ℕ} (v : FinitePlace F)
  [T2Space (GeneralLinear (r + 1) (v.adicCompletion F))]
  [LocallyCompactSpace (GeneralLinear (r + 1) (v.adicCompletion F))]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) (v.adicCompletion F))]
  [MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F))]
  [BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F))]

/-- Trace expansions for matched pure spherical arrays. The character of an
ordinary factor is evaluated on the product of the base changes of the upper
functions. The distinguished upper character and the ordinary characters have
actual Satake labels off finite sets. -/
def HasCuspidalSphericalTraceComparison
    (T : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{u, uW} T)
    (μ : Measure (GeneralLinear (r + 1) (v.adicCompletion F))) [μ.IsHaarMeasure]
    {X : Type uX} (f : X → SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion F)))
    (twisted : X → ℂ) : Prop :=
  ∃ (I : Type uI) (J : Type uJ) (B : Finset (FinitePlace F)),
    let V := {p : FinitePlace F // p ∉ B}
    let H (p : V) := SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r
    let U (p : V) (q : FinitePlacesAbove E p.1) := SphericalHeckeAlgebra (towerPadicField p.1 q.1) r
    ∃ (b : (p : V) → (q : FinitePlacesAbove E p.1) → U p q →ₐ[ℂ] H p)
      (χU : I → (p : V) → (q : FinitePlacesAbove E p.1) → U p q →ₐ[ℂ] ℂ)
      (χF : J → (p : V) → H p →ₐ[ℂ] ℂ)
      (upper : I → X → ℂ) (lower : J → X → ℂ) (c : ℂ),
      (∀ (p : V) (q : FinitePlacesAbove E p.1), q.1.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
        IsUnramifiedBaseChangeHom (CompletionPadic.padicField p.1) (towerPadicField p.1 q.1)
          (q.1.asIdeal.inertiaDeg (𝓞 F)) r (b p q)) ∧
      (∀ (p : V) (q : FinitePlacesAbove E p.1) (h : U p q), ∀ i,
        ‖χU i p q h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (towerPadicField p.1 q.1) r)) ∧
      (∀ (p : V) (h : H p), ∀ j,
        ‖χF j p h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (CompletionPadic.padicField p.1) r)) ∧
      (∀ (i : I) (p : V) (q : FinitePlacesAbove E p.1) (h : U p q),
        χU i p q (star h) = starRingEnd ℂ (χU i p q h)) ∧
      (∀ (j : J) (p : V) (h : H p), χF j p (star h) = starRingEnd ℂ (χF j p h)) ∧
      (∀ (x : X) (S : Finset V) (h : (p : V) → (q : FinitePlacesAbove E p.1) → U p q),
        ∃ A B : ℂ,
          HasSum (fun i => upper i x * ∏ p ∈ S, ∏ q, χU i p q (h p q)) A ∧
          HasSum (fun j => lower j x * ∏ p ∈ S, ∏ q, χF j p (b p q (h p q))) B ∧ A = c * B) ∧
      ∃ (i₀ : I) (S : J → CuspidalOperatorRealization F r)
        (D : ∀ j, CuspidalSpectralPresentation.{u, uV} (S j))
        (hπ : ∀ j, Langlands.IsAdmissible ((D j).localComponent v).representation)
        (a : ℂ) (d : J → ℂ),
        (∀ i, (∀ p q, χU i p q = χU i₀ p q) → i = i₀) ∧
        Function.Injective (fun j => (S j).isoClass) ∧
        (∀ j, HasUnitaryCentralCharacter (S j) ∧ ((D j).localComponent v).IsIrreducible) ∧
        (∀ᶠ p : FinitePlace F in Filter.cofinite,
          ∃ (hp : p ∉ B) (ht : ∀ q : FinitePlacesAbove E p, q.1 ∉ P.spectralSystem.exceptional),
            ∀ q : FinitePlacesAbove E p, IsSatakeCharacter (towerPadicField p q.1) r
              (P.spectralSystem.eigenvalues q.1 (ht q)) (χU i₀ ⟨p, hp⟩ q)) ∧
        (∀ j, ∀ᶠ p : FinitePlace F in Filter.cofinite,
          ∃ (hp : p ∉ B) (hs : p ∉ (D j).spectralSystem.exceptional),
            IsSatakeCharacter (CompletionPadic.padicField p) r
              ((D j).spectralSystem.eigenvalues p hs) (χF j ⟨p, hp⟩)) ∧
        a ≠ 0 ∧ (∀ x, upper i₀ x = a * twisted x) ∧
        (∀ j x, lower j x = d j *
          Character.distribution μ ((D j).localComponent v).representation (hπ j) (f x))

set_option maxHeartbeats 1800000 in
/-- Pass from pure arrays to a common algebra of tests. A matching ordinary
character gives the arithmetic weak base change relation by testing one upper
coordinate at a time. -/
theorem HasCuspidalSphericalTraceComparison.to_heckeComparison
    {T : CuspidalOperatorRealization E r} {P : CuspidalSpectralPresentation.{u, uW} T}
    {μ : Measure (GeneralLinear (r + 1) (v.adicCompletion F))} [μ.IsHaarMeasure]
    {X : Type uX} {f : X → SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion F))}
    {twisted : X → ℂ}
    (h : HasCuspidalSphericalTraceComparison.{u, uV, uW, uX, uI, uJ} v T P μ f twisted) :
    HasCuspidalHeckeTraceComparison.{u, u, uV, uW, uX, uI, uJ, u} v T P μ f twisted := by
  classical
  unfold HasCuspidalSphericalTraceComparison at h
  obtain ⟨I, J, B, b, χU, χF, upper, lower, c, hBC, hUBound, hFBound, hUAdjoint, hFAdjoint,
    hPure, i₀, S, D, hπ, a, d, hi₀, hInj, hLocal, hUSatake, hFSatake, ha, hTwisted, hOrdinary⟩ := h
  let V := {p : FinitePlace F // p ∉ B}
  let U (p : V) (q : FinitePlacesAbove E p.1) := SphericalHeckeAlgebra (towerPadicField p.1 q.1) r
  let : ∀ (p : V) (q : FinitePlacesAbove E p.1), Semiring (U p q) := fun p q =>
    inferInstanceAs (Semiring (SphericalHeckeAlgebra (towerPadicField p.1 q.1) r))
  let : ∀ (p : V) (q : FinitePlacesAbove E p.1), Algebra ℂ (U p q) := fun p q =>
    inferInstanceAs (Algebra ℂ (SphericalHeckeAlgebra (towerPadicField p.1 q.1) r))
  let M (p : V) := (q : FinitePlacesAbove E p.1) → U p q
  let : ∀ p : V, Monoid (M p) := fun p =>
    inferInstanceAs (Monoid ((q : FinitePlacesAbove E p.1) → U p q))
  let ν (z : I ⊕ J) (p : V) (q : FinitePlacesAbove E p.1) : U p q →ₐ[ℂ] ℂ :=
    z.elim (fun i => χU i p q) (fun j => (χF j p).comp (b p q))
  let χ (z : I ⊕ J) (p : V) : M p →* ℂ := productSphericalCharacter (ν z p)
  let ω (z : I ⊕ J) (p : V) : MonoidAlgebra ℂ (M p) →ₐ[ℂ] ℂ := pureHeckeCharacter (χ z p)
  have hBound (p : V) (h : M p) : ∃ C : ℝ, ∀ z, ‖χ z p h‖ ≤ C := by
    let C (q : FinitePlacesAbove E p.1) :=
      (∫ g, ‖h q g‖ ∂(sphericalHaar (towerPadicField p.1 q.1) r)) +
        ∫ g, ‖b p q (h q) g‖ ∂(sphericalHaar (CompletionPadic.padicField p.1) r)
    refine ⟨∏ q, C q, fun z => ?_⟩
    change ‖∏ q, ν z p q (h q)‖ ≤ _
    rw [_root_.norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun q _ => ?_
    have hqU : 0 ≤ ∫ g, ‖h q g‖ ∂(sphericalHaar (towerPadicField p.1 q.1) r) :=
      integral_nonneg fun _ => norm_nonneg _
    have hqF : 0 ≤ ∫ g, ‖b p q (h q) g‖ ∂(sphericalHaar (CompletionPadic.padicField p.1) r) :=
      integral_nonneg fun _ => norm_nonneg _
    cases z with
    | inl i => exact (hUBound p q (h q) i).trans (le_add_of_nonneg_right hqF)
    | inr j => exact (hFBound p (b p q (h q)) j).trans (le_add_of_nonneg_left hqU)
  have hAdjoint (p : V) (h : M p) : ∃ k : M p, ∀ z, χ z p k = starRingEnd ℂ (χ z p h) := by
    refine ⟨fun q => star (h q), fun z => ?_⟩
    change (∏ q, ν z p q (star (h q))) = starRingEnd ℂ (∏ q, ν z p q (h q))
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro q _
    cases z with
    | inl i => exact hUAdjoint i p q (h q)
    | inr j =>
      change χF j p (b p q (star (h q))) = starRingEnd ℂ (χF j p (b p q (h q)))
      rw [unramifiedBaseChangeAdjoint _ _ (b p q) (hBC p q).2, hFAdjoint]
  have hExtension (p : V) := pureHeckeCharacterExtension (I ⊕ J) (M p) (fun z => χ z p)
    (hBound p) (hAdjoint p)
  have hSame (z z' : I ⊕ J) (p : V) (hEq : ω z p = ω z' p) (q : FinitePlacesAbove E p.1) :
      ν z p q = ν z' p q := by
    have hm := ((hExtension p).2.2 z z').mp hEq
    exact congrFun (productSphericalCharacter_injective hm) q
  have hExpansion := pureHeckeTraceWeights X I J V M χ upper lower c hPure
  refine ⟨I, J, B, fun p => MonoidAlgebra ℂ (M p), fun _ => inferInstance, fun _ => inferInstance,
    ω, upper, lower, c, fun p => (hExtension p).1, fun p => (hExtension p).2.1,
    hExpansion, i₀, fun i hi => hi₀ i fun p q => hSame (.inl i) (.inl i₀) p (hi p) q, ?_⟩
  let J₀ := HeckeCharacterFiber (fun j => ω (.inr j)) (ω (.inl i₀))
  have hWeak (j : J₀) : P.spectralSystem.IsArithmeticWeakBaseChangeOf (D j.1).spectralSystem := by
    filter_upwards [hUSatake, hFSatake j.1] with p hUpper hLower
    obtain ⟨hp, ht, hUpper⟩ := hUpper
    obtain ⟨_, hs, hLower⟩ := hLower
    refine ⟨hs, ht, fun q => (hBC ⟨p, hp⟩ q).1, fun q => ?_⟩
    apply ((hBC ⟨p, hp⟩ q).2.comp_satake_eq_iff hLower (hUpper q)).mp
    exact hSame (.inr j.1) (.inl i₀) ⟨p, hp⟩ (j.2 _) q
  have hMatch (j : J₀) := (satakeWeakBaseChangeComparison F E r
    (D j.1).spectralSystem P.spectralSystem).2 (hWeak j)
  have hInj' : Function.Injective (fun j : J₀ => (S j.1).isoClass) :=
    fun j k heq => Subtype.ext (hInj heq)
  with_reducible_and_instances
    exact ⟨fun j => S j.1, fun j => D j.1, fun j => hπ j.1, a, fun j => d j.1,
      hInj',
      fun j => ⟨(hLocal j.1).1, (hLocal j.1).2, hMatch j⟩, ha, hTwisted,
      fun j => hOrdinary j.1⟩

end Assembly

end Langlands.TraceFormula
