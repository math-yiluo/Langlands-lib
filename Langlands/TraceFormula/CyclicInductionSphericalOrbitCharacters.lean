import Langlands.Automorphic.LocalArithmeticTransport
import Langlands.Automorphic.Unramified.InducedEulerGaloisInvariance
import Langlands.BaseChange.CyclicInductionSpectrum
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.TraceFormula.FactoredCuspidalSatakeLabels

/-! # Spherical character agreement on the inducing orbit -/

noncomputable section

open AlgebraicGeometry MeasureTheory
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Hecke Langlands.HarmonicAnalysis Langlands.Unramified
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open CuspidalOperatorRealization (IsoClass)

universe uF uE uW uV uI

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

private local instance (E : Type uE) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions E n) := Submodule.addCommGroup _
private local instance (E : Type uE) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions E n) := Submodule.addCommGroup _
private local instance (E : Type uE) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions E n) := Submodule.addCommGroup _
private local instance (E : Type uE) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (AutomorphicForms E n) := Submodule.addCommGroup _
private local instance {E : Type uE} [Field E] [NumberField E] {n : ℕ} {p : FinitePlace E}
    (A : LocalRealization E n p) : AddCommGroup A.Space := Submodule.addCommGroup _

section Local

variable {E : Type uE} [Field E] [NumberField E] {m : ℕ} (p : FinitePlace E)

set_option hygiene false in local notation "G" => cyclicBaseGroup E (m + 1)
set_option hygiene false in local notation "Gp" => PlaceGroupPoints E G (.inr p)
set_option hygiene false in local notation "M" => FiniteLocalGL E (m + 1) p
set_option hygiene false in local notation "H" => SphericalHeckeAlgebra (CompletionPadic.padicField p) m

private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (m + 1)) (CommRingCat.of E)
private local instance : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin (m + 1)) (CommRingCat.of E)
private local instance : MeasurableSpace Gp := borel _
private local instance : BorelSpace Gp := ⟨rfl⟩
private local instance : TotallyDisconnectedSpace M :=
  (FiniteAdelicGL.localGL_flathTopology p m).2.2.1
private local instance : TotallyDisconnectedSpace Gp :=
  (show Gp ≃ₜ* M from localGLHomeomorph E (m + 1) (.inr p)).toHomeomorph.symm.totallyDisconnectedSpace
private local instance : (baseSpectralFiniteHaar E (m + 1) p).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar E (m + 1) p

set_option maxHeartbeats 4200000 in
/-- The label of the trace character of a factored summand equals the spectrum
of any equivalent irreducible admissible component with spherical spectrum. -/
theorem factoredCuspidalLocalSatakeLabel_eq_spectrum
    (A : LocalRealization E (m + 1) p) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gp V) (hρ : IsAdmissible ρ)
    (hI : A.IsIrreducible) (hA : A.IsAdmissible)
    (he : Nonempty ((localRealizationPlaceRepresentation A).Equiv ρ))
    (χ : H →ₐ[ℂ] ℂ)
    (hχ : ∀ h : H, Character.distribution (baseSpectralFiniteHaar E (m + 1) p) ρ hρ
      (baseSpectralSphericalTest E m p h) = χ h)
    {a t : Eigenvalues (m + 1)} (ha : IsSatakeCharacter (CompletionPadic.padicField p) m a χ)
    (ht : A.HasSphericalHeckeSpectrum t) : a = t := by
  have hLabel := factoredCuspidalLocalSatakeLabel p A ρ hρ hI hA he χ hχ
  obtain ⟨c, hc, hSat⟩ := hLabel
  have hac : a = c := by
    apply Langlands.Unramified.eq_of_standardHeckeScalar_eq (CompletionPadic.padicField p)
    exact fun i => (ha i).symm.trans (hSat i)
  exact hac.trans (A.sphericalHeckeSpectrum_unique hc ht)

end Local

section Orbit

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient E)] {m r d : ℕ}
  (σ : E ≃ₐ[F] E) (T : CuspidalOperatorRealization E m)
  {v₀ : FinitePlace F} (w₀ : FinitePlacesAbove E v₀)
  (P₀ P₁ : CuspidalSpectralPresentation.{uE, uW} T) (s : Finset (FinitePlace F))

set_option hygiene false in local notation "B" => {p : FinitePlace F // p ∉ s}
set_option hygiene false in local notation "H[" p "]" =>
  SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r

set_option maxHeartbeats 4200000 in
/-- Labels agreeing with orbit presentations above all tested places induce the same
base Satake character on the orbit. Distinct local classes at the distinguishing place
make the orbit indices distinct, and the zero-th power provides a reference presentation. -/
def CyclicInductionSphericalOrbitCharactersStatement : Prop :=
  IsCyclicAlgebra σ d →
  (P₀.localComponent w₀.1).IsIrreducible →
  (∀ i : ℕ, 0 < i → i < d →
    ∃ (R : CuspidalOperatorRealization E m) (P : CuspidalSpectralPresentation.{uE, uW} R),
      T.isoClass.IsGaloisConjugate (σ ^ i) R.isoClass ∧
      (P.localComponent w₀.1).IsIrreducible ∧
      (P.localComponent w₀.1).isoClass ≠ (P₀.localComponent w₀.1).isoClass) →
  ∀ (I : Type uI) (U : I → CuspidalOperatorRealization E m)
    (Q : ∀ i, CuspidalSpectralPresentation.{uE, uW} (U i))
    (S : I → SpectralSystem (FinitePlace E) (m + 1))
    (a : I → B → Eigenvalues (r + 1))
    (χ : I → (p : B) → H[p] →ₐ[ℂ] ℂ),
    (∀ (i : I) (p : B), IsSatakeCharacter (CompletionPadic.padicField p.1) r (a i p) (χ i p)) →
    (∀ i (p : B), ∃ hp : ∀ w : FinitePlacesAbove E p.1, w.1 ∉ (S i).exceptional,
      (a i p).eulerPolynomial = (S i).inducedEulerPolynomial p.1 hp) →
    ∀ (R : Fin d → CuspidalOperatorRealization E m)
      (P : ∀ j, CuspidalSpectralPresentation.{uE, uW} (R j)) (o : Fin d → I),
      (∀ j : Fin d, T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (R j).isoClass) →
      (∀ j : Fin d, T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (U (o j)).isoClass) →
      (∀ j (p : B) (w : FinitePlacesAbove E p.1), w.1 ∉ (P j).spectralSystem.exceptional) →
      (∀ j (p : B) (w : FinitePlacesAbove E p.1) (h : w.1 ∉ (S (o j)).exceptional)
        (h' : w.1 ∉ (P j).spectralSystem.exceptional),
        (S (o j)).eulerPolynomial w.1 h = (P j).spectralSystem.eulerPolynomial w.1 h') →
      ∃ i₀ : I, Function.Injective o ∧
        (∀ (j : Fin d) (p : B), χ (o j) p = χ i₀ p) ∧
        (Q i₀).spectralSystem.SameEulerPolynomials P₁.spectralSystem

set_option maxHeartbeats 6200000 in
theorem cyclicInductionSphericalOrbitCharacters :
    CyclicInductionSphericalOrbitCharactersStatement.{uF, uE, uW, uI} (r := r)
      (d := d) σ T w₀ P₀ P₁ s := by
  classical
  intro hcyc hP₀ hDistinct I U Q S a χ hSat hInd R P o hOrbit hSelected hGood hAgree
  let j₀ : Fin d := ⟨0, hcyc.pos⟩
  have hZero (R' : Fin d → CuspidalOperatorRealization E m)
      (h : ∀ j : Fin d, T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (R' j).isoClass) :
      (R' j₀).isoClass = T.isoClass := by
    have h₀ := (IsoClass.isGaloisConjugate_iff _ _ _).mp (h j₀)
    change (R' j₀).isoClass = IsoClass.galoisConj ((σ ^ (0 : ℕ))⁻¹) T.isoClass at h₀
    simpa only [pow_zero, inv_one, IsoClass.galoisConj_one] using h₀
  refine ⟨o j₀, ?_, ?_, ?_⟩
  · let : Module.Finite F E := hcyc.1
    have hfree (g : E ≃ₐ[F] E) (hg : T.isoClass.IsGaloisStable g) : g = 1 := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp <|
        (isOfFinOrder_of_finite σ).mem_zpowers_iff_mem_range_orderOf.mp
          (hcyc.isGalois_and_zpowers.2 g)
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · exact pow_zero σ
      have hi'' : i < d := hcyc.2.2.2.1 ▸ Finset.mem_range.mp hi
      obtain ⟨R', P', hR', hP', hne⟩ := hDistinct i hi' hi''
      exact (P₀.not_isGaloisStable_of_localComponent_isoClass_ne w₀ P' (σ ^ i)
        hR' hP₀ hP' hne hg).elim
    intro j k hjk
    have hclass : IsoClass.galoisConj ((σ ^ (j : ℕ))⁻¹) T.isoClass =
        IsoClass.galoisConj ((σ ^ (k : ℕ))⁻¹) T.isoClass := by
      rw [← (IsoClass.isGaloisConjugate_iff _ _ _).mp (hSelected j),
        ← (IsoClass.isGaloisConjugate_iff _ _ _).mp (hSelected k), hjk]
    have hg := hfree ((σ ^ (j : ℕ)) * (σ ^ (k : ℕ))⁻¹) <|
      (IsoClass.isGaloisStable_iff _ _).mpr <| by
        rw [IsoClass.galoisConj_mul, ← hclass, ← IsoClass.galoisConj_mul,
          mul_inv_cancel, IsoClass.galoisConj_one]
    exact cyclicPowers_injective hcyc (mul_inv_eq_one.mp hg)
  · intro j p
    have hBase (k : Fin d) : (a (o k) p).eulerPolynomial =
        (P k).spectralSystem.inducedEulerPolynomial p.1 (hGood k p) := by
      have h := hInd (o k) p
      obtain ⟨hp, he⟩ := h
      exact he.trans (SpectralSystem.inducedEulerPolynomial_congr p.1 hp (hGood k p)
        (fun w => hAgree k p w (hp w) (hGood k p w)))
    have hConj : (R j₀).isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (R j).isoClass :=
      (hZero R hOrbit).symm ▸ hOrbit j
    have hEuler := inducedEulerGaloisInvariance (P j₀) (P j) ((σ ^ (j : ℕ))⁻¹) hConj
      p.1 (hGood j₀ p) (hGood j p)
    have ha : a (o j) p = a (o j₀) p :=
      Eigenvalues.eulerPolynomial_injective ((hBase j).trans (hEuler.symm.trans (hBase j₀).symm))
    exact (hSat (o j) p).unique (ha.symm ▸ hSat (o j₀) p)
  · obtain ⟨e⟩ := ((U (o j₀)).isoClass_eq_iff T).mp (hZero (U ∘ o) hSelected)
    exact ((Q (o j₀)).transport e).spectralSystem_sameEulerPolynomials P₁

end Orbit

end Langlands.TraceFormula
