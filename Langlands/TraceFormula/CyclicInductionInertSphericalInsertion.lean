import Langlands.TraceFormula.CyclicInductionUnramifiedNonsplitTests
import Langlands.Global.CompletionPadicTower

/-! # Spherical insertion at an unramified inert place -/

noncomputable section

open MeasureTheory IsDedekindDomain
open Langlands.Automorphic.Unramified Langlands.BaseChange Langlands.Correspondence
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private theorem sphericalHeckeCompletionAtPrime {L : Type u} [Field L] [NumberField L]
    (w : FinitePlace L) {p : ℕ} [Fact p.Prime] (hp : CompletionPadic.residuePrime w = p)
    (f : Padic p →+* w.adicCompletion L)
    (hfin : @FiniteDimensional (Padic p) (w.adicCompletion L) _ _ f.toAlgebra.toModule)
    (hf : f = CompletionPadic.padicMapAt w hp) (m : ℕ) :
    let Q : PadicField.{u} p := {
      Carrier := w.adicCompletion L
      algebra := f.toAlgebra
      finiteDimensional := hfin
    }
    let Q₀ := CompletionPadic.padicField w
    ∃ e : SphericalHeckeAlgebra Q m ≃ₐ[ℂ] SphericalHeckeAlgebra Q₀ m,
      (∀ h x, e h x = h x) ∧
      ∀ (t : Eigenvalues (m + 1)) (χ : SphericalHeckeAlgebra Q₀ m →ₐ[ℂ] ℂ),
        IsSatakeCharacter Q m t (χ.comp e.toAlgHom) ↔ IsSatakeCharacter Q₀ m t χ := by
  subst f
  subst p
  refine ⟨AlgEquiv.refl, ?_, ?_⟩
  · intro h x
    rfl
  · intro t χ
    rfl

/-- Changing from the tower packaging to the upper place's canonical packaging
preserves spherical tests as functions and preserves their Satake character. -/
theorem exists_sphericalHeckeTowerTransport {K L : Type u} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : FinitePlace K) (w : FinitePlace L)
    [w.asIdeal.LiesOver p.asIdeal] (m : ℕ) :
    let Q := FiniteExtension.towerPadicField p w
    let Q₀ := CompletionPadic.padicField w
    ∃ e : SphericalHeckeAlgebra Q m ≃ₐ[ℂ] SphericalHeckeAlgebra Q₀ m,
      (∀ h x, e h x = h x) ∧
      ∀ (t : Eigenvalues (m + 1)) (χ : SphericalHeckeAlgebra Q₀ m →ₐ[ℂ] ℂ),
        IsSatakeCharacter Q m t (χ.comp e.toAlgHom) ↔ IsSatakeCharacter Q₀ m t χ :=
  sphericalHeckeCompletionAtPrime w (CompletionPadic.residuePrime_eq p w)
    (towerPadicMap p w) (towerPadicFinite p w)
    (CompletionPadic.completionMap_comp_padicMap p w) m

private theorem transportSphericalInsertion {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (P Q : PadicField.{u} p) (Q₀ : PadicField.{u} q) (l r m : ℕ) {G : Type u}
    (eval : SphericalHeckeAlgebra Q m → G → ℂ)
    (eval₀ : SphericalHeckeAlgebra Q₀ m → G → ℂ)
    (Matches : SphericalHeckeAlgebra P r → (G → ℂ) → Prop)
    (e : SphericalHeckeAlgebra Q m ≃ₐ[ℂ] SphericalHeckeAlgebra Q₀ m)
    (he : ∀ h, eval₀ (e h) = eval h)
    (heSatake : ∀ (t : Eigenvalues (m + 1)) (χ : SphericalHeckeAlgebra Q₀ m →ₐ[ℂ] ℂ),
      IsSatakeCharacter Q m t (χ.comp e.toAlgHom) ↔ IsSatakeCharacter Q₀ m t χ)
    (B : SphericalHeckeAlgebra P r →ₐ[ℂ] SphericalHeckeAlgebra Q m)
    (hB : IsUnramifiedInductionHeckeHom P Q l r m B)
    (hMatch : ∀ φ, Matches φ (eval (B φ))) :
    ∃ B₀ : SphericalHeckeAlgebra P r →ₐ[ℂ] SphericalHeckeAlgebra Q₀ m,
      (∀ φ, Matches φ (eval₀ (B₀ φ))) ∧
      ∀ (s : Eigenvalues (r + 1)) (t : Eigenvalues (m + 1))
        (ω : SphericalHeckeAlgebra P r →ₐ[ℂ] ℂ) (χ : SphericalHeckeAlgebra Q₀ m →ₐ[ℂ] ℂ),
        IsSatakeCharacter P r s ω → IsSatakeCharacter Q₀ m t χ →
        s.eulerPolynomial = Polynomial.expand ℂ l t.eulerPolynomial →
        χ.comp B₀ = ω := by
  refine ⟨e.toAlgHom.comp B, ?_, ?_⟩
  · intro φ
    exact (congrArg (Matches φ) (he (B φ))).mpr (hMatch φ)
  · intro s t ω χ hω hχ hs
    exact (AlgHom.comp_assoc χ e.toAlgHom B).symm.trans
      (hB s t ω (χ.comp e.toAlgHom) hs hω ((heSatake t χ).2 hχ))

section Inert

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] {p : FinitePlace K} (w : FinitePlacesAbove L p) (hw : ∀ q, q = w)
  (σ : L ≃ₐ[K] L) (l r m : ℕ) (hr : r + 1 = (m + 1) * l)

private local instance : w.1.asIdeal.LiesOver p.asIdeal := w.2

set_option hygiene false in local notation "P" => CompletionPadic.padicField p
set_option hygiene false in local notation "Q" => FiniteExtension.towerPadicField p w.1
set_option hygiene false in local notation "Q₀" => CompletionPadic.padicField w.1
set_option hygiene false in local notation "Fᵥ" => FiniteCompletion K p
set_option hygiene false in local notation "E𝓌" => FiniteCompletion L w.1
set_option hygiene false in local notation "θ" => uniquePlaceCompletionAutEquiv w hw σ
set_option hygiene false in local notation "d" =>
  Units.mapEquiv (Matrix.reindexAlgEquiv Fᵥ Fᵥ (finCongr hr)).toMulEquiv

private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

set_option maxHeartbeats 3200000 in
/-- At an unramified unique place, a lower spherical test has a matching spherical
image in the upper completion's canonical packaging. The upper eigenvalue on the
image equals the lower eigenvalue when their Euler denominators satisfy induction. -/
def CyclicInductionInertSphericalInsertionStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u,u} →
  IsCyclicAlgebra σ l → w.1.asIdeal.ramificationIdx (𝓞 K) = 1 →
  r + 1 < CompletionPadic.residuePrime p →
  ∀ (κ : Fᵥˣ →* Circle) (b : Module.Basis (Fin l) Fᵥ E𝓌) (e₀ : E𝓌),
    κ.ker = LocalClassField.normSubgroup Fᵥ E𝓌 →
    (∀ x : E𝓌, x ∈ w.1.adicCompletionIntegers L ↔ ∀ i, b.repr x i ∈ p.adicCompletionIntegers K) →
    e₀ ≠ 0 → e₀ ∈ w.1.adicCompletionIntegers L → e₀⁻¹ ∈ w.1.adicCompletionIntegers L →
    θ e₀ = (-1) ^ ((m + 1) * (l - 1)) * e₀ →
    letI : TopologicalSpace Fᵥ := (P).canonicalTopologicalData.topology
    letI : ValuativeRel Fᵥ := (P).canonicalTopologicalData.valuativeRel
    letI : IsNonarchimedeanLocalField Fᵥ := (P).canonicalTopologicalData.localField
    letI : TopologicalSpace E𝓌 := (Q).canonicalTopologicalData.topology
    letI : ValuativeRel E𝓌 := (Q).canonicalTopologicalData.valuativeRel
    letI : IsNonarchimedeanLocalField E𝓌 := (Q).canonicalTopologicalData.localField
    ∃ B : SphericalHeckeAlgebra P r →ₐ[ℂ] SphericalHeckeAlgebra Q₀ m,
      (∀ φ : SphericalHeckeAlgebra P r,
        AreKappaMatching b κ θ e₀ ((sphericalHaar P r).map d) (sphericalHaar Q m)
          (⇑φ ∘ (d).symm) (fun x => B φ x)) ∧
      ∀ (s : Eigenvalues (r + 1)) (t : Eigenvalues (m + 1))
        (ω : SphericalHeckeAlgebra P r →ₐ[ℂ] ℂ) (χ : SphericalHeckeAlgebra Q₀ m →ₐ[ℂ] ℂ),
        IsSatakeCharacter P r s ω → IsSatakeCharacter Q₀ m t χ →
        s.eulerPolynomial = Polynomial.expand ℂ l t.eulerPolynomial →
        χ.comp B = ω

set_option maxHeartbeats 400000 in
theorem cyclicInductionInertSphericalInsertion :
    CyclicInductionInertSphericalInsertionStatement w hw σ l r m hr := by
  intro hFL hσ hRam hLarge κ b e₀ hκ hBasis hNZ hInt hIntInv hSign
  let : TopologicalSpace Fᵥ := (P).canonicalTopologicalData.topology
  let : ValuativeRel Fᵥ := (P).canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField Fᵥ := (P).canonicalTopologicalData.localField
  let : TopologicalSpace E𝓌 := (Q).canonicalTopologicalData.topology
  let : ValuativeRel E𝓌 := (Q).canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField E𝓌 := (Q).canonicalTopologicalData.localField
  have h := cyclicInductionUnramifiedNonsplitTests w hw σ l r m hr
    hFL hσ hRam hLarge κ b e₀ hκ hBasis hNZ hInt hIntInv hSign
  obtain ⟨B, hB, hMatch⟩ := h
  have he := exists_sphericalHeckeTowerTransport p w.1 m
  obtain ⟨e, he, heSatake⟩ := he
  exact transportSphericalInsertion P Q Q₀ l r m (fun h x => h x) (fun h x => h x)
    (fun φ => AreKappaMatching b κ θ e₀ ((sphericalHaar P r).map (d)) (sphericalHaar Q m)
      (⇑φ ∘ (d).symm))
    e (fun h => funext (he h)) heSatake B hB hMatch

end Inert

end Langlands.TraceFormula
