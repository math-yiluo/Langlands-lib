import Langlands.TraceFormula.WeightedNormOneOrbital
import Langlands.TraceFormula.GeneralLinearLocalOrbitalTransport
import Langlands.BaseChange.WeightedOrbitalEquiv
import Langlands.BaseChange.KappaLift
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Character.SeparationProof
import Langlands.Representation.CompactCoefficient.GroupTransport

/-!
# Local transport of weighted orbital integrals and character-twisted traces

See `KappaLocalTransport.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.TraceFormula

open Langlands.Global Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.BaseChange Langlands.JacquetLanglands Langlands.HarmonicAnalysis

universe u v uV

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme _ _

section Orbital

variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

set_option hygiene false in
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

/-- Transport local weighted orbital nonvanishing from a matrix group to the finite local
points. The two characters agree along the isomorphism of topological groups. -/
theorem weightedLocalOrbitalNonvanishingAt_of_matrixEquiv
    (p : Langlands.Global.FinitePlace K)
    [MeasurableSpace (PlaceGroupPoints K GLG (.inr p))]
    [BorelSpace (PlaceGroupPoints K GLG (.inr p))]
    {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    (a : GeneralLinear n F ≃ₜ* PlaceGroupPoints K GLG (.inr p))
    (κ : Fˣ →* Circle) (ω : PlaceGroupPoints K GLG (.inr p) →* Circle)
    (ha : ∀ g, ω (a g) = κ (GeneralLinear.determinant g))
    (γ : GeneralLinear n F) (hγ : IsRegularSemisimple γ) (φ : GeneralLinear n F → ℂ)
    (hφ : ∀ (dG : Measure (GeneralLinear n F)) [dG.IsHaarMeasure]
      (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
      (ν : Measure (LeftQuotient (glCentralizer γ))),
      IsCompatible (glCentralizer γ) dG μγ ν → kappaOrbitalIntegral κ γ ν φ ≠ 0) :
    ∃ h, WeightedLocalOrbitalNonvanishingAt K GLG p ω (a γ) h (φ ∘ a.symm) := by
  classical
  let dG : Measure (GeneralLinear n F) := Measure.haar
  obtain ⟨⟨μγ, hμγ, hR⟩, hν⟩ :=
    (orbitalMeasureExistence F F 1 1 n isCyclicAlgebra_one dG dG).1 γ hγ
  let := hμγ
  let := hR
  obtain ⟨ν, hc⟩ := hν μγ
  have hO := hφ dG μγ ν hc
  have hκ : ∀ c ∈ glCentralizer γ, (κ.comp GeneralLinear.determinant) c = 1 := by
    by_contra hn
    exact hO (dite_eq_right hn)
  have hω : ∀ c ∈ twistedCentralizer (MonoidHom.id _) (a γ), ω c = 1 := by
    intro c hc'
    obtain ⟨g, rfl⟩ := a.surjective c
    rw [ha]
    exact hκ g ((map_mem_twistedCentralizer_iff a _ _ (fun _ => rfl) γ g).mp hc')
  let aC := WeightedOrbitalEquiv.centralizerEquiv a γ
  have := a.isHaarMeasure_map dG
  have := aC.isHaarMeasure_map μγ
  have := isMulRightInvariant_map aC μγ
  refine ⟨hω, dG.map a, inferInstance, μγ.map aC, inferInstance, inferInstance, inferInstance,
    ν.map (WeightedOrbitalEquiv.quotientEquiv a γ), WeightedOrbitalEquiv.isCompatible_map a γ dG μγ ν hc,
    ?_⟩
  rw [(WeightedOrbitalEquiv.integrable_and_weightedOrbitalIntegral_map a γ ω hω ν (φ ∘ a.symm)).2]
  have hf : (φ ∘ a.symm) ∘ a = φ := by
    funext g
    exact congrArg φ (a.symm_apply_apply g)
  rw [hf]
  have hχ : ω.comp a.toMonoidHom = κ.comp GeneralLinear.determinant := MonoidHom.ext ha
  have hne (χ : GeneralLinear n F →* Circle) (hχ' : χ = κ.comp GeneralLinear.determinant)
      (h : ∀ c ∈ glCentralizer γ, χ c = 1) :
      weightedOrbitalIntegral χ γ h ν φ ≠ 0 := by
    subst χ
    simpa only [kappaOrbitalIntegral, dite_eq_left hκ] using hO
  exact hne _ hχ _

end Orbital

section Trace

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
  [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [TotallyDisconnectedSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A local trace vanishing hypothesis at any carrier universe gives trace vanishing for the
pulled-back test function and representations of the small topological group. -/
theorem kappaTwistedDistribution_eq_zero_of_transport
    (a : GeneralLinear n F ≃ₜ* G) (κ : Fˣ →* Circle) (ω : G →* Circle)
    (ha : ∀ g, ω (a g) = κ (GeneralLinear.determinant g))
    (dG : Measure (GeneralLinear n F)) [dG.IsHaarMeasure] (φ : SchwartzBruhat (GeneralLinear n F))
    (hφ : ∀ (W : Type uV) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear n F) W) (hρ : IsAdmissible ρ), ρ.IsIrreducible →
      ∀ B : Module.End ℂ W, IsKappaIntertwiner κ ρ B → twistedDistribution dG ρ hρ B φ = 0)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) (hπ : IsAdmissible π)
    (hI : π.IsIrreducible) (A : V →ₗ[ℂ] V) (hA : Function.Bijective A)
    (hcov : ∀ y w, A (π y w) = (((ω y)⁻¹ : Circle) : ℂ) • π y (A w)) :
    letI := a.isHaarMeasure_map dG
    twistedDistribution (dG.map a) π hπ A (Hecke.TestFunction.pullback a.symm.toHomeomorph φ) = 0 := by
  let := a.isHaarMeasure_map dG
  let πF : Representation ℂ (GeneralLinear n F) V := π.comp a.toMonoidHom
  have hπF : IsAdmissible πF := isAdmissible_comp_continuousMulEquiv π a hπ
  have hIF : πF.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff π a).mpr hI
  let ρ := universeLiftRepresentation.{uV} πF
  let e := universeLiftEquiv.{uV} πF
  have hρ : IsAdmissible ρ := (isAdmissible_universeLift_iff πF).mpr hπF
  have hIρ : ρ.IsIrreducible := (isIrreducible_universeLift_iff πF).mpr hIF
  let B := e.toLinearEquiv.conj A
  have hB : IsKappaIntertwiner κ ρ B := by
    constructor
    · have := CharacterSeparation.nontrivial_of_isIrreducible hI
      obtain ⟨w, hw⟩ := exists_ne (0 : V)
      intro hz
      have he := congrArg ULift.down (LinearMap.congr_fun hz (ULift.up w))
      change A w = 0 at he
      exact hw (hA.injective (he.trans (map_zero A).symm))
    · intro g
      ext z
      change π (a g) (A z.down) = (κ (GeneralLinear.determinant g) : ℂ) • A (π (a g) z.down)
      rw [hcov, ha, smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
  have hz := hφ (ULift.{uV} V) ρ hρ hIρ B hB
  rw [← twistedDistribution_comp_equiv a dG π hπ hπF A φ,
    ← twistedDistribution_eq_of_equivalent dG hπF hρ e A]
  exact hz

end Trace

end Langlands.TraceFormula
