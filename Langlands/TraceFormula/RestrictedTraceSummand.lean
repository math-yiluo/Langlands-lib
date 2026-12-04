import Langlands.TraceFormula.AdelicRestrictedTrace
import Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement

/-! # Local factors for a summand of the canonical quotient `L²` -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis Langlands.Hecke

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  [∀ p : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr p))]

local notation "Place" => Langlands.Global.FinitePlace F
local notation "Gₚ" => fun p : Place => PlaceGroupPoints F G (Sum.inr p)
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "G𝔸" => AdelicGroupPoints F G
local notation "L²" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)
local notation "R" => RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Rₚ" => fun p : Place => MonoidHom.comp R (ofPlace F G (Sum.inr p))

variable (U : ∀ p : Langlands.Global.FinitePlace F,
    OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (hU : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p))))
  (μp : ∀ p : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr p)))
  [∀ p, (μp p).IsHaarMeasure]
  (μinf : Measure (InfiniteAdelicGroupPoints F G))
  (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]

local notation "Corner" => fun p : Place => HeckeAlgebra.Corner (μp p) (U p) (hU p)
local notation "fixed" => fun {V : Type} [AddCommGroup V] [Module ℂ V] (p : Place)
    (ρ : Representation ℂ (Gₚ p) V) => fixedVectors ρ (OpenSubgroup.toSubgroup (U p))
local notation "Rf" => fun f hf =>
  Submodule.orthogonalProjectionOnto P ∘L canonicalIntegratedAction F G hG f hf ∘L
    Submodule.subtypeL P

set_option maxHeartbeats 1600000 in
/-- Chosen local representations, corner characters and trace factorization for a single
summand. The isotypy and occurrence properties concern the same choices as the trace formula. -/
structure RestrictedTraceSummand where
  V : Place → Type
  [addV : ∀ p, AddCommGroup (V p)]
  [moduleV : ∀ p, Module ℂ (V p)]
  ρ : ∀ p : Place, Representation ℂ (Gₚ p) (V p)
  admissible (p : Place) : IsAdmissible (ρ p)
  irreducible (p : Place) : (ρ p).IsIrreducible
  localOccurrence (p : Place) :
    ∃ j : V p →ₗ[ℂ] L², j ≠ 0 ∧ LinearMap.range j ≤ P ∧
      ∀ y x, j (ρ p y x) = Rₚ p y (j x)
  localIsotypy (p : Place) (W : Type) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (Gₚ p) W) :
    IsSmooth τ → τ.IsIrreducible →
      ∀ j : W →ₗ[ℂ] L², j ≠ 0 → LinearMap.range j ≤ P →
        (∀ y x, j (τ y x) = Rₚ p y (j x)) →
        ∃ e : W ≃ₗ[ℂ] V p, ∀ y x, e (τ y x) = ρ p y (e x)
  H : Type
  [normH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℂ H]
  [completeH : CompleteSpace H]
  σ : G∞ →* (H →L[ℂ] H)
  norm_apply (g : G∞) (x : H) : ‖σ g x‖ = ‖x‖
  measurable_orbit (x : H) : AEStronglyMeasurable (fun g => σ g x) μinf
  continuous : Archimedean.IsContinuousRepresentation σ
  infiniteIrreducible : Archimedean.IsTopologicallyIrreducible σ
  infiniteOccurrence :
    ∃ j : H →ₗᵢ[ℂ] L², (∀ x, j x ∈ P) ∧
      ∀ g x, j (σ g x) = R (ofInfinite F G g) (j x)
  infiniteIsotypy (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
      (τ : G∞ →* (W →L[ℂ] W)) :
    Archimedean.IsContinuousRepresentation τ → (∀ g x, ‖τ g x‖ = ‖x‖) →
      Archimedean.IsTopologicallyIrreducible τ →
      ∀ j : W →L[ℂ] L², j ≠ 0 → (∀ x, j x ∈ P) →
        (∀ g x, j (τ g x) = R (ofInfinite F G g) (j x)) →
        ∃ e : W ≃ₗᵢ[ℂ] H, ∀ g x, e (τ g x) = σ g (e x)
  bad : Finset Place
  fixed_line (p : Place) : p ∉ bad → Module.finrank ℂ (fixed p (ρ p)) = 1
  character (p : Place) : Module.finrank ℂ (fixed p (ρ p)) = 1 → Corner p →ₐ[ℂ] ℂ
  character_on_summand (p : Place) (hd : Module.finrank ℂ (fixed p (ρ p)) = 1)
      (a : Corner p) (x : fixed p (smoothPart (Rₚ p))) :
    ((x : smoothVectors (Rₚ p)) : L²) ∈ P →
      cornerAction (μp p) (smoothPart (Rₚ p)) (isSmooth_smoothPart (Rₚ p)) (U p) (hU p) a x =
        character p hd a • x
  character_bound (p : Place) (hd : Module.finrank ℂ (fixed p (ρ p)) = 1) (a : Corner p) :
    ‖character p hd a‖ ≤ ∫ g, ‖a g‖ ∂(μp p)
  character_star (p : Place) (hd : Module.finrank ℂ (fixed p (ρ p)) = 1) (a : Corner p) :
    character p hd (star a) = starRingEnd ℂ (character p hd a)
  character_on_factor (p : Place) (hd : Module.finrank ℂ (fixed p (ρ p)) = 1)
      (a : Corner p) (x : fixed p (ρ p)) :
    cornerAction (μp p) (ρ p) (admissible p).1 (U p) (hU p) a x = character p hd a • x
  scale : ℝ
  scale_pos : 0 < scale
  trace_factor (S : Finset Place) (hS : bad ⊆ S) (finf : G∞ → ℂ) (hinf : Integrable finf μinf) :
    let σf := integratedIsometricAction μinf σ norm_apply measurable_orbit finf hinf
    IsTraceClass σf →
      ∀ fs : ∀ p : Place, SchwartzBruhat (Gₚ p),
        ∀ hf : Integrable (restrictedAdelicTest U S finf fs) (Measure.haar : Measure G𝔸),
          IsTraceClass (Rf _ hf) →
            operatorTrace (Rf _ hf) =
              (scale : ℂ) * operatorTrace σf *
                ∏ p ∈ S, Character.distribution (μp p) (ρ p) (admissible p) (fs p)

attribute [instance] RestrictedTraceSummand.addV RestrictedTraceSummand.moduleV
  RestrictedTraceSummand.normH RestrictedTraceSummand.innerH RestrictedTraceSummand.completeH

variable [μinf.IsHaarMeasure]

/-- The restricted factorization statement permits choosing a `RestrictedTraceSummand`
for each irreducible summand of the canonical quotient. -/
theorem nonempty_restrictedTraceSummand
    (hfac : GroupSchemeL2RestrictedTraceFactorizationStatement)
    (hUI : IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup))
    (hUae : ∀ g : G𝔸, ∀ᶠ p : Place in Filter.cofinite, atPlace F G (.inr p) g ∈ U p)
    (hμae : ∀ᶠ p : Place in Filter.cofinite, μp p (U p) = 1)
    (hP : IsIrreducibleSubrepresentation R P) :
    Nonempty (RestrictedTraceSummand hG U hU μp μinf P) := by
  classical
  obtain ⟨V, aV, mV, ρ, hρ, H, nH, iH, cH, σ, hn, hm, bad, hirr, hloc, hlociso,
    hcont, hinfirr, hinf, hinfiso, hgood, hχ, c, hc, htrace⟩ :=
    hfac F G hG U hU hUI hUae μp hμae μinf P hP
  exact ⟨{
    V := V
    addV := aV
    moduleV := mV
    ρ := ρ
    admissible := hρ
    irreducible := hirr
    localOccurrence := hloc
    localIsotypy := hlociso
    H := H
    normH := nH
    innerH := iH
    completeH := cH
    σ := σ
    norm_apply := hn
    measurable_orbit := hm
    continuous := hcont
    infiniteIrreducible := hinfirr
    infiniteOccurrence := hinf
    infiniteIsotypy := hinfiso
    bad := bad
    fixed_line := fun p hp => (hgood p hp).2
    character := fun p hd => Classical.choose (hχ p hd)
    character_on_summand := fun p hd => (Classical.choose_spec (hχ p hd)).1
    character_bound := fun p hd => (Classical.choose_spec (hχ p hd)).2.1
    character_star := fun p hd => (Classical.choose_spec (hχ p hd)).2.2.1
    character_on_factor := fun p hd => (Classical.choose_spec (hχ p hd)).2.2.2
    scale := c
    scale_pos := hc
    trace_factor := htrace
  }⟩

end Langlands.TraceFormula
