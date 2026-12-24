import Langlands.Stabilization.Spectral.GeometricFamily
import Langlands.Stabilization.Spectral.TraceCriterion
import Langlands.Stabilization.Spectral.PinnedDatum
import Langlands.TraceFormula.Ordinary.Normalized

/-! # Ordinary and twisted separation with the same untwisted sources -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u v z

/-- Fix the source spaces and their untwisted right actions. Only the regular classes,
transport, and the character normalizations need to change with the twist. -/
def SameSourceSeparation {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {D : InductionData F G} {B₀ : Datum D.hG A} {κ : Type} [Fintype κ]
    (R : ProperFamily D B₀ κ) (h : ProperInputs.{0})
    {C : Type v} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
    [MeasurableSpace C] [BorelSpace C] (B : Datum D.hG C) : Prop :=
  ∃ (T : ProperFamily D B κ) (n : ∀ l, Fintype (RegularClass (T.levi l))),
    letI := n
    T.M = R.M ∧ HEq T.P R.P ∧ (∀ l, HEq (T.source h l).ρ (R.source h l).ρ) ∧
    (CanonicalDiscreteTraceClass D.hG → (∀ l, HasHilbertSchmidtTests (R.source h l).ρ) →
      SeparatesAtEveryLabel.{v,0,z} T h)

/-- The untwisted counts are also available for summing over the labels. -/
def OrdinarySourceSeparation {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {e : RealCharacterDual F G ≃L[ℝ] A}
    {κ : Type} [Fintype κ] (R : ProperFamily D (ordinaryDatum D.hG e) κ)
    (h : ProperInputs.{0}) [∀ l, Fintype (RegularClass (R.levi l))] : Prop :=
  CanonicalDiscreteTraceClass D.hG → (∀ l, HasHilbertSchmidtTests (R.source h l).ρ) →
    SeparatesAtEveryLabel.{u,0,z} R h ∧
    Nonempty (CountedDiscreteSpectrum D.hsmooth
      (canonicalL2RightAction F G centralSplitTorusCharacter D.hG)) ∧
    ∀ l, Nonempty (CountedDiscreteSpectrum D.hsmooth (R.source h l).ρ)

/-- A single finite set of untwisted source tests suffices simultaneously for the
ordinary datum and for every normalized datum with algebraic twist. -/
def UniformTwists : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) {d : ℕ} (_ : SmoothOfRelativeDimension d G.X.hom)
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (e : RealCharacterDual F G ≃L[ℝ] A),
    ∃ (D : InductionData F G) (κ : Type) (R : ProperFamily D (ordinaryDatum hG e) κ)
      (h : ProperInputs.{0}) (m : Fintype κ) (n : ∀ l, Fintype (RegularClass (R.levi l))),
      letI := m
      letI := n
      D.d = d ∧ HasCommonIwasawa D ∧ OrdinarySourceSeparation.{u,z} R h ∧
      ∀ {C : Type v} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
        [MeasurableSpace C] [BorelSpace C] (B : Datum hG C) (σ : G ≅ G),
        (∀ g, B.θ g = AdelicGroupPoints.map F G G σ.hom g) → Continuous B.ω →
        (∀ g ∈ AdelicGroupPoints.rationalSubgroup F G, B.ω g = 1) →
          SameSourceSeparation.{u,v,z} R h B

/-- Uniform separation, including the split pinned involution in all positive ranks. -/
def UniformSeparationStatement : Prop :=
  UniformTwists.{u,v,z} ∧
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (hn : 0 < n),
    let G := Pinned.group F n
    ∃ (D : InductionData F G) (e : RealCharacterDual F G ≃L[ℝ] ℝ)
      (κ : Type) (R : ProperFamily D (ordinaryDatum D.hG e) κ)
      (h : ProperInputs.{0}) (m : Fintype κ) (r : ∀ l, Fintype (RegularClass (R.levi l))),
      letI := m
      letI := r
      D.d = n * n ∧ HasCommonIwasawa D ∧ OrdinarySourceSeparation.{0,z} R h ∧
        SameSourceSeparation.{0,0,z} R h (Pinned.datum F n hn)

end Langlands.Stabilization.Spectral
