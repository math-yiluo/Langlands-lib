import Langlands.TraceFormula.Ordinary.OutsideFixed
import Langlands.TraceFormula.Ordinary.DiscreteComponent
import Langlands.TraceFormula.Ordinary.LevelCharacter
import Langlands.Stabilization.Global.HeckeClass

/-! # Discrete coefficients at a level, grouped by local class -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.DiscreteComponent

universe w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (D : DiscreteComponent.{w} F G) (t : ℝ) (L : D.A.Level)

attribute [local instance] haar quotientMeasurable

/-- Unramified global classes in the central discrete support at radius `t`. -/
abbrev Spherical := {σ : D.support t // L.Unramified σ.val}

theorem spherical_expansion (f : L.space) (he : D.Estimated t (L.lift f)) :
    HasSum (fun σ : D.Spherical t L =>
      D.data.aDisc σ.val.val * σ.val.val.character D.dg (L.lift f).val) (D.discreteAt t L f) :=
  L.hasSum_unramified D.dg D.compatible (fun σ : D.support t => σ.val)
    (fun σ => σ.property.2) (fun σ => D.data.aDisc σ.val) f (D.expansion t L f he)

/-- Local classes and Satake families for spherical global classes, for a
choice of lifts of the local classes. -/
structure LocalLabels where
  U : HeckeSpectrum F G
  V : Finset (FinitePlace F)
  arch : ∀ v, Sum.inl v ∈ L.V
  places : ∀ v, v ∈ V ↔ Sum.inr v ∈ L.V
  level : ∀ g : awaySubgroup F G L.V, g ∈ L.K ↔
    ∀ v ∉ V, atPlace F G (.inr v) g.val ∈ U.K v
  inside : D.Spherical t L → L.Unitary.{0}
  outside : D.Spherical t L → U.Family V
  separates : ∀ σ τ, inside σ = inside τ → outside σ = outside τ → σ = τ

namespace LocalLabels

variable {D t L} (P : D.LocalLabels t L)

abbrev Label := P.U.Family P.V

/-- The discrete local support for the selected level. -/
def disc : Set L.Unitary.{0} := Set.range P.inside

def loc (σ : D.Spherical t L) : P.disc := ⟨P.inside σ, σ, rfl⟩

abbrev Fibre (ρ : P.disc) := ↥(P.loc ⁻¹' {ρ})

def label (ρ : P.disc) (σ : P.Fibre ρ) : P.Label := P.outside σ.val

theorem label_injective (ρ : P.disc) : Function.Injective (P.label ρ) := by
  intro σ τ he
  have hs : P.loc σ.val = ρ := σ.property
  have ht : P.loc τ.val = ρ := τ.property
  exact Subtype.ext (P.separates _ _ (congrArg Subtype.val (hs.trans ht.symm)) he)

/-- The global coefficient at the pair of labels, extended by zero. -/
def coefficient (ρ : P.disc) (c : P.Label) : ℂ :=
  if hc : ∃ σ : P.Fibre ρ, P.label ρ σ = c then D.data.aDisc hc.choose.val.val.val else 0

theorem coefficient_label (ρ : P.disc) (σ : P.Fibre ρ) :
    P.coefficient ρ (P.label ρ σ) = D.data.aDisc σ.val.val.val := by
  have h : ∃ τ : P.Fibre ρ, P.label ρ τ = P.label ρ σ := ⟨σ, rfl⟩
  rw [coefficient, dite_eq_left h, P.label_injective ρ h.choose_spec]

theorem support_coefficient (ρ : P.disc) :
    Function.support (P.coefficient ρ) = Set.range (P.label ρ) := by
  ext c
  constructor
  · intro hc
    by_contra h
    exact hc (dite_eq_right (show ¬ ∃ σ : P.Fibre ρ, P.label ρ σ = c from h))
  · rintro ⟨σ, rfl⟩
    change P.coefficient ρ _ ≠ 0
    rw [P.coefficient_label]
    exact σ.val.val.property.1.2

/-- The sum over outside labels with a factor depending on that label. -/
def weighted (ρ : P.disc) (r : P.Label → ℂ) : ℂ := ∑' c, P.coefficient ρ c * r c

theorem weighted_eq (ρ : P.disc) (r : P.Label → ℂ) :
    P.weighted ρ r = ∑' σ : P.Fibre ρ, D.data.aDisc σ.val.val.val * r (P.outside σ.val) := by
  have hs : Function.support (fun c => P.coefficient ρ c * r c) ⊆ Set.range (P.label ρ) := by
    rw [← P.support_coefficient]
    exact fun c hc h => hc (mul_eq_zero_of_left h _)
  rw [weighted, ← (P.label_injective ρ).tsum_eq hs]
  exact tsum_congr fun σ => congrArg (· * r (P.label ρ σ)) (P.coefficient_label ρ σ)

theorem weighted_one (ρ : P.disc) :
    P.weighted ρ (fun _ => 1) = ∑' σ : P.Fibre ρ, D.data.aDisc σ.val.val.val := by
  simp only [weighted_eq, mul_one]

variable (f : L.space) (he : D.Estimated t (L.lift f)) (tr : L.Unitary.{0} → ℂ)
  (htr : ∀ σ : D.Spherical t L, σ.val.val.character D.dg (L.lift f).val = tr (P.inside σ))

include he htr in
theorem local_expansion :
    HasSum (fun ρ : P.disc => P.weighted ρ (fun _ => 1) * tr ρ.val) (D.discreteAt t L f) := by
  refine ((D.spherical_expansion t L f he).tsum_fiberwise P.loc).congr_fun ?_
  intro ρ
  rw [weighted_one, ← tsum_mul_right]
  apply tsum_congr
  intro σ
  have hs : P.loc σ.val = ρ := σ.property
  symm
  exact congrArg (D.data.aDisc σ.val.val.val * ·) ((htr σ.val).trans
    (congrArg (fun τ : P.disc => tr τ.val) hs))

include he htr in
theorem summable_coefficient (ρ : P.disc) (hne : tr ρ.val ≠ 0) :
    Summable (P.coefficient ρ) := by
  apply ((P.label_injective ρ).summable_iff (f := P.coefficient ρ)
    (fun _ hx => by_contra fun h => hx ((P.support_coefficient ρ).le h))).mp
  apply (summable_mul_right_iff hne).mp
  refine ((D.spherical_expansion t L f he).summable.subtype (P.loc ⁻¹' {ρ})).congr ?_
  intro σ
  have hs : P.loc σ.val = ρ := σ.property
  exact congrArg₂ (· * ·) (P.coefficient_label ρ σ).symm ((htr σ.val).trans
    (congrArg (fun τ : P.disc => tr τ.val) hs))

end LocalLabels
end Langlands.TraceFormula.Ordinary.DiscreteComponent
