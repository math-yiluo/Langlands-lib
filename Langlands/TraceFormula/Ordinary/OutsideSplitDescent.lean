import Langlands.TraceFormula.Ordinary.OutsideFinitePairs
import Langlands.TraceFormula.Ordinary.OutsideSplitAmbient
import Langlands.TraceFormula.Ordinary.OutsideSplitRealization

/-! Descent of the split torus coefficient and its finite correction to ambient classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Langlands.GMFamily Langlands.Global Langlands.Stabilization.Global
open Langlands.Stabilization.Spectral Langlands.Shimura.LevelHecke
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data.SL2EllipticTorus
open scoped RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideEstimate OutsideSplitting

variable {K : Type} [Field K] [NumberField K] {V T S : Finset (FinitePlace K)}

/-- Ambient classes in the image of unitary inducing characters. -/
@[ext] structure AmbientFamily (V : Finset (FinitePlace K)) where
  value : ∀ v : FinitePlace K, v ∉ V → FrobeniusClass (lgroup UnramifiedWeil)
  exists_lift : ∃ χ : HeckeCharacter K, χ.IsUnitary ∧ ∃ h : ramified χ ⊆ V,
    ∀ v hv, value v hv = ambientClass ((family χ V h).value v hv)

namespace AmbientFamily

variable (χ : HeckeCharacter K) (h : ramified χ ⊆ V) (hu : χ.IsUnitary)
  (p q : AmbientFamily V) {L : Submodule ℝ ℝ}

def ofCharacter (h : ramified χ ⊆ V) (hu : χ.IsUnitary) : AmbientFamily V where
  value v hv := ambientClass ((family χ V h).value v hv)
  exists_lift := ⟨χ, hu, h, fun _ _ => rfl⟩

theorem value_range (c : ∀ v : FinitePlace K, v ∉ V → FrobeniusClass (lgroup UnramifiedWeil)) :
    (∃ p : AmbientFamily V, p.value = c) ↔
      ∃ (χ : HeckeCharacter K) (h : ramified χ ⊆ V) (s : (spectrum K).Family V),
        χ.IsUnitary ∧ AdelicLevels.Realizes (awayCharacter χ h) s ∧
        ∀ v hv, c v hv = ambientClass (s.value v hv) := by
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨ψ, hu, g, he⟩ := p.exists_lift
    exact ⟨ψ, g, family ψ V g, hu, realizes ψ g, he⟩
  · rintro ⟨ψ, g, s, hu, hs, he⟩
    rw [(realizes_iff ψ g s).mp hs] at he
    exact ⟨ofCharacter ψ g hu, funext fun v => funext fun hv => (he v hv).symm⟩

def character := p.exists_lift.choose

theorem unitary : p.character.IsUnitary := p.exists_lift.choose_spec.1

theorem good : ramified p.character ⊆ V := p.exists_lift.choose_spec.2.choose

theorem value_eq (v : FinitePlace K) (hv : v ∉ V) :
    p.value v hv = ambientClass ((family p.character V p.good).value v hv) :=
  p.exists_lift.choose_spec.2.choose_spec v hv

theorem of_character : ofCharacter p.character p.good p.unitary = p :=
  AmbientFamily.ext (funext fun v => funext fun hv => (p.value_eq v hv).symm)

def restrict (i : V ⊆ T) : AmbientFamily T where
  value v hv := p.value v (fun hv' => hv (i hv'))
  exists_lift := ⟨p.character, p.unitary, p.good.trans i,
    fun v hv => p.value_eq v (fun hv' => hv (i hv'))⟩

theorem restrict_ofCharacter (i : V ⊆ T) :
    (ofCharacter χ h hu).restrict i = ofCharacter χ (h.trans i) hu := rfl

theorem restrict_trans (i : V ⊆ T) (j : T ⊆ S) :
    (p.restrict i).restrict j = p.restrict (i.trans j) := rfl

/-- The outside coefficient with the twist absorbed in the ambient classes. -/
def outside (L : Submodule ℝ ℝ) : ℂ := coefficient p.character p.good L 0

theorem outside_ofCharacter (L : Submodule ℝ ℝ) :
    (ofCharacter χ h hu).outside L = coefficient χ h L 0 := by
  let q := ofCharacter χ h hu
  exact Satake.r_paired_zero roots axis L (order q.character q.good) (order χ h)
    (fun β => ⟨rfl, fun v hv => paired_eq_of_ambient χ h _ q.good hu β hv (q.value_eq v hv).symm⟩)

theorem outside_self : p.outside axis = 1 := by
  rw [outside, coefficient_self, Pi.one_apply]

theorem outside_twist (hL : L ∈ leviSpaces roots axis) (x : ↥(axis ⊓ Lᗮ)) :
    (ofCharacter (twist χ x) (twist_good χ h x) (twist_unitary χ hu x)).outside L =
      coefficient χ h L x := by
  rw [outside_ofCharacter, coefficient_at_zero χ h hL x]

theorem outside_estimate (hL : L ∈ leviSpaces roots axis) :
    AnalyticEstimate (fun x : ↥(axis ⊓ Lᗮ) =>
      (ofCharacter (twist χ x) (twist_good χ h x) (twist_unitary χ hu x)).outside L) := by
  simp only [outside_twist χ h hu hL]
  exact estimate χ h hL

/-- The contribution of a finite set of good places, evaluated at the absorbed twist. -/
def correction (S : Finset (FinitePlace K)) (L : Submodule ℝ ℝ) : ℂ :=
  finiteCoefficient S (Satake.blocks (upperWeight K) (family p.character V p.good))
    roots axis chamber L 0

private theorem scales (s : (spectrum K).Family V) :
    ∀ β ∈ chamber, ∀ v ∈ S, (Satake.blocks (upperWeight K) s v β).scale = 1 / 2 := by
  intro β hβ v _
  rw [Satake.blocks_of_mem _ hβ]
  rfl

theorem correction_eq (hL : L ∈ leviSpaces roots axis) (hs : Disjoint S V)
    (he : ∀ v ∈ S, ∀ hv : v ∉ V, ambientClass ((family χ V h).value v hv) = p.value v hv) :
    p.correction S L =
      finiteCoefficient S (Satake.blocks (upperWeight K) (family χ V h)) roots axis chamber L 0 := by
  refine finiteCoefficient_paired_zero S _ _ (fun _ => 1 / 2) (fun _ => by norm_num)
    root_set axis_levi upper_chamber hL (scales _) (scales _) ?_
  intro β hβ v hv
  have hv' := Finset.disjoint_left.mp hs hv
  rw [Satake.blocks_of_mem _ hβ, Satake.blocks_of_mem _ hβ]
  exact fun z => (paired_eq_of_ambient _ p.good χ h p.unitary ⟨β, hβ⟩ hv'
    ((he v hv hv').trans (p.value_eq v hv')) z).symm

theorem correction_congr (hL : L ∈ leviSpaces roots axis) (hs : Disjoint S V)
    (he : ∀ v ∈ S, ∀ hv : v ∉ V, p.value v hv = q.value v hv) :
    p.correction S L = q.correction S L :=
  p.correction_eq _ q.good hL hs fun v hv hv' => (q.value_eq v hv').symm.trans (he v hv hv').symm

theorem outside_change (hL : L ∈ leviSpaces roots axis) (i : V ⊆ T) :
    p.outside L = convolution (subsystem roots L) axis
      (p.restrict i).outside (p.correction (T \ V)) := by
  have hres := congrArg (fun q : AmbientFamily V => q.restrict i) p.of_character
  change (ofCharacter p.character p.good p.unitary).restrict i = p.restrict i at hres
  rw [restrict_ofCharacter] at hres
  rw [outside, change _ _ hL i, ← hres]
  unfold combine convolution
  refine Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun W hW => ?_
  simp only [values, Submodule.coe_zero, map_zero, outside_ofCharacter, correction]

end AmbientFamily
end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
