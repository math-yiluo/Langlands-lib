import Langlands.TraceFormula.Ordinary.DiscreteComponent
import Langlands.TraceFormula.Ordinary.SpectralSlices
import Langlands.Stabilization.Spectral.AdelicSpectralLabel
import Langlands.Stabilization.Spectral.FixedRadius
import Langlands.TraceFormula.TwistedDiscrete.LabelOrthogonality

/-! # Spherical labels of the ordinary discrete family -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

universe w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F))

local notation "H" => normOneSubgroup F G

omit [LocallyOfFiniteType G.X.hom] in
theorem compact_outside : IsCompact (CanonicalSelectedTrace.outside (G := G) L.L V :
    Set (AdelicGroupPoints F G)) := by
  rw [← L.away_eq]
  exact (L.away V).isCompact.image continuous_subtype_val

theorem UnitaryClass.common_label {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
    {hG : IsConnectedReductive G} {π : UnitaryClass.{0,0} H} {a b : Label F G hs}
    (ha : π.HasLabel hG L.L V a) (hb : π.HasLabel hG L.L V b) :
    a.ν = b.ν ∧ Set.EqOn a.c b.c (awayPoints F G V) := by
  refine ⟨UnitaryModel.Selected.unique ha hb, ?_⟩
  intro g hg
  obtain ⟨s, hs⟩ := outside_transversal L.L V (compact_outside L V) L.eventual g hg
  obtain ⟨x, hx, hn, hK, -⟩ := ha.2.1
  exact smul_left_injective ℂ hn
    ((ha.2.2.2 g hg s hs x hx hK).symm.trans (hb.2.2.2 g hg s hs x hx hK))

variable [IsAffineHom G.X.hom]

namespace DiscreteData

variable (D : DiscreteData.{w} F G)

/-- The labels of actual main or proper isotypic parts, with outside values
coming from the level Hecke algebra in volume-one normalization. -/
def labels : Set (Label F G D.induction.hsmooth) :=
  {s | s ∈ Set.range (heckeLabel D.induction.hsmooth V (L.away V)) ∧
    ∃ i, ∃ π ∈ Set.range (D.family.term i).classOf, π.HasLabel D.induction.hG L.L V s}

theorem distinct_labels : DistinctLabels (D.labels L V) V := by
  apply distinctLabels_of_zero_extension
  rintro ⟨_, ⟨a, rfl⟩, -⟩ g hg
  exact dite_eq_right hg

/-- The radius function used for the ordinary specialization of `atRadius`. -/
abbrev radius := infinitesimalRadius F G D.induction.hsmooth D.frame

/-- The fixed-radius index of the normalized sum. -/
abbrev LabelFibre (t : ℝ) :=
  {s : Label F G D.induction.hsmooth // s ∈ D.labels L V ∧ D.radius s.ν = t}

/-- All classes with a given label, before the central projection. -/
def labelled (s : Label F G D.induction.hsmooth) : Set (UnitaryClass.{0,0} H) :=
  {π | π.HasLabel D.induction.hG L.L V s}

variable (t : ℝ)

def slices : SpectralSlices (D.atRadius t) (D.LabelFibre L V t) where
  classes s := D.labelled L V s.val
  subset s π h := ⟨s.val.ν, UnitaryModel.Selected.forget h, s.property.2⟩
  unique := by
    intro i j π hi hj
    obtain ⟨hν, hc⟩ := UnitaryClass.common_label L V hi hj
    exact Subtype.ext (congrArg (fun x : D.labels L V => x.val)
      (D.distinct_labels L V ⟨i.val, i.property.1⟩ ⟨j.val, j.property.1⟩ hν hc))

theorem mem_slices {π : UnitaryClass.{0,0} H} (hπ : π ∈ D.family.support (D.atRadius t))
    {s : Label F G D.induction.hsmooth}
    (hs : s ∈ Set.range (heckeLabel D.induction.hsmooth V (L.away V)))
    (hl : π.HasLabel D.induction.hG L.L V s) :
    ∃ i, π ∈ (D.slices L V t).classes i := by
  obtain ⟨i, -, hi⟩ := D.family.occurs hπ.2
  obtain ⟨ν, hν, ht⟩ := hπ.1
  have he : s.ν = ν := UnitaryModel.Selected.unique hl hν
  exact ⟨⟨s, ⟨hs, i, π, hi, hl⟩, (congrArg D.radius he).trans ht⟩, hl⟩

variable (dg : Measure (normOneSubgroup F G)) [IsFiniteMeasureOnCompacts dg]
    [Measure.IsMulLeftInvariant dg] (f : C_c(↥(normOneSubgroup F G), ℂ))

theorem trace_labels (he : D.family.Estimated (D.atRadius t) dg f)
    (hc : ∀ π ∈ D.family.support (D.atRadius t), π.character dg f ≠ 0 →
      ∃ a, π.HasLabel D.induction.hG L.L V
        (heckeLabel D.induction.hsmooth V (L.away V) a)) :
    HasSum (fun i : D.LabelFibre L V t => D.family.trace (D.labelled L V i.val) dg f)
      (D.trace t dg f) := by
  refine D.family.trace_slices dg f (D.slices L V t) he ?_
  intro π hπ hn
  obtain ⟨a, ha⟩ := hc π hπ hn
  exact D.mem_slices L V t hπ ⟨a, rfl⟩ ha

end DiscreteData

namespace DiscreteComponent

attribute [local instance] haar measurable borel prob quotientMeasurable

variable (D : DiscreteComponent.{w} F G) (t : ℝ)

/-- Central projection of a single ordinary label. -/
def labelTrace (s : Label F G D.data.induction.hsmooth) (g : D.A.D.normOne) : ℂ :=
  D.data.family.projected (D.data.labelled L V s) D.A.principal D.A.onKernel D.dg g.val D.dq

theorem projected_labels (g : D.A.D.normOne) (he : D.Estimated t g)
    (hc : ∀ π ∈ D.support t, π.character D.dg g.val ≠ 0 →
      ∃ a, π.HasLabel D.data.induction.hG L.L V
        (heckeLabel D.data.induction.hsmooth V (L.away V) a)) :
    HasSum (fun i : D.data.LabelFibre L V t => D.labelTrace L V i.val g)
      (D.projected t g) := by
  refine D.data.family.projected_slices _ _ _ _ _ D.A.central_kernel D.trivialOn
    D.right D.A.continuous_onKernel D.automorphic (D.data.slices L V t) he ?_
  intro π hπ hn
  obtain ⟨a, ha⟩ := hc π hπ hn
  exact D.data.mem_slices L V t hπ.1 ⟨a, rfl⟩ ha

end DiscreteComponent
end Langlands.TraceFormula.Ordinary
