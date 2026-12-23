import Langlands.TraceFormula.Ordinary.HyperspecialLabels
import Langlands.TraceFormula.Ordinary.OutsideFixed
import Langlands.Global.AdelicNormOneCanonicalTranslate

/-! # Spherical expansion of the projected discrete trace -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Stabilization.Spectral
open Langlands.Stabilization.Geometric

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete CentralFibre

universe w

variable {F : Type} [Field F] [NumberField F]

section

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (L : AdelicLevels F G)
    (V : Finset (Langlands.Global.FinitePlace F))

local notation "H" => normOneSubgroup F G

namespace CentralDatum.Level

variable {A : CentralDatum F G} (T : A.Level)

/-- The compact subgroup used in the unit extension agrees, inside the adelic
point group, with the level used for spherical labels. -/
def MatchesOutside : Prop :=
  T.K.map (awaySubgroup F G T.V).subtype = CanonicalSelectedTrace.outside (G := G) L.L V

theorem unramified_iff_fixed (hG : IsConnectedReductive G) (π : UnitaryClass.{0,0} H)
    (h : T.MatchesOutside L V) : T.Unramified π ↔ π.OutsideFixed hG L V := by
  have act (k : T.K) (x : π.model.P.space) :
      (π.model.act (T.outsideInclusion k) x).val = π.model.inflated hG k.val.val x.val := by
    change π.model.ρ (T.outsideInclusion k) x.val =
      π.model.ρ (canonicalNormOneProjection hG (T.outsideInclusion k).val) x.val
    rw [canonicalNormOneProjection_coe]
  constructor
  · rintro ⟨x, hx, hk⟩
    refine ⟨x.val, x.property, fun he => hx (Subtype.ext he), ?_⟩
    intro g hg
    rw [← show T.K.map (awaySubgroup F G T.V).subtype = _ from h] at hg
    obtain ⟨k, hk', rfl⟩ := hg
    exact (act ⟨k, hk'⟩ x).symm.trans (congrArg Subtype.val (hk ⟨k, hk'⟩))
  · rintro ⟨x, hx, hn, hk⟩
    refine ⟨⟨x, hx⟩, fun he => hn (congrArg Subtype.val he), fun k => Subtype.ext ?_⟩
    rw [act]
    apply hk
    rw [← show T.K.map (awaySubgroup F G T.V).subtype = _ from h]
    exact ⟨k.val, k.property, rfl⟩

end CentralDatum.Level

variable [IsAffineHom G.X.hom]

namespace DiscreteComponent

attribute [local instance] haar measurable borel prob quotientMeasurable CentralDatum.invariant

variable (D : DiscreteComponent.{w} F G) (t : ℝ) (T : D.A.Level)

theorem labelTrace_congr (s : D.data.LabelFibre L V t)
    {g g' : D.A.D.normOne} (he : D.Estimated t g) (he' : D.Estimated t g')
    (h : D.A.project g = D.A.project g') : D.labelTrace L V s.val g = D.labelTrace L V s.val g' :=
  D.data.family.projected_eq_of_project_eq _ _ _ D.dg g.val D.dq D.A.central_kernel D.trivialOn
    D.right D.A.continuous_onKernel D.automorphic D.A.dz D.compatible
    (D.data.family.estimated_mono _ _ he ((D.data.slices L V t).subset s))
    (D.data.family.estimated_mono _ _ he' ((D.data.slices L V t).subset s))
    ((project_eq_iff D.A.Z D.A.dz D.A.ζ g.val g'.val).mp h)

theorem label_of_invariant (h : T.MatchesOutside L V) (hc : OutsideAlgebra.SphericalOff L V)
    (g : D.A.D.normOne) (hg : T.LeftInvariantProjection g.val)
    (π : UnitaryClass.{0,0} H) (hπ : π ∈ D.support t) (hn : π.character D.dg g.val ≠ 0) :
    ∃! s : D.data.LabelFibre L V t, π ∈ D.data.labelled L V s.val := by
  apply (D.data.label_iff_fixed L V t hc hπ.1).mpr
  apply (T.unramified_iff_fixed L V D.data.induction.hG π h).mp
  exact of_not_not fun hr =>
    hn (T.character_zero_of_leftInvariantProjection D.dg D.compatible π hπ.2 g.val hg hr)

theorem label_of_nonzero (h : T.MatchesOutside L V) (hc : OutsideAlgebra.SphericalOff L V)
    (f : T.space) (π : UnitaryClass.{0,0} H) (hπ : π ∈ D.support t)
    (hn : π.character D.dg (T.lift f).val ≠ 0) :
    ∃! s : D.data.LabelFibre L V t, π ∈ D.data.labelled L V s.val :=
  D.label_of_invariant L V t T h hc _ (T.project_lift_left f) π hπ hn

theorem projected_labels_of_invariant (h : T.MatchesOutside L V)
    (hc : OutsideAlgebra.SphericalOff L V) (g : D.A.D.normOne)
    (he : D.Estimated t g) (hg : T.LeftInvariantProjection g.val) :
    HasSum (fun s : D.data.LabelFibre L V t => D.labelTrace L V s.val g)
      (D.projected t g) := by
  apply D.projected_labels L V t _ he
  intro π hπ hn
  obtain ⟨s, hs, -⟩ := D.label_of_invariant L V t T h hc g hg π hπ hn
  obtain ⟨a, ha⟩ := s.property.1.1
  exact ⟨a, ha.symm ▸ (show π.HasLabel D.data.induction.hG L.L V s.val from hs)⟩

theorem discreteAt_labels (h : T.MatchesOutside L V) (hc : OutsideAlgebra.SphericalOff L V)
    (f : T.space) (he : D.Estimated t (T.lift f)) :
    HasSum (fun s : D.data.LabelFibre L V t => D.labelTrace L V s.val (T.lift f))
      (D.discreteAt t T f) :=
  D.projected_labels_of_invariant L V t T h hc _ he (T.project_lift_left f)

theorem discreteAt_labels_lift (h : T.MatchesOutside L V) (hc : OutsideAlgebra.SphericalOff L V)
    (f : T.space) (he : D.Estimated t (T.lift f)) (g : D.A.D.normOne) (hg : D.Estimated t g)
    (hl : D.A.project g = extend T.V D.A.Z T.K D.A.ζ f.val) :
    HasSum (fun s : D.data.LabelFibre L V t => D.labelTrace L V s.val g)
      (D.discreteAt t T f) := by
  refine (D.discreteAt_labels L V t T h hc f he).congr_fun fun s => ?_
  exact (D.labelTrace_congr L V t s he hg
    ((T.project_lift f).trans ((T.adelic_apply f).trans hl.symm))).symm

end DiscreteComponent

end

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  componentAffineHom componentFintype DiscreteComponent.haar

variable {G : GlobalKGroup F} (D : DiscreteSystem.{w} G) (L : D.Level) (t : ℝ)

namespace DiscreteSystem.Level

variable {D}

/-- The union of the component label fibres at this radius. -/
abbrev Labels := Σ i, L.ComponentLabels t i

/-- Central projection of the trace indexed by a tagged label. -/
def labelValue (s : L.Labels t) (f : L.Tests) : ℂ :=
  (D.component s.1).labelTrace (L.levels s.1) L.finite s.2.val ((L.test s.1).lift (f s.1))

theorem label_of_value_ne_zero (π : D.Support t) (f : L.Tests) (hn : L.value (D.tag π) f ≠ 0) :
    ∃! s : L.ComponentLabels t π.1, π.2.val ∈
      (D.component π.1).data.labelled (L.levels π.1) L.finite s.val :=
  (D.component π.1).label_of_nonzero _ _ t _ (L.outside π.1) (L.sphericalOff π.1) (f π.1)
    π.2.val π.2.property hn

end DiscreteSystem.Level

/-- Absolute expansion by the actual labels of the given hyperspecial level. -/
theorem discreteAt_labels (f : L.Tests) (he : L.Estimated t f) :
    HasSum (fun s : L.Labels t => L.labelValue t s f) (discreteAt D L t f) := by
  let b (i : G.Index) := (D.component i).discreteAt t (L.test i) (f i)
  have h (i : G.Index) : HasSum (fun s : L.ComponentLabels t i => L.labelValue t ⟨i, s⟩ f) (b i) :=
    (D.component i).discreteAt_labels _ _ t _ (L.outside i) (L.sphericalOff i) (f i) (he i)
  refine (hasSum_fintype b).sigma_of_hasSum h (Summable.of_norm ?_)
  exact (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
    ⟨fun i => (h i).summable.norm, (hasSum_fintype _).summable⟩

end Langlands.TraceFormula.Ordinary
