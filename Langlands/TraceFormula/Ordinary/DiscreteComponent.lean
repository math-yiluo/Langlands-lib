import Langlands.TraceFormula.Ordinary.DiscreteData
import Langlands.TraceFormula.Ordinary.ProjectedTests

/-! # The central projection of the ordinary discrete trace on one component -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary

open CentralFibre

universe w

variable (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

local notation "H" => normOneSubgroup F G

namespace CentralDatum

variable {F G} (A : CentralDatum F G)

/-- Principal points inside the norm-one central subgroup. -/
def principal : Subgroup (kernel A.Z) :=
  (rationalNormOneSubgroup F G).comap (kernel A.Z).subtype

/-- The character used on norm-one lifts. -/
def onKernel : kernel A.Z →* Circle := A.ζ.comp (inclusion A.Z)

omit [IsAffine G.X.left] in
theorem continuous_onKernel : Continuous A.onKernel :=
  A.continuous.comp (show Continuous (inclusion A.Z) from
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

omit [IsAffine G.X.left] in
theorem central_kernel : kernel A.Z ≤ Subgroup.center H := by
  intro z hz
  exact Subgroup.mem_center_iff.mpr fun g => Subtype.ext
    (Subgroup.mem_center_iff.mp (A.central (show z.val ∈ A.Z from hz)) g.val)

end CentralDatum

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

attribute [local instance] CentralDatum.invariant CentralDatum.finite

/-- A component with central and quotient measures. The rational subgroup of
its central kernel is obtained by intersection with the principal subgroup. -/
structure DiscreteComponent where
  data : DiscreteData.{w} F G
  A : CentralDatum F G
  automorphic : ∀ z : A.principal, A.onKernel z.val = 1
  in_levi : ∀ l, ∀ z : A.principal, z.val.val.val ∈ (data.levi l).MF
  dg : Measure H
  [haar : dg.IsHaarMeasure]
  [measurable : MeasurableSpace (LeftQuotient A.principal)]
  [borel : BorelSpace (LeftQuotient A.principal)]
  dq : Measure (LeftQuotient A.principal)
  [prob : IsProbabilityMeasure dq]
  right : ∀ z, MeasurePreserving (rightTranslate A.principal z) dq dq
  [quotientMeasurable : MeasurableSpace (LeftQuotient (kernel A.Z))]
  dbar : Measure (LeftQuotient (kernel A.Z))
  compatible : IsCompatible (kernel A.Z) dg A.dz dbar

namespace DiscreteComponent

attribute [local instance] haar measurable borel prob quotientMeasurable

variable {F G} (D : DiscreteComponent.{w} F G)

theorem trivialOn : D.data.family.TrivialOn D.A.principal :=
  D.data.terms.trivialOn D.data.induction.hG D.A.principal
    (fun z => D.A.central z.property) (fun z => z.property) D.in_levi

variable (t : ℝ)

/-- Nonzero coefficients with the specified radius and central character. -/
def support : Set (UnitaryClass.{0,0} H) :=
  D.data.family.centralSupport (D.data.atRadius t) D.A.onKernel

theorem mem_support (π : UnitaryClass.{0,0} H) : π ∈ D.support t ↔
    (π ∈ D.data.atRadius t ∧ D.data.aDisc π ≠ 0) ∧ π.HasCharacter D.A.onKernel := Iff.rfl

/-- Scalar approximation and translate dimension bounds on a lift. -/
def Estimated (g : D.A.D.normOne) : Prop :=
  D.data.family.Estimated (D.data.atRadius t) D.dg g.val

/-- Average over the principal quotient of the norm-one central subgroup. -/
def projected (g : D.A.D.normOne) : ℂ :=
  D.data.family.projected (D.data.atRadius t) D.A.principal D.A.onKernel D.dg g.val D.dq

theorem projected_eq (g : D.A.D.normOne) : D.projected t g =
    ∫ q : LeftQuotient D.A.principal,
      D.data.trace t D.dg (CentralLift.translate q.out g.val) * (D.A.onKernel q.out : ℂ) ∂D.dq := rfl

theorem traceClass (g : D.A.D.normOne) (he : D.Estimated t g) (i : D.data.family.ι) :
    IsTraceClass ((D.data.family.term i).compression (D.data.atRadius t) D.dg g.val) :=
  D.data.family.traceClass _ _ _ he i

theorem traceable (g : D.A.D.normOne) (he : D.Estimated t g) (π : D.support t) :
    π.val.Traceable D.dg g.val :=
  D.data.family.traceable _ _ _ he ⟨π.val, π.property.1⟩

theorem projected_expansion (g : D.A.D.normOne) (he : D.Estimated t g) :
    Integrable (fun q : LeftQuotient D.A.principal =>
      D.data.trace t D.dg (CentralLift.translate q.out g.val) * (D.A.onKernel q.out : ℂ)) D.dq ∧
    HasSum (fun π : D.support t => D.data.aDisc π * π.val.character D.dg g.val)
      (D.projected t g) :=
  D.data.family.projected_expansion _ _ _ D.dg g.val D.dq D.A.central_kernel D.trivialOn
    D.right D.A.continuous_onKernel D.automorphic he

theorem projected_congr {g g' : D.A.D.normOne} (he : D.Estimated t g) (he' : D.Estimated t g')
    (h : D.A.project g = D.A.project g') : D.projected t g = D.projected t g' :=
  D.data.family.projected_eq_of_project_eq _ _ _ D.dg g.val D.dq D.A.central_kernel D.trivialOn
    D.right D.A.continuous_onKernel D.automorphic D.A.dz D.compatible he he'
    ((project_eq_iff D.A.Z D.A.dz D.A.ζ g.val g'.val).mp h)

variable (L : D.A.Level)

/-- The projected trace on a lift of the adelic unit extension. -/
def discreteAt (f : L.space) : ℂ := D.projected t (L.lift f)

/-- A central-character value is independent of the lift even before summing. -/
theorem character_eq (f : L.space) (π : UnitaryClass.{0,0} H) (hπ : π.HasCharacter D.A.onKernel)
    (g : D.A.D.normOne) (hl : D.A.project g = extend L.V D.A.Z L.K D.A.ζ f.val) :
    π.character D.dg (L.lift f).val = π.character D.dg g.val ∧
      (π.Traceable D.dg (L.lift f).val ↔ π.Traceable D.dg g.val) := by
  have h : D.A.project (L.lift f) = D.A.project g :=
    (L.project_lift f).trans ((L.adelic_apply f).trans hl.symm)
  exact π.character_eq_of_project_eq D.dg _ D.A.central_kernel hπ D.A.dz D.compatible
    ((project_eq_iff D.A.Z D.A.dz D.A.ζ _ _).mp h)

/-- Evaluation on any estimated lift of the same extension. -/
theorem discreteAt_eq (f : L.space) (he : D.Estimated t (L.lift f))
    (g : D.A.D.normOne) (hg : D.Estimated t g)
    (hl : D.A.project g = extend L.V D.A.Z L.K D.A.ζ f.val) :
    D.discreteAt t L f = D.projected t g :=
  D.projected_congr t he hg ((L.project_lift f).trans ((L.adelic_apply f).trans hl.symm))

theorem compare (L' : D.A.Level) {f : L.space} {f' : L'.space}
    (h : (L.adelic f).val = (L'.adelic f').val) :
    D.discreteAt t L f = D.discreteAt t L' f' := by
  unfold discreteAt
  rw [L.lift_eq L' h]

theorem expansion (f : L.space) (he : D.Estimated t (L.lift f)) :
    HasSum (fun π : D.support t => D.data.aDisc π * π.val.character D.dg (L.lift f).val)
      (D.discreteAt t L f) := (D.projected_expansion t _ he).2

theorem expansion_all (f : L.space) (he : D.Estimated t (L.lift f)) :
    HasSum (fun π : {π // π ∈ D.data.atRadius t ∧ π.HasCharacter D.A.onKernel} =>
      D.data.aDisc π * π.val.character D.dg (L.lift f).val) (D.discreteAt t L f) :=
  D.data.family.projected_expansion_all _ _ _ D.dg _ D.dq D.A.central_kernel D.trivialOn
    D.right D.A.continuous_onKernel D.automorphic he

theorem summable_norm (f : L.space) (he : D.Estimated t (L.lift f)) :
    Summable (fun π : D.support t => ‖D.data.aDisc π * π.val.character D.dg (L.lift f).val‖) :=
  (D.expansion t L f he).summable.norm

end DiscreteComponent

end Langlands.TraceFormula.Ordinary
