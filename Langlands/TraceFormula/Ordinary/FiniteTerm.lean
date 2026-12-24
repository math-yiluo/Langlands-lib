import Langlands.TraceFormula.Ordinary.MeasuredGLTwoProjection
import Langlands.TraceFormula.Ordinary.FiniteProfiles
import Langlands.TraceFormula.Ordinary.DiscreteLinear
import Langlands.TraceFormula.Ordinary.OutsideFixed

/-! # Individual ordinary summands with finite profiles -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.DiscreteComponent

open CentralFibre TwistedDiscrete.SelectedTrace TwistedDiscrete.ProperLevi

universe w

attribute [local instance] haar measurable borel prob quotientMeasurable
  CentralDatum.invariant CentralDatum.finite

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : DiscreteComponent.{w} F G) (t : ℝ) (i : D.data.family.ι)

local notation "H" => normOneSubgroup F G
local notation "T" => D.data.family.term i
local notation "s" => D.data.atRadius t

/-- Support of the unweighted summand before collection across the family. -/
def termSupport : Set (UnitaryClass.{0,0} H) :=
  {π | (π ∈ s ∧ (T).coefficient π ≠ 0) ∧ π.HasCharacter D.A.onKernel}

variable (hp : (D.data.family.term i).FiniteProfiles D.data.induction.hG (D.data.atRadius t) D.A.D)

include hp

private theorem term_estimate (g : D.A.D.normOne) :
    HasTranslateEstimate (T).ρ D.dg (selectedSpan ((T).parts s)) g.val :=
  hasTranslateEstimate_of_finite _ _ _ _
    (g.val.continuous.integrable_of_hasCompactSupport g.val.hasCompactSupport)
    ((T).finite_translateSpace D.data.induction.hG s D.A.D hp g)

theorem term_traceClass (g : D.A.D.normOne) :
    IsTraceClass ((T).compression s D.dg g.val) := by
  let P : TraceFamily.{0,0,0} H :=
    { «ι» := Unit, term := fun _ => T, weight := fun _ => 1 }
  exact P.traceClass s D.dg g.val (fun _ => D.term_estimate t i hp g) ()

theorem term_traceable (g : D.A.D.normOne) (π : D.termSupport t i) :
    π.val.Traceable D.dg g.val :=
  ((T).expansion s D.dg g.val (D.term_traceClass t i hp g)).1
    ⟨π, π.property.1.1⟩ π.property.1.2

/-- Central integration and the character sum use only estimates for this index. -/
theorem term_expansion (g : D.A.D.normOne) :
    Integrable (fun q : LeftQuotient D.A.principal =>
      (T).trace s D.dg (CentralLift.translate q.out g.val) * (D.A.onKernel q.out : ℂ)) D.dq ∧
    HasSum (fun π : D.termSupport t i => (T).coefficient π * π.val.character D.dg g.val)
      (D.projectTerm t g T) := by
  let P : TraceFamily.{0,0,0} H :=
    { «ι» := Unit, term := fun _ => T, weight := fun _ => 1 }
  have h := P.term_projection s D.A.principal D.A.onKernel D.dg g.val D.dq D.A.central_kernel
    (fun _ => D.trivialOn i) D.right D.A.continuous_onKernel D.automorphic
    (fun _ => D.term_estimate t i hp g) ()
  refine ⟨h.1, ?_⟩
  let S := {π : UnitaryClass.{0,0} H // π ∈ s ∧ π.HasCharacter D.A.onKernel}
  let j : D.termSupport t i → S := fun π => ⟨π, π.property.1.1, π.property.2⟩
  have hj : Function.Injective j :=
    fun _ _ eq => Subtype.ext (congrArg (fun π : S => π.val) eq)
  refine (hj.hasSum_iff (f := fun π : S => (T).coefficient π * π.val.character D.dg g.val)
    (fun π hπ => ?_)).mpr h.2
  rw [show (T).coefficient π = 0 from by_contra fun hn =>
    hπ ⟨⟨π, ⟨π.property.1, hn⟩, π.property.2⟩, rfl⟩, zero_mul]

variable (L : D.A.Level)

/-- The unweighted, centrally projected summand on the level test space. -/
def termAt : L.space →ₗ[ℂ] ℂ where
  toFun f := D.projectTerm t (L.lift f) T
  map_add' f g := by
    refine (D.term_expansion t i hp (L.lift (f + g))).2.unique ?_
    refine ((D.term_expansion t i hp (L.lift f)).2.add
      (D.term_expansion t i hp (L.lift g)).2).congr_fun fun π => ?_
    rw [map_add, Submodule.coe_add, π.val.character_add D.dg _ _
      (D.term_traceable t i hp (L.lift f) π) (D.term_traceable t i hp (L.lift g) π), mul_add]
  map_smul' c f := by
    refine (D.term_expansion t i hp (L.lift (c • f))).2.unique ?_
    refine ((D.term_expansion t i hp (L.lift f)).2.mul_left c).congr_fun fun π => ?_
    rw [map_smul, Submodule.coe_smul_of_tower, π.val.character_smul D.dg _ c
      (D.term_traceable t i hp (L.lift f) π), mul_left_comm]

theorem termAt_lift (f : L.space) (g : D.A.D.normOne)
    (hl : D.A.project g = extend L.V D.A.Z L.K D.A.ζ f.val) :
    D.termAt t i hp L f = D.projectTerm t g T := by
  refine (D.term_expansion t i hp (L.lift f)).2.unique ?_
  refine (D.term_expansion t i hp g).2.congr_fun fun π => ?_
  rw [(D.character_eq L f π π.property.2 g hl).1]

theorem termAt_spherical (f : L.space) :
    HasSum (fun π : {π : D.termSupport t i // L.Unramified π.val} =>
      (T).coefficient π.val * π.val.val.character D.dg (L.lift f).val)
      (D.termAt t i hp L f) :=
  L.hasSum_unramified D.dg D.compatible (fun π : D.termSupport t i => π.val)
    (fun π => π.property.2) (fun π => (T).coefficient π.val) f
    (D.term_expansion t i hp (L.lift f)).2

end Langlands.TraceFormula.Ordinary.DiscreteComponent
