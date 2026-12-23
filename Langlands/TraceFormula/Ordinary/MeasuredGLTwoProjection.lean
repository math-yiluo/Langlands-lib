import Langlands.TraceFormula.Ordinary.MeasuredGLTwo
import Langlands.TraceFormula.Ordinary.DiscreteComponent
import Langlands.TraceFormula.Ordinary.TermProjection

/-! # Main and proper central averages in the ordinary discrete distribution -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

open CentralFibre

universe w

namespace DiscreteComponent

attribute [local instance] haar measurable borel prob quotientMeasurable
  CentralDatum.invariant CentralDatum.finite

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : DiscreteComponent.{w} F G) (t : ℝ)

local notation "H" => normOneSubgroup F G

/-- Average one fixed-radius trace on the principal quotient of the central kernel. -/
def projectTerm (g : D.A.D.normOne) (T : TraceTerm.{0,0} H) : ℂ :=
  T.projected (D.data.atRadius t) D.A.principal D.A.onKernel D.dg g.val D.dq

theorem projectTerm_expansion (g : D.A.D.normOne) (he : D.Estimated t g)
    (i : D.data.family.ι) :
    Integrable (fun q : LeftQuotient D.A.principal =>
      (D.data.family.term i).trace (D.data.atRadius t) D.dg (CentralLift.translate q.out g.val) *
        (D.A.onKernel q.out : ℂ)) D.dq ∧
    HasSum (fun π : {π // π ∈ D.data.atRadius t ∧ π.HasCharacter D.A.onKernel} =>
      (D.data.family.term i).coefficient π * π.val.character D.dg g.val)
      (D.projectTerm t g (D.data.family.term i)) :=
  D.data.family.term_projection _ _ _ D.dg g.val D.dq D.A.central_kernel D.trivialOn
    D.right D.A.continuous_onKernel D.automorphic he i

/-- Changing the lift preserves even the separate summands before weighting. -/
theorem projectTerm_congr {g g' : D.A.D.normOne} (he : D.Estimated t g)
    (he' : D.Estimated t g') (h : D.A.project g = D.A.project g') (i : D.data.family.ι) :
    D.projectTerm t g (D.data.family.term i) = D.projectTerm t g' (D.data.family.term i) := by
  apply (D.projectTerm_expansion t g he i).2.unique
  refine (D.projectTerm_expansion t g' he' i).2.congr_fun fun π => ?_
  exact congrArg ((D.data.family.term i).coefficient π * ·)
    (π.val.character_eq_of_project_eq D.dg g.val D.A.central_kernel π.property.2 D.A.dz
      D.compatible ((project_eq_iff D.A.Z D.A.dz D.A.ζ g.val g'.val).mp h)).1

theorem projected_eq_terms (g : D.A.D.normOne) (he : D.Estimated t g) :
    D.projected t g = D.projectTerm t g (mainTerm D.data.induction.hG) +
      ∑ i : D.data.Pair, ((D.data.levi i.1).coefficient i.2.val : ℂ) *
        D.projectTerm t g (D.data.terms.properTerm i) := by
  refine (D.data.family.projected_eq_sum _ _ _ D.dg g.val D.dq D.A.central_kernel
    D.trivialOn D.right D.A.continuous_onKernel D.automorphic he).trans ?_
  change (∑ o : Option D.data.Pair,
    o.elim (1 : ℂ) (fun i => ((D.data.levi i.1).coefficient i.2.val : ℂ)) *
    D.projectTerm t g (o.elim (mainTerm D.data.induction.hG) D.data.terms.properTerm)) = _
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, one_mul]

end DiscreteComponent

namespace MeasuredGLTwo

open TwistedDiscrete TwistedDiscrete.ProperLevi

variable (hF : GLTwoFamilyStatement.{0}) {n : ℕ}
    (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : LeviHeightActionStatement) (hC : GLTwoCoefficientStatement)
    (frame : ArchCartanFrame ℚ GLTwo.G (borels hF).D.hsmooth)
    (D : DiscreteComponent.{0} ℚ GLTwo.G) (hd : D.data = data hF e hA hC frame)
    (t : ℝ)

local notation "D₀" => data hF e hA hC frame
local notation "j₀" => exchangeIndex hF e hA hC frame

include hd

/-- The two projected traces for the measured pair of rational Borels. -/
theorem projected (g : D.A.D.normOne) (he : D.Estimated t g) :
    D.projected t g = D.projectTerm t g (mainTerm (borels hF).D.hG) +
      1 / 4 * D.projectTerm t g ((D₀).terms.properTerm j₀) := by
  rw [D.projected_eq_terms t g he, hd]
  exact congrArg (D.projectTerm t g (mainTerm (borels hF).D.hG) + ·)
    (proper_sum hF e hA hC frame fun i => D.projectTerm t g ((D₀).terms.properTerm i))

/-- The contribution to the distribution at a level, using its chosen lift. -/
theorem discreteAt (L : D.A.Level) (f : L.space) (he : D.Estimated t (L.lift f)) :
    D.discreteAt t L f = D.projectTerm t (L.lift f) (mainTerm (borels hF).D.hG) +
      1 / 4 * D.projectTerm t (L.lift f) ((D₀).terms.properTerm j₀) :=
  projected hF e hA hC frame D hd t (L.lift f) he

/-- Any estimated lift of the same adelic extension gives the two-term formula. -/
theorem discreteAt_lift (L : D.A.Level) (f : L.space) (he : D.Estimated t (L.lift f))
    (g : D.A.D.normOne) (hg : D.Estimated t g)
    (hl : D.A.project g = extend L.V D.A.Z L.K D.A.ζ f.val) :
    D.discreteAt t L f = D.projectTerm t g (mainTerm (borels hF).D.hG) +
      1 / 4 * D.projectTerm t g ((D₀).terms.properTerm j₀) :=
  (D.discreteAt_eq t L f he g hg hl).trans (projected hF e hA hC frame D hd t g hg)

end MeasuredGLTwo
end Langlands.TraceFormula.Ordinary
