import Langlands.TraceFormula.Ordinary.ResidualRows
import Langlands.TraceFormula.Ordinary.InducedCentre

/-! # Finite profiles from bounded rows on the inducing spaces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.DiscreteComponent

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.NormalizedDiscrete

universe w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  (D : DiscreteComponent.{w} F G) {n : ℕ} {J : Finset (Fin n)}

local notation "I₀" => D.data.induction
local notation "Hf" => FiniteAdelicGroupPoints F G

/-- Local finite dimension for the discrete eigenrows on the inducing spaces
that occur in the regular Weyl sum. -/
def FiniteInducingRows (Y : Fin n → smoothModel F D.data.induction.d) : Prop :=
  ∀ i : D.data.Pair, ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → ∀ L : ℝ, 1 ≤ L →
    FiniteDimensional ℂ (boundedRows (I₀).hsmooth (normOneTangent (I₀).hsmooth (I₀).hG ∘ Y)
      (D.data.terms.source i.1).ρ U L)

variable {Y : Fin n → smoothModel F D.data.induction.d}

theorem finiteInducingRows_of_isEmpty [IsEmpty D.data.Pair] : D.FiniteInducingRows Y :=
  fun i => isEmptyElim i

variable (hY : AdaptedFrame D.data.induction.hsmooth D.A.D.K Y J)
  (hB : HasRadiusCasimir D.data.frame Y J)

include hY hB

theorem proper_finiteProfiles_of_rows (hp : D.FiniteInducingRows Y) (t : ℝ) (i : D.data.Pair) :
    (D.data.terms.properTerm i).FiniteProfiles (I₀).hG (D.data.atRadius t) D.A.D := by
  refine (D.data.terms.properTerm i).finiteProfiles_of_boundedRows (I₀).hG D.A.D D.data.frame t
    (D.data.terms.source i.1).ρ (D.data.terms.source i.1).right.norm ?_ hY hB (hp i)
  intro g x
  exact (D.data.terms.action i _ x).trans (normOneInduced_projection (D.data.terms.source i.1) g x)

theorem finiteProfiles_of_rows (hr : mainTerm.FiniteResidualRows (I₀).hG (I₀).hsmooth Y)
    (hp : D.FiniteInducingRows Y) (t : ℝ) : D.FiniteProfiles t :=
  D.finiteProfiles_of_proper t
    (mainTerm.finiteProfiles_of_residual (I₀).hG D.A.D D.data.frame hY hB hr t)
    (D.proper_finiteProfiles_of_rows hY hB hp t)

theorem estimated_of_rows (hr : mainTerm.FiniteResidualRows (I₀).hG (I₀).hsmooth Y)
    (hp : D.FiniteInducingRows Y) (t : ℝ) (g : D.A.D.normOne) : D.Estimated t g :=
  D.estimated_of_finiteProfiles t (D.finiteProfiles_of_rows hY hB hr hp t) g

end Langlands.TraceFormula.Ordinary.DiscreteComponent
