import Langlands.TraceFormula.Ordinary.DiscreteRealization
import Langlands.Stabilization.Spectral.InducingSourcesProof
import Langlands.Stabilization.Spectral.GeometricFamilyProof
import Langlands.Stabilization.Spectral.LeviHeightActionProof
import Langlands.Stabilization.Spectral.LeviWeylCountProof
import Langlands.Stabilization.Spectral.ProperFinitenessProof

/-! # The ordinary trace family from the group and the archimedean coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.Stabilization.Spectral.LeviWeyl
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary.DiscreteData

open TwistedDiscrete TwistedDiscrete.ProperLevi

universe w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)

/-- Choose the common Iwasawa compact and a closed linear representation, keeping
exactly the smooth model used for the infinitesimal character. -/
def groupInduction : InductionData F G :=
  let I := (inducingSources.1 hG hs).choose
  ⟨hG, I.K, I.hmax, I.N, I.rho, I.hrho, d, hs, adelicDifferentialCommutator_of_smooth F G hs⟩

theorem groupInduction_common : HasCommonIwasawa (groupInduction hG hs) :=
  (inducingSources.1 hG hs).choose_spec.2

variable {r : ℕ} (c : RealCharacterDual F G ≃L[ℝ] EuclideanSpace ℝ (Fin r))
  (fr : ArchCartanFrame F G hs)

/-- The rational parabolics, Weyl classes and trace data for the identity twist. -/
def ofGroup : DiscreteData.{0} F G :=
  realize F G (properRealization_of geometricFamily leviHeightAction leviWeylCount properFiniteness)
    (groupInduction hG hs) (groupInduction_common hG hs) r c fr

theorem ofGroup_coordinates : (ofGroup hG hs c fr).coordinates = c := rfl

theorem ofGroup_frame : (ofGroup hG hs c fr).frame = fr := rfl

theorem ofGroup_atRadius (t : ℝ) : (ofGroup hG hs c fr).atRadius t = radiusSet hG fr t := rfl

variable (D : DiscreteData.{w} F G)

/-- Arthur's semistandard terms grouped into one rational conjugacy class. -/
def orbitWeight (i : D.Pair) : ℝ :=
  (orbitSize (D.parabolics.P i.1) : ℝ) *
    arthurWeight (D.parabolics.P i.1) (MulEquiv.refl _) i.2.rep

theorem weight_eq_orbitWeight (i : D.Pair) :
    (D.levi i.1).coefficient i.2.val = D.orbitWeight i := by
  have h := properCoefficient (D.parabolics.P i.1) (MulEquiv.refl _) i.2 i.2.val.out
    (Quotient.out_eq i.2.val)
  exact h.1.trans (h.2 leviWeylCount).2

theorem aDisc_orbitWeight (π : UnitaryClass.{0,0} (normOneSubgroup F G)) :
    D.aDisc π = (mainTerm D.induction.hG).coefficient π +
      ∑ i : D.Pair, (D.orbitWeight i : ℂ) * (D.terms.properTerm i).coefficient π := by
  rw [D.aDisc_eq]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [D.weight_eq_orbitWeight i]

theorem trace_orbitWeight (t : ℝ) (dg : Measure (normOneSubgroup F G))
    [IsFiniteMeasureOnCompacts dg] (f : C_c(normOneSubgroup F G, ℂ)) :
    D.trace t dg f = (mainTerm D.induction.hG).trace (D.atRadius t) dg f +
      ∑ i : D.Pair, (D.orbitWeight i : ℂ) * (D.terms.properTerm i).trace (D.atRadius t) dg f := by
  rw [D.trace_eq]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [D.weight_eq_orbitWeight i]

end Langlands.TraceFormula.Ordinary.DiscreteData
