import Langlands.TraceFormula.Local.ArthurWeightStatement
import Langlands.Endoscopy.Weighted.WeightHullProof
import Langlands.Endoscopy.Weighted.TwistedWeightLimitProof

/-! # Proof that the hull volume is the value of the height family

The negated chamber heights of `ArthurHeights` form a positive `(G, M)`-orthogonal set
(field `positive`). The exponential family of such heights is a `(G, M)`-family, and the
regular limit of its chamber sum is the volume of the convex hull of the heights in the
relative space (`weightHull`). -/

noncomputable section

set_option autoImplicit false

open Classical
open scoped CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

theorem arthurWeight_eq_twistedWeight : ArthurWeightStatement := by
  intro F _ _ _ _ G M _ _ _ _ θ τ E _ _ _ mE bE R a A g H
  have hpos : IsPositiveOrthogonalSet R a (-H) := by
    intro S hS S' hS' v hadj
    obtain ⟨r, hr, hrv⟩ := A.positive g ⟨S, hS⟩ ⟨S', hS'⟩ v hadj
    refine ⟨r, hr, ?_⟩
    simp only [Pi.neg_apply, H, hS, hS', ↓reduceDIte, neg_sub_neg]
    rw [← hrv]
    exact (map_sub _ _ _).symm
  refine ⟨isFamily_heightFamily hpos, ?_⟩
  rw [weightHull R a A.roots A.flat H hpos]
  have hm : mE = borel E := BorelSpace.measurable_eq
  subst hm
  have hf : (fun P : parabolics R a =>
      (relativeSpace R a).orthogonalProjectionOnto ((-H P.val : a) : E)) =
      fun P => -A.height P g := by
    funext P
    have hP : ((-H P.val : a) : E) = ((-A.height P g : relativeSpace R a) : E) := by
      simp only [H, P.property, ↓reduceDIte, Submodule.coe_neg]
      rfl
    rw [hP, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  dsimp only [projectedWeight]
  rw [hf]

end Langlands.TraceFormula.Local
