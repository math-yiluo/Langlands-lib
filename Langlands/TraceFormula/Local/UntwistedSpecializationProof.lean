import Langlands.TraceFormula.Local.UntwistedSpecializationStatement

/-! # Specialization of the two weighted integrals to ordinary conjugation -/

noncomputable section

set_option autoImplicit false
open scoped CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- With both twists trivial on the orbit factor, it is ordinary conjugation. -/
theorem weightedOrbit_refl_one {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (y : rationalPoints G)
    {H : Subgroup (rationalPoints G)} (h : H ≤ (rationalTwist (Iso.refl G)).centralizer y)
    (f : rationalPoints G → ℂ) :
    weightedOrbit (rationalTwist (Iso.refl G)) y h 1 f =
      conjugationOrbit y (h.trans (rationalTwist_refl_centralizer_le _)) f := by
  have hker : H ≤ (1 : rationalPoints G →* ℂˣ).ker := fun _ _ => rfl
  rw [weightedOrbit, dite_eq_left hker]
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    rw [conjugationOrbit, descend_mk, descend_mk]
    simp [rationalTwist, TwistedSpace.conj, TwistedSpace.ofAut, rationalPoints.mapEquiv,
      rationalPoints.map_apply]

/-- Both the equisingular integral and every summand in the limit specialize. -/
theorem untwistedSpecialization : UntwistedSpecializationStatement := by
  intro F _ _ _ _ G M _ _ _ _ _ τ
  have hD : sqrtDiscriminant (Iso.refl G) = ordinarySqrtDiscriminant (G := G) := by
    funext y
    simp [sqrtDiscriminant, adjointDifferential, adjointAt, ordinarySqrtDiscriminant,
      ordinaryAdjoint]
  refine ⟨?_, hD, ?_, ?_⟩
  · rfl
  · intro I _ V _ _ _ _ _ D dV _ p J C hs dg m f
    simp only [ParabolicHeights.equisingularJ, ParabolicHeights.centralizerDensity,
      hD, weightedOrbit_refl_one]
  · intro E _ _ _ _ _ R a T _ X p J Q C dg m f
    unfold ArthurData.arthurWeightedJ
    apply congrArg (Filter.limUnder _)
    funext t
    simp only [ArthurData.arthurSum, ArthurData.perturbedJ,
      ArthurData.density, hD, weightedOrbit_refl_one]

end Langlands.TraceFormula.Local
