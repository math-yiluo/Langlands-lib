import Langlands.TraceFormula.Ordinary.DiscreteData
import Langlands.Stabilization.Spectral.ProperRealization

/-! # The ordinary discrete data realized from the rational parabolics of the group -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi

variable (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

omit [IsAffineHom G.X.hom] in
/-- The identity of `G(𝔸)` is a geometric twist: it is induced by the identity of `G`
and has order one on the split centre. -/
theorem isGeometricTwist_refl :
    LeviHeight.IsGeometricTwist (MulEquiv.refl (AdelicGroupPoints F G)) := by
  refine ⟨⟨Iso.refl G, fun g => ?_⟩, 1, Nat.one_pos, fun z _ => rfl⟩
  change g = g ≫ 𝟙 G.X
  exact (Category.comp_id g).symm

namespace DiscreteData

/-- The ordinary discrete data with the given induction data, height coordinates and
Cartan frame, indexed by the rational conjugacy classes of proper Levi images of `G`
as supplied by the realization of the proper Levi index. -/
def realize (h : ProperRealizationStatement.{0}) (I : InductionData F G)
    (hI : HasCommonIwasawa I) (r : ℕ)
    (c : RealCharacterDual F G ≃L[ℝ] EuclideanSpace ℝ (Fin r))
    (fr : ArchCartanFrame F G I.hsmooth) : DiscreteData.{0} F G :=
  let e := h (B := ordinaryDatum I.hG c) hI (isGeometricTwist_refl F G) continuous_const
    (fun _ _ => rfl)
  let _ : Finite e.choose := e.choose_spec.choose_spec.1
  { induction := I
    rank := r
    coordinates := c
    frame := fr
    Index := e.choose
    indexFinite := Fintype.ofFinite _
    parabolics := e.choose_spec.choose
    height_proper := fun l => (e.choose_spec.choose_spec.2 l).1
    height_action := fun l g hg => ((e.choose_spec.choose_spec.2 l).2.2.2.2 g hg).1
    weyl_finite := fun l => (e.choose_spec.choose_spec.2 l).2.1 }

variable {F G} (h : ProperRealizationStatement.{0}) (I : InductionData F G)
  (hI : HasCommonIwasawa I) (r : ℕ) (c : RealCharacterDual F G ≃L[ℝ] EuclideanSpace ℝ (Fin r))
  (fr : ArchCartanFrame F G I.hsmooth)

theorem realize_induction : (realize F G h I hI r c fr).induction = I := rfl

theorem realize_rank : (realize F G h I hI r c fr).rank = r := rfl

theorem realize_coordinates : (realize F G h I hI r c fr).coordinates = c := rfl

theorem realize_frame : (realize F G h I hI r c fr).frame = fr := rfl

end DiscreteData

end Langlands.TraceFormula.Ordinary
