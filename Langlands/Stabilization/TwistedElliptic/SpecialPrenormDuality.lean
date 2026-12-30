import Langlands.Stabilization.TwistedElliptic.SpecialPrenormUnitaryForm
import Langlands.GroupScheme.Reductive.TwistedStableBorelPair

/-! # Quasi-semisimplicity of the rational duality -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization

open GroupScheme
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local notation "K" => AlgebraicClosure ℝ
local notation "S" => Spec (CommRingCat.of K)

private theorem involution_square {V : GroupScheme S} (hV : IsConnectedReductive V)
    (φ : V ≅ V) (hφ : ∀ x, rationalPoints.map φ.hom (rationalPoints.map φ.hom x) = x) :
    (fun e : V ≅ V => e ≪≫ φ)^[2] (Iso.refl _) = V.innerIso 1 := by
  have := hV.isAffineHom
  have := hV.smooth
  have : IsReduced V.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ V.X.hom
  apply Iso.ext
  change ((Iso.refl _ ≪≫ φ) ≪≫ φ).hom = _
  rw [Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp, innerIso_one_hom]
  apply Grp.hom_ext
  refine hom_ext_of_denseRationalPoints (hasDenseRationalPoints_of_smooth_of_isSepClosed K V.X) ?_
  intro x
  rw [Grp.comp_hom_hom, Grp.id_hom_hom, ← Category.assoc, Category.comp_id]
  exact hφ x

theorem quasiSemisimple_duality {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    (θ : G ≅ G) {V : GroupScheme S} (hV : IsConnectedReductive V)
    (e : overClosure G ≅ V) (φ : V ≅ V)
    (he : (GroupScheme.baseChange (toAlgebraicClosure ℝ)).mapIso θ ≪≫ e = e ≪≫ φ)
    (hφ : ∀ x, rationalPoints.map φ.hom (rationalPoints.map φ.hom x) = x) :
    IsQuasiSemisimple θ 1 := by
  obtain ⟨B, T, i, j, hpair, f, g, hf, hg⟩ := twistedStableBorelPair K V hV φ 2 (by decide)
    1 (involution_square hV φ hφ) (by
      intro n ρ
      rw [map_one, Matrix.GeneralLinearGroup.coe_one, Matrix.toLin'_one]
      exact Module.End.isSemisimple_id) (map_one _)
  exact quasiSemisimple_one θ e φ he i j hpair
    (by rw [hf, SubgroupFunctor.range_iso_comp])
    (by rw [hg, SubgroupFunctor.range_iso_comp])

end Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization
