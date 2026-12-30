import Langlands.Stabilization.TwistedElliptic.RationalGeometricMaps
import Langlands.Stabilization.TwistedElliptic.RationalTestAction
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison

/-! # Test isomorphisms for conjugation of special points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialComparison

open GroupScheme Adelic Global Endoscopy TorusResolution GaloisH1 TestIso InnerFormTransport SpecialPrenormInner

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F]

private theorem geom_refl (H : GroupScheme (Spec (CommRingCat.of F))) (x : Geom H) :
    geomIso (Iso.refl (overClosure H)) x = x := by
  change geomEquiv H (rationalPoints.map (𝟙 (overClosure H)) ((geomEquiv H).symm x)) = x
  exact (geomEquiv H).apply_symm_apply x

/-- The identity chart lets us use the test maps for the geometric
isomorphism `Int(f)` without changing the original inner form. -/
def identityForm (L : QuasiSplitChart F) : TwistedInnerForm L.twist L where
  groupIso := Iso.refl _
  origin := 1
  compatible := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.refl_hom, map_one, innerIso_one_hom,
      Category.comp_id, Category.id_comp]
  u := fun _ => 1
  z := fun _ => 1
  u_cont := IsLocallyConstant.const _
  z_cont := IsLocallyConstant.const _
  z_central _ := one_mem _
  defect_central _ _ := by simp only [defect, smul_one, inv_one, mul_one]; exact one_mem _
  defect_eq _ _ := by simp only [defect, smul_one, inv_one, mul_one, map_one]
  group_descent _ _ := by rw [geom_refl, geom_refl, one_mul, inv_one, mul_one]
  space_descent _ _ := by
    simp only [chartMap, geom_refl, mul_one, inv_one, one_mul, TwistedSpace.conj,
      TwistedSpace.one_left, TwistedSpace.right_one]

variable [NumberField F] {L : QuasiSplitChart F} {q r y : Geom L.group}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {M : StableModel L q} {N : StableModel L r} {T : TorusResolution M.i} {R : TorusResolution N.i}

omit [NumberField F] in
/-- Write the special alignment in the form used by `GeometricMaps`. -/
theorem alignment_eq (L : QuasiSplitChart F) (y : Geom L.group) :
    (fun g => y⁻¹ * g * y) = (fun g => y⁻¹ * geomIso (identityForm L).groupIso g * (y⁻¹)⁻¹) := by
  funext g
  change y⁻¹ * g * y = y⁻¹ * geomIso (Iso.refl (overClosure L.group)) g * (y⁻¹)⁻¹
  rw [geom_refl, inv_inv]

theorem geometric_maps (h : D.Identifies q r y)
    (A : T.Alignment R (fun g => y⁻¹ * geomIso (identityForm L).groupIso g * (y⁻¹)⁻¹)) :
    Nonempty A.GeometricMaps := by
  apply A.geometricMaps
  have he : transport (identityForm L) y⁻¹ =
      (overClosure L.group).innerIso ((geomEquiv L.group).symm y⁻¹) := by
    apply Iso.ext
    rw [transport, Iso.trans_hom]
    exact Category.id_comp _
  rw [he]
  exact h.innerComparison M N

/-- On every test over the geometric adeles the action is ordinary conjugation. -/
theorem test_conj (f : Geom L.group) {U : Over (Spec (CommRingCat.of F))}
    (v : U ⟶ geomAdelicSpec F) (g : U ⟶ L.group.X) :
    (ofClosure (transport (identityForm L) f)).atTest v g =
      (v ≫ diagonal L.group f) * g * (v ≫ diagonal L.group f)⁻¹ := by
  have he : CosetChart.chart (identityForm L) v g = g := by
    apply Over.OverMorphism.ext
    change CosetChart.lift v g ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp, CosetChart.lift_fst]
  rw [transport_atTest, he]

/-- Equivalences over the algebraic closure identify the two geometric subgroups. -/
theorem wide_diagonal_iff {H : GroupScheme (Spec (CommRingCat.of F))}
    (a : overClosure G ≅ overClosure H) (x : WidePoints G) :
    (ofClosure a).wide x ∈ (diagonal H).range ↔ x ∈ (diagonal G).range := by
  rw [ofClosure_wide]
  constructor
  · rintro ⟨g, hg⟩
    have hh := atWide_diagonal_mem a.inv g
    rw [hg, ← atWide_comp, a.hom_inv_id, atWide_id] at hh
    exact hh
  · rintro ⟨g, rfl⟩
    exact atWide_diagonal_mem a.hom g

end Langlands.Stabilization.TwistedElliptic.SpecialComparison
