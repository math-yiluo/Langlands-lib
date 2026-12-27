import Langlands.Stabilization.TwistedElliptic.SpecialSpaceInputs
import Langlands.Stabilization.TwistedElliptic.CriterionOriginal

/-! # Twisted conjugation on a connected enlargement -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
  {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R)

/-- Twisted conjugation by the enlargement preserves the original subgroup
on arbitrary test schemes. -/
theorem Enlargement.twistedConjugate_mem_range {U : Over (Spec (CommRingCat.of F))}
    (x : U ⟶ P.H.X) (y : U ⟶ L.group.X) :
    x⁻¹ * (y ≫ P.j.hom.hom) * (x ≫ P.twist.hom.hom.hom) ∈
      (SubgroupFunctor.range P.j).carrier U := by
  obtain ⟨V, a, z, g, hf, hs, hl, ha⟩ := P.local_factors x
  have : Mono P.j.hom.hom := P.closedJ.mono_overHom
  apply SubgroupFunctor.mem_range_of_comp_mem_range P.j a
  refine SubgroupFunctor.mem_range.mpr ⟨g⁻¹ * (a ≫ y) * (g ≫ L.twist.hom.hom.hom), ?_⟩
  have hz : z ≫ P.z.hom.hom ∈ (center P.H).carrier V := P.central _ ⟨z, rfl⟩
  have hc := (commute_of_mem_center hz ((a ≫ y) ≫ P.j.hom.hom)).eq
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc a x,
    ha, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, MonObj.mul_comp,
    Category.assoc z, ← Grp.comp_hom_hom, P.onCenter,
    Category.assoc g P.j.hom.hom, ← Grp.comp_hom_hom, P.onGroup, Grp.comp_hom_hom,
    ← Category.assoc g, ← Category.assoc a y, mul_inv_rev]
  simp only [mul_assoc]
  rw [← mul_assoc ((a ≫ y) ≫ P.j.hom.hom), ← hc, mul_assoc, inv_mul_cancel_left]

/-- The enlarged stable subgroup fixes the special point, and the whole
enlargement acts on the quasi-split group by twisted conjugation. -/
theorem enlargementTwistedConjugation : EnlargementTwistedConjugationStatement.{u} := by
  intro F _ _ L q M R P
  constructor
  · intro c
    rw [mul_assoc, ← P.stable_mul_constant, inv_mul_cancel_left]
  · intro x
    exact P.twistedConjugate_mem_range x (diagonal L.group q)

end Langlands.Stabilization.TwistedElliptic
