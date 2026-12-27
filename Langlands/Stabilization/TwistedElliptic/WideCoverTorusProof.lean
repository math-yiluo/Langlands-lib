import Langlands.Stabilization.TwistedElliptic.GeometricAdeleTorusCoset
import Langlands.Stabilization.TwistedElliptic.WideCoverTorusReduction

/-! # Factorization into a derived cover and a maximal torus over the geometric adeles -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The coset of factorizations is under a torus, so it has a geometric adelic point. -/
theorem wideCoverTorus : WideCoverTorusStatement.{u} := by
  intro F _ _ H D C T d π t hc hT x
  have hA := derivedCoverMaximalTorusPreimage F H D C T d π t hc hT
  obtain ⟨k, s, e⟩ := GeomAdelicCoset.nonempty_of_isTorus hA
    (isClosedSubgroup_subgroupIntersectionFst (π ≫ d) hT.2.1) (coverTorusCoset d π t hc hT x)
  change s ≫ t.hom.hom = (k ≫ (π ≫ d).hom.hom) * (𝟙 _ ≫ x) at e
  refine ⟨k⁻¹, s, ?_⟩
  change x = (k⁻¹ ≫ (π ≫ d).hom.hom) * (s ≫ t.hom.hom)
  rw [e, Category.id_comp, GrpObj.inv_comp, inv_mul_cancel_left]

end Langlands.Stabilization.TwistedElliptic
