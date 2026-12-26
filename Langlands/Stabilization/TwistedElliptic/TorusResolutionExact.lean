import Langlands.Stabilization.TwistedElliptic.TorusResolution
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof

/-! # Geometric exactness of every torus resolution -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

namespace TorusResolution

variable {F : Type u} [Field F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

/-- Every resolution is exact on points over algebraically closed extensions. -/
theorem geometricExact : R.GeometricExact := by
  intro K _ _ _
  obtain ⟨hflat, hsurj, hlfp, hker⟩ := R.quotient
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have : Surjective R.v.hom.hom.left := hsurj
    have : LocallyOfFinitePresentation R.v.hom.hom.left := hlfp
    obtain ⟨w₀, hw₀⟩ := exists_lift_of_surjective (K := K) R.v.hom.hom.left y.left
    let w₁ : ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K))).left ⟶
        R.T.toGrp.X.left := w₀
    have hw₁ : w₁ ≫ R.v.hom.hom.left = y.left := hw₀
    refine ⟨Over.homMk w₁ ?_, Over.OverMorphism.ext hw₁⟩
    rw [← Over.w R.v.hom.hom, reassoc_of% hw₁]
    exact Over.w y
  · rw [← mem_range_kernelι_iff, hker]
    rfl

end TorusResolution

end Langlands.Stabilization.TwistedElliptic
