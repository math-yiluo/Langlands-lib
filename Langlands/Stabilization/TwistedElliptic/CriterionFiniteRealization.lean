import Langlands.Stabilization.TwistedElliptic.CriterionTensorPoints
import Langlands.Stabilization.TwistedElliptic.CriterionAdelicRealization
import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm
import Langlands.Stabilization.Elliptic.FirstObstructionHasse
import Langlands.GroupScheme.GaloisCocycleRefinement

/-! # Rational realization of adelic crossed cocycles at finite level -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme GroupScheme.GaloisCocycle Global GaloisCover

set_option backward.isDefEq.respectTransparency false

section Comparison

variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    (L : IntermediateField k K) [FiniteDimensional k L] [IsGalois k L]
    (A : Type u) [CommRing A] [Algebra k A] (G : GroupScheme (Spec (CommRingCat.of k)))

local notation "b" => Spec.algebraMap k A

omit [FiniteDimensional k L] in
private theorem refine_translate (i : E →ₐ[k] K) (e : L →ₐ[k] E)
    (h : i.comp e = L.val) (σ : K ≃ₐ[k] K) :
    (translate b σ ≫ (Over.pullback b).map (ringTestMap k i)) ≫
      (Over.pullback b).map (ringTestMap k e) =
    (Over.pullback b).map (ringTestMap k L.val) ≫ translate b (σ.restrictNormal L) := by
  rw [Category.assoc, ← Functor.map_comp, ← ringTestMap_comp, h]
  change (Over.pullback b).map (arrow k K σ) ≫ (Over.pullback b).map (coverMap k L K) =
    (Over.pullback b).map (coverMap k L K) ≫ (Over.pullback b).map (arrow k L _)
  rw [← Functor.map_comp, ← Functor.map_comp, arrow_coverMap]

/-- If a tensor cocycle becomes cohomologous to a rational cocycle after
refinement, its inflation over an extension admitting the refinement is
cohomologous to a cocycle with diagonal values. -/
theorem diagonal_of_refinement
    (m : (L ≃ₐ[k] L) → Lie.AffinePoints G (L ⊗[k] A))
    (hm : ∀ σ τ, m (σ * τ) = m σ * TensorGaloisPoint.conjugate k L A G σ (m τ))
    (ξ : Cocycle G (ringTest k E)) (e : L →ₐ[k] E)
    (hc : (ξ.baseChangePullback b).Cohomologous
      ((tensorCocycle A G m hm).refine ((Over.pullback b).map (ringTestMap k e))))
    (i : E →ₐ[k] K) (hi : i.comp e = L.val) :
    ∃ v : Lie.AffinePoints G (K ⊗[k] A), ∀ σ : K ≃ₐ[k] K,
      v * Lie.affineMap G (Elliptic.levelMap L) (m (σ.restrictNormal L)) *
        (TensorGaloisPoint.conjugate k K A G σ v)⁻¹ ∈
          (Lie.affineMap G (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A)).range := by
  obtain ⟨f, hf⟩ := hc
  let x := ringTestMap k i
  let a := (Over.pullback b).map x
  refine ⟨points K A G (a ≫ f), fun σ => ⟨ξ.toFun x (arrow k K σ ≫ x), ?_⟩⟩
  have h := congrArg (points K A G) (hf a (translate b σ ≫ a))
  have ha : a ≫ (Over.pullback b).map (ringTestMap k e) =
      (Over.pullback b).map (ringTestMap k L.val) := by
    rw [show a = (Over.pullback b).map (ringTestMap k i) from rfl, ← Functor.map_comp,
      ← ringTestMap_comp, hi]
  have hd : points K A G ((ξ.baseChangePullback b).toFun a (translate b σ ≫ a)) =
      Lie.affineMap G (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A)
        (ξ.toFun x (arrow k K σ ≫ x)) := by
    rw [← points_baseChange A G ξ x (arrow k K σ ≫ x), Functor.map_comp]
  rw [Cocycle.refine_toFun, ha, refine_translate L A i e hi,
    tensorCocycle_apply, Cocycle.twist, map_mul, map_mul, map_inv, hd, Category.assoc,
    points_translate] at h
  unfold Elliptic.levelMap
  rw [h]
  group

end Comparison

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem extend_embedding (L : IntermediateField F (AlgebraicClosure F))
    {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E] (e : L →ₐ[F] E) :
    ∃ i : E →ₐ[F] AlgebraicClosure F, i.comp e = L.val := by
  let := e.toAlgebra
  let : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  let : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite F L E
  obtain ⟨i, hi⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E) L.val
  exact ⟨i, hi⟩

/-- A finite-level crossed cocycle for a simply connected group becomes
diagonal after changing the base point over the geometric adeles. -/
theorem finite_diagonal (hG : IsSimplyConnected G)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (m : (L ≃ₐ[F] L) → Lie.AffinePoints G (L ⊗[F] Adeles F))
    (hm : ∀ σ τ, m (σ * τ) = m σ * TensorGaloisPoint.conjugate F L (Adeles F) G σ (m τ)) :
    ∃ v : WidePoints G, ∀ σ : Gal F,
      v * Lie.affineMap G (Elliptic.levelMap L) (m (σ.restrictNormal L)) *
        (action G σ v)⁻¹ ∈ (diagonal G).range := by
  obtain ⟨E, _, _, _, e, ξ, hc⟩ :=
    exists_rational_cocycle (L := L) hG (tensorCocycle (Adeles F) G m hm)
  obtain ⟨i, hi⟩ := extend_embedding L e
  exact diagonal_of_refinement L (Adeles F) G m hm ξ e hc i hi

end Langlands.Stabilization.TwistedElliptic.Adelic
