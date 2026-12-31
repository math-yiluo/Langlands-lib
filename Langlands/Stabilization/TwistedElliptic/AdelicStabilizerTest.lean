import Langlands.Stabilization.TwistedElliptic.InnerLocalTest
import Langlands.Stabilization.TwistedElliptic.AdelicStabilizerSlice

/-! # Testing a geometric adelic coset over an extension of a completion -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.AdelicPair

open GroupScheme Global Adelic GeometricTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}
  (P : AdelicPair R) (x : P.Rep) (p : Place F)

local notation "K" => AlgebraicClosure F
local notation "V" => placeCompletion F p

variable (E : Type u) [Field E] [Algebra F E]
  [Algebra (AlgebraicClosure F) E] [IsScalarTower F (AlgebraicClosure F) E]
  [Algebra (placeCompletion F p) E] [IsScalarTower F (placeCompletion F p) E]

/-- The conjugate of the original subgroup over the chosen common extension. -/
def geometricStab : Subgroup (Lie.AffinePoints P.H E) :=
  let z := Lie.affineMap P.H ((localTest p E).restrictScalars F) x.val
  (P.A.affinePointsTarget P.a (CommAlgCat.of F E)).range.comap (MulAut.conj z).toMonoidHom

/-- Replacing the evaluation of the representative by a global Galois conjugate
does not affect membership in the test subgroup. -/
theorem mem_geometricStab_iff (σ : Gal F) (g : Lie.AffinePoints P.H E) :
    let z := Lie.affineMap P.H ((localTest p E).restrictScalars F) (action P.H σ x.val)
    g ∈ P.geometricStab x p E ↔ z * g * z⁻¹ ∈
      (P.A.affinePointsTarget P.a (CommAlgCat.of F E)).range := by
  let φ := (localTest p E).restrictScalars F
  let z := Lie.affineMap P.H φ (action P.H σ x.val)
  let y := Lie.affineMap P.H φ x.val
  let A := (P.A.affinePointsTarget P.a (CommAlgCat.of F E)).range
  have h : y * z⁻¹ ∈ A := by
    obtain ⟨a, ha⟩ := x.property σ
    change Lie.affineMap P.H φ x.val * (Lie.affineMap P.H φ (action P.H σ x.val))⁻¹ ∈ A
    rw [← map_inv, ← map_mul, ← ha]
    refine ⟨Lie.affineMap P.A φ a, ?_⟩
    simp only [wideMap, affinePointsTarget_apply, Lie.affineMap_apply, Category.assoc]
  change y * g * y⁻¹ ∈ A ↔ z * g * z⁻¹ ∈ A
  rw [show y * g * y⁻¹ = (y * z⁻¹) * (z * g * z⁻¹) * (y * z⁻¹)⁻¹ by group,
    Subgroup.mul_mem_cancel_right _ (inv_mem h), Subgroup.mul_mem_cancel_left _ h]

theorem geometricStab_stable (τ : E ≃ₐ[V] E) {g : Lie.AffinePoints P.H E}
    (hg : g ∈ P.geometricStab x p E) :
    Lie.affineMap P.H (τ.restrictScalars F).toAlgHom g ∈ P.geometricStab x p E := by
  let z := Lie.affineMap P.H ((localTest p E).restrictScalars F) x.val
  let u := (τ.restrictScalars F).toAlgHom
  have he : Lie.affineMap P.H u z = Lie.affineMap P.H ((localTest p E).restrictScalars F)
      (action P.H ((τ.restrictScalars F).restrictNormal K) x.val) := by
    unfold z u
    rw [← Lie.affineMap_comp, localTest_galois, Lie.affineMap_comp]
    rfl
  apply (P.mem_geometricStab_iff x p E ((τ.restrictScalars F).restrictNormal K) _).mpr
  rw [← he, ← map_mul, ← map_inv, ← map_mul]
  change z * g * z⁻¹ ∈ (P.A.affinePointsTarget P.a (CommAlgCat.of F E)).range at hg
  obtain ⟨a, ha⟩ := hg
  rw [← ha]
  refine ⟨Lie.affineMap P.A u a, ?_⟩
  simp only [affinePointsTarget_apply, Lie.affineMap_apply, Category.assoc]

/-- The tensor membership test is equivalent to its evaluation in a single
common field containing the completion and the algebraic closure. -/
theorem mem_stabAt_iff_geometric (g : PlaceGroupPoints F P.H p) :
    g ∈ P.stabAt x p ↔ Lie.affineMap P.H (IsScalarTower.toAlgHom F V E) g ∈
      P.geometricStab x p E := by
  let := (placeCompletion.isField F p).toField
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.A.X.left := isAffine_of_isAffineHom P.A.X.hom
  let z := Lie.affineMap P.H ((specialize p).restrictScalars F) x.val
  let w := Lie.affineMap P.H (Algebra.TensorProduct.includeRight : V →ₐ[F] K ⊗[F] V) g
  let φ := (localEvaluation p E).restrictScalars F
  change z * w * z⁻¹ ∈ (P.A.affinePointsTarget P.a (CommAlgCat.of F (K ⊗[F] V))).range ↔ _
  rw [mem_range_iff_conjugateEvaluation φ P.a P.closedA]
  have key (σ : Gal F) : Lie.affineMap P.H (conjugateEvaluation φ σ) (z * w * z⁻¹) ∈
      (P.A.affinePointsTarget P.a (CommAlgCat.of F E)).range ↔
        Lie.affineMap P.H (IsScalarTower.toAlgHom F V E) g ∈ P.geometricStab x p E := by
    have hu : (conjugateEvaluation φ σ).comp ((specialize p).restrictScalars F) =
        ((localTest p E).restrictScalars F).comp (sigma σ) := by
      have hh := TensorGaloisPoint.tensorMap_coefficientConjugate F K (adeleProjection F p) σ
      exact congrArg (fun f => φ.comp f) hh.symm
    have hw : Lie.affineMap P.H (conjugateEvaluation φ σ) w =
        Lie.affineMap P.H (IsScalarTower.toAlgHom F V E) g := by
      have hh : (conjugateEvaluation φ σ).comp Algebra.TensorProduct.includeRight =
          IsScalarTower.toAlgHom F V E := by
        apply AlgHom.ext
        intro t
        change φ ((σ 1) ⊗ₜ[F] t) = _
        rw [map_one]
        exact DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeRight
          (Algebra.ofId K E) (IsScalarTower.toAlgHom F V E) (fun _ _ => Commute.all _ _)) t
      unfold w
      rw [← Lie.affineMap_comp, hh]
    have hz : Lie.affineMap P.H (conjugateEvaluation φ σ) z =
        Lie.affineMap P.H ((localTest p E).restrictScalars F) (action P.H σ x.val) := by
      unfold z
      rw [← Lie.affineMap_comp, hu, Lie.affineMap_comp]
      rfl
    rw [map_mul, map_mul, map_inv, hz, hw]
    exact (P.mem_geometricStab_iff x p E σ _).symm
  exact ⟨fun h => (key 1).mp (h 1), fun h σ => (key σ).mpr h⟩

end Langlands.Stabilization.TwistedElliptic.AdelicPair
