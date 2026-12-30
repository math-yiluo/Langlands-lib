import Langlands.Stabilization.TwistedElliptic.InnerStabilizerLocal
import Langlands.GroupScheme.Rational.GaloisIdealDescent

/-! # Detection of a closed subgroup by the conjugates of one evaluation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.GeometricTransport

open GroupScheme TensorGaloisPoint

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F L K E : Type u} [Field F] [Field L] [Field K] [Algebra F L] [Algebra F K]
  [CommRing E] [Algebra F E] (φ : L ⊗[F] K →ₐ[F] E)

/-- An evaluation of the tensor product with conjugation on its first factor. -/
def conjugateEvaluation (σ : L ≃ₐ[F] L) : L ⊗[F] K →ₐ[F] E :=
  φ.comp (coefficientConjugate F L K σ)

theorem conjugateEvaluation_one : conjugateEvaluation φ 1 = φ := by
  rw [conjugateEvaluation, coefficientConjugate_one, AlgHom.comp_id]

variable [IsGalois F L] [Nontrivial E]

theorem eq_zero_iff_conjugateEvaluation (a : L ⊗[F] K) :
    a = 0 ↔ ∀ σ : L ≃ₐ[F] L, conjugateEvaluation φ σ a = 0 := by
  let J := ⨅ σ : L ≃ₐ[F] L, RingHom.ker (conjugateEvaluation φ σ).toRingHom
  have mem (x : L ⊗[F] K) : x ∈ J ↔ ∀ σ : L ≃ₐ[F] L, conjugateEvaluation φ σ x = 0 := by
    exact Ideal.mem_iInf
  have hs (τ : L ≃ₐ[F] L) (x : L ⊗[F] K) (hx : x ∈ J) :
      coefficientConjugate F L K τ x ∈ J := by
    apply (mem _).mpr
    intro σ
    have h := (mem x).mp hx (σ * τ)
    rw [conjugateEvaluation, coefficientConjugate_mul] at h
    exact h
  have hd := GaloisIdealDescent.map_groundIdeal_eq F L K J hs
  have hJ : J = ⊥ := by
    rcases (GaloisIdealDescent.groundIdeal F L K J).eq_bot_or_top with h | h
    · rw [h, Ideal.map_bot] at hd
      exact hd.symm
    · rw [h, Ideal.map_top] at hd
      have ho : (1 : L ⊗[F] K) ∈ J := by rw [← hd]; exact Submodule.mem_top
      have hz := (mem 1).mp ho 1
      rw [map_one] at hz
      exact (one_ne_zero hz).elim
  rw [← mem, hJ, Ideal.mem_bot]

variable {I H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine I.X.left] [IsAffine H.X.left]

theorem mem_range_iff_conjugateEvaluation (i : I ⟶ H) (hi : IsClosedSubgroup i)
    (w : Lie.AffinePoints H (L ⊗[F] K)) :
    w ∈ (I.affinePointsTarget i (CommAlgCat.of F (L ⊗[F] K))).range ↔
      ∀ σ : L ≃ₐ[F] L, Lie.affineMap H (conjugateEvaluation φ σ) w ∈
        (I.affinePointsTarget i (CommAlgCat.of F E)).range := by
  have : IsClosedImmersion i.hom.hom.left := hi
  refine (mem_range_affinePointsTarget_iff i (CommAlgCat.of F (L ⊗[F] K)) w).trans ?_
  simp only [mem_range_affinePointsTarget_iff, eq_zero_iff_conjugateEvaluation φ]
  have he (σ : L ≃ₐ[F] L) (a : Γ(H.X.left, ⊤)) :=
    H.affinePointEvaluation_map (CommAlgCat.ofHom (conjugateEvaluation φ σ)) w a
  exact ⟨fun h σ a ha => (he σ a).trans (h a ha σ),
    fun h a ha σ => (he σ a).symm.trans (h σ a ha)⟩

theorem mem_range_iff_of_conjugateEvaluation (i : I ⟶ H) (hi : IsClosedSubgroup i)
    (w : Lie.AffinePoints H (L ⊗[F] K))
    (hinv : ∀ σ : L ≃ₐ[F] L, Lie.affineMap H φ w ∈
        (I.affinePointsTarget i (CommAlgCat.of F E)).range →
      Lie.affineMap H (conjugateEvaluation φ σ) w ∈
        (I.affinePointsTarget i (CommAlgCat.of F E)).range) :
    w ∈ (I.affinePointsTarget i (CommAlgCat.of F (L ⊗[F] K))).range ↔
      Lie.affineMap H φ w ∈ (I.affinePointsTarget i (CommAlgCat.of F E)).range := by
  rw [mem_range_iff_conjugateEvaluation φ i hi]
  refine ⟨fun h => ?_, fun h σ => hinv σ h⟩
  simpa only [conjugateEvaluation_one] using h 1

end Langlands.Stabilization.TwistedElliptic.GeometricTransport
