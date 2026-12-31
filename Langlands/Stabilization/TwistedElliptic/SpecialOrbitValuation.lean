import Langlands.Stabilization.TwistedElliptic.InnerOutsideComparison
import Langlands.GroupScheme.Lie.AffineCoordinates
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Integrality of coordinates on the adelic image of a compact set -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.SpecialOrbit

open GroupScheme Global Adelic GeometricTransport

universe u

variable {F : Type u} [Field F] [NumberField F]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "K" => AlgebraicClosure F

/-- Each tensor has only finitely many scalar coefficients and finitely many
continuous adelic coefficients, the latter bounded on the given compact set. -/
theorem tensor_bound {X : Type u} [TopologicalSpace X] {Ω : Set X} (hΩ : IsCompact Ω)
    (t : K ⊗[F] C(X, 𝔸[F])) :
    ∃ (C : Set 𝔸[F]) (J : Set K), IsCompact C ∧ J.Finite ∧
      ∀ (E : Type u) [Field E] [Algebra F E] (e : GeomAdeles F →ₐ[F] E)
        (V : ValuationSubring E), (∀ a ∈ C, e (1 ⊗ₜ[F] a) ∈ V) →
        (∀ k ∈ J, e (k ⊗ₜ[F] 1) ∈ V) → ∀ δ ∈ Ω,
        e (Algebra.TensorProduct.map (AlgHom.id K K) (ContinuousMap.evalAlgHom F _ δ) t) ∈ V := by
  induction t using TensorProduct.inductionOn with
  | tmul k a =>
    refine ⟨a '' Ω, {k}, hΩ.image a.continuous, Set.finite_singleton _, ?_⟩
    intro E _ _ e V h₁ h₂ δ hδ
    have h := V.mul_mem _ _ (h₂ k (Set.mem_singleton _)) (h₁ (a δ) ⟨δ, hδ, rfl⟩)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
    exact h
  | add s t hs ht =>
    obtain ⟨C, J, hC, hJ, hs⟩ := hs
    obtain ⟨C', J', hC', hJ', ht⟩ := ht
    refine ⟨C ∪ C', J ∪ J', hC.union hC', hJ.union hJ', ?_⟩
    intro E _ _ e V h₁ h₂ δ hδ
    rw [map_add, map_add]
    exact V.add_mem _ _
      (hs E e V (fun a ha => h₁ a (.inl ha)) (fun k hk => h₂ k (.inl hk)) δ hδ)
      (ht E e V (fun a ha => h₁ a (.inr ha)) (fun k hk => h₂ k (.inr hk)) δ hδ)

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {Ω : Set (AdelicGroupPoints F G)}

/-- Pull back the chart map along the universal adelic point. -/
theorem chart_tensor [IsAffine G.X.left] (D : TwistedInnerForm θ L) :
    ∃ p : Lie.AffinePoints L.group (K ⊗[F] C(AdelicGroupPoints F G, 𝔸[F])),
      ∀ δ : AdelicGroupPoints F G, Lie.affineMap L.group
        ((Algebra.TensorProduct.map (AlgHom.id K K)
          (ContinuousMap.evalAlgHom F _ δ)).restrictScalars F) p = D.phiAdelic δ := by
  let T := C(AdelicGroupPoints F G, 𝔸[F])
  let x : Lie.AffinePoints G (K ⊗[F] T) :=
    Lie.affineMap G Algebra.TensorProduct.includeRight (universalPoint G)
  let o : Lie.AffinePoints L.group (K ⊗[F] T) :=
    Lie.affineMap L.group Algebra.TensorProduct.includeLeft D.origin
  refine ⟨transport D.groupIso (K ⊗[F] T) x * o, ?_⟩
  intro δ
  let f : K ⊗[F] T →ₐ[K] GeomAdeles F :=
    Algebra.TensorProduct.map (AlgHom.id K K) (ContinuousMap.evalAlgHom F 𝔸[F] δ)
  have he : (f.restrictScalars F).comp (Algebra.TensorProduct.includeRight : T →ₐ[F] _) =
      Algebra.TensorProduct.includeRight.comp (ContinuousMap.evalAlgHom F _ δ) := by
    ext t
    rfl
  have ho : (f.restrictScalars F).comp (Algebra.TensorProduct.includeLeft : K →ₐ[F] _) =
      (Algebra.TensorProduct.includeLeft : K →ₐ[F] GeomAdeles F) := by
    ext k
    change (k ⊗ₜ[F] ContinuousMap.evalAlgHom F 𝔸[F] δ 1) = _
    rw [map_one]; rfl
  rw [map_mul, ← transport_natural, show Lie.affineMap G (f.restrictScalars F) x = extend G δ by
    unfold x
    rw [← Lie.affineMap_comp, he, Lie.affineMap_comp,
      universalPoint_specialize]; rfl]
  unfold o
  rw [← Lie.affineMap_comp, ho]; rfl

/-- One compact set of adeles and one finite set of scalars suffice for all
the selected chart coordinates, uniformly on the original compact set. -/
theorem coordinate_bound [IsAffine G.X.left] (D : TwistedInnerForm θ L) (hΩ : IsCompact Ω)
    [IsAffineHom L.group.X.hom] (S : Set (Lie.coordinateAlgebra L.group)) (hS : S.Finite) :
    ∃ (C : Set 𝔸[F]) (J : Set K), IsCompact C ∧ J.Finite ∧
      ∀ (E : Type u) [Field E] [Algebra F E] (e : GeomAdeles F →ₐ[F] E)
        (V : ValuationSubring E), (∀ a ∈ C, e (1 ⊗ₜ[F] a) ∈ V) →
        (∀ k ∈ J, e (k ⊗ₜ[F] 1) ∈ V) → ∀ δ ∈ Ω, ∀ s ∈ S,
        Lie.pointCoordinates L.group (Lie.affineMap L.group e (D.phiAdelic δ)) s ∈ V := by
  obtain ⟨p, hp⟩ := chart_tensor D
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨∅, ∅, isCompact_empty, Set.finite_empty, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨C, J, hC, hJ, h⟩ := ih
    obtain ⟨C', J', hC', hJ', h'⟩ := tensor_bound hΩ (Lie.pointCoordinates L.group p a)
    refine ⟨C ∪ C', J ∪ J', hC.union hC', hJ.union hJ', ?_⟩
    intro E _ _ e V h₁ h₂ δ hδ s hs
    rcases Set.mem_insert_iff.mp hs with rfl | hs
    · rw [← hp, Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality]
      exact h' E e V (fun b hb => h₁ b (.inr hb)) (fun k hk => h₂ k (.inr hk)) δ hδ
    · exact h E e V (fun b hb => h₁ b (.inl hb)) (fun k hk => h₂ k (.inl hk)) δ hδ s hs

end Langlands.Stabilization.TwistedElliptic.SpecialOrbit
