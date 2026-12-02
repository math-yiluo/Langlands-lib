import Langlands.TraceFormula.TwoPlaceGlobalIdentity
import Langlands.Global.AdelicCanonicalL2Smoothing

/-!
# A summand of `L²([G])` containing the local components of an irreducible subspace

Let `P` be a nonzero irreducible closed invariant subspace of a Hilbert space with a unitary
representation, and `W i` a family of closed invariant subspaces forming a Hilbert sum. Then the
orthogonal projection onto one of the `W i` is injective on `P`. For the canonical `L²([G])` of
a reductive group over a number field, a local representation embedded in `P` therefore embeds
in that summand, and the summand's factorization data identify it with the local component. See
the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula

section Abstract

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ContinuousLinearMap (adjoint) in
/-- In a Hilbert sum, a nonzero vector has a nonzero orthogonal projection onto some summand. -/
theorem exists_starProjection_ne_zero_of_isHilbertSum {I : Type} (W : I → Submodule ℂ E)
    [∀ i, CompleteSpace (W i)]
    (hW : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ)) {x : E} (hx : x ≠ 0) :
    ∃ i, (W i).starProjection x ≠ 0 := by
  classical
  by_contra! h
  let e := hW.linearIsometryEquiv
  have hz : e x = 0 := by
    apply lp.ext
    funext i
    change e x i = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hcoord := e.symm.inner_map_map (lp.single 2 i (e x i)) (e x)
    change inner ℂ (hW.linearIsometryEquiv.symm (lp.single 2 i (e x i))) (e.symm (e x)) = _
      at hcoord
    rw [hW.linearIsometryEquiv_symm_apply_single, e.symm_apply_apply, lp.inner_single_left]
      at hcoord
    rw [← hcoord]
    change inner ℂ ((W i).subtypeL (e x i)) x = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, (W i).adjoint_subtypeL]
    have h0 : (W i).orthogonalProjectionOnto x = 0 := by
      apply Subtype.ext
      exact h i
    rw [h0, inner_zero_right]
  exact hx (e.injective (hz.trans e.map_zero.symm))

end Abstract

section Canonical

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

/-- **A summand meeting an irreducible subspace injectively.** Let `W i` be closed invariant
subspaces of the canonical `L²([G])` forming a Hilbert sum and `P` a nonzero irreducible closed
invariant subspace. Then for some `i` the orthogonal projection onto `W i` is injective on `P`. -/
theorem exists_summand_starProjection_injective {I : Type}
    (W : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    [∀ i, CompleteSpace (W i)]
    (hW : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ))
    (hWinv : ∀ i g x, x ∈ W i →
      RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈ W i)
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) (hP0 : P ≠ ⊥)
    (hPc : IsClosed (P : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))))
    (hPinv : ∀ g x, x ∈ P →
      RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈ P)
    (hPirr : ∀ Q : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)), Q ≤ P →
      IsClosed (Q : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) →
      (∀ g x, x ∈ Q →
        RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈
          Q) → Q = ⊥ ∨ Q = P) :
    ∃ i, ∀ x ∈ P, (W i).starProjection x = 0 → x = 0 := by
  obtain ⟨x, hxP, hx0⟩ := (Submodule.ne_bot_iff P).mp hP0
  obtain ⟨i, hi⟩ := exists_starProjection_ne_zero_of_isHilbertSum W hW hx0
  refine ⟨i, ?_⟩
  let K : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) :=
    P ⊓ LinearMap.ker ((W i).starProjection :
      Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G) →L[ℂ] _).toLinearMap
  have hKc : IsClosed (K : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) :=
    hPc.inter (W i).starProjection.isClosed_ker
  have hKinv : ∀ g y, y ∈ K →
      RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG g y ∈ K := by
    rintro g y ⟨hyP, hy⟩
    refine ⟨hPinv g y hyP, ?_⟩
    change (W i).starProjection _ = 0
    rw [RestrictionSplitCentre.starProjection_canonicalL2RightAction hG (W i)
      (fun g x hx => hWinv i g x hx) g y]
    change _ = (0 : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) at hy
    rw [show (W i).starProjection y = 0 from hy, map_zero]
  rcases hPirr K inf_le_left hKc hKinv with hK | hK
  · intro y hyP hy
    have hyK : y ∈ K := ⟨hyP, hy⟩
    rw [hK] at hyK
    exact hyK
  · exfalso
    have hxK : x ∈ K := hK ▸ hxP
    exact hi hxK.2

/-- The projection onto a summand of a local intertwiner into an invariant subspace on which
the projection is injective is again a nonzero local intertwiner. -/
theorem starProjection_comp_intertwiner {I : Type}
    (W : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    [∀ i, CompleteSpace (W i)]
    (hWinv : ∀ i g x, x ∈ W i →
      RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈ W i)
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) (i : I)
    (hinj : ∀ x ∈ P, (W i).starProjection x = 0 → x = 0)
    {H : Type} [Group H] (emb : H →* AdelicGroupPoints F G)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (j : V →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) (hj0 : j ≠ 0)
    (hjP : LinearMap.range j ≤ P)
    (hj : ∀ g x, j (ρ g x) =
      RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG (emb g)
        (j x)) :
    ((W i).starProjection.toLinearMap ∘ₗ j) ≠ 0 ∧
      LinearMap.range ((W i).starProjection.toLinearMap ∘ₗ j) ≤ W i ∧
      ∀ g x, ((W i).starProjection.toLinearMap ∘ₗ j) (ρ g x) =
        RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG (emb g)
          (((W i).starProjection.toLinearMap ∘ₗ j) x) := by
  refine ⟨fun h0 => hj0 ?_, ?_, fun g x => ?_⟩
  · exact LinearMap.ext fun x => hinj (j x) (hjP ⟨x, rfl⟩) (LinearMap.congr_fun h0 x)
  · rintro _ ⟨x, rfl⟩
    exact (W i).starProjection_apply_mem _
  · change (W i).starProjection (j (ρ g x)) = _
    rw [hj, RestrictionSplitCentre.starProjection_canonicalL2RightAction hG (W i)
      (fun g x hx => hWinv i g x hx)]
    rfl

end Canonical

end Langlands.TraceFormula
