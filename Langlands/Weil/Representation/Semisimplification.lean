/-
The proof of `charpoly_eq_charpoly_restrict_mul_charpoly_mapQ` adapts the proof of
`LinearMap.det_eq_det_mul_det` in `Mathlib/LinearAlgebra/Determinant.lean` of Mathlib
(https://github.com/leanprover-community/mathlib4), commit
56a005855ea17e0b0958f73ec801ae140b0a1679. The upstream proof is credited to Johannes Hölzl,
Patrick Massot, Casper Putz and Anne Baanen. Its copyright and license notice reads:

  Copyright (c) 2019 Johannes Hölzl. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.

The Apache License, Version 2.0, is retained at `licenses/Mathlib/LICENSE`.
Modified in Langlands-lib, 3 December 2026: reuse the block upper triangular matrix of an
endomorphism preserving a submodule, in the basis combining a basis of the submodule with lifts
of a basis of the quotient, to factor the characteristic polynomial instead of the determinant.
-/
import Langlands.Weil.Representation.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Semisimplification of continuous finite-dimensional representations

Let `G` be a monoid with a topology and `L` a field with a topology. A finite-dimensional
representation of `G` over `L` is continuous when the action map is continuous for the module
topology on the endomorphisms over `L`. Every such representation `A` has a continuous semisimple
representation `B` on a carrier in the same universe, of the same dimension, with the same
characteristic polynomial at every element, and on which every element acting trivially on `A`
acts trivially: `exists_semisimplification`. The representation `B` is the direct sum of the
Jordan–Hölder factors of `A`, built by induction on the dimension from an invariant subspace and
its quotient.

The characteristic polynomial of an endomorphism preserving a submodule is the product of those
of its restriction and of its action on the quotient,
`charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`; the block triangular matrix is the one of
Mathlib's `LinearMap.det_eq_det_mul_det`.
-/

noncomputable section

universe uL uG uV

open scoped MonoidAlgebra

namespace Langlands.FiniteRepresentation

section Charpoly

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V] (W : Submodule R V) [Module.Free R W] [Module.Finite R W]
  [Module.Free R (V ⧸ W)]

open Module.Basis in
/-- The characteristic polynomial of an endomorphism `e` preserving a submodule `W` is the
product of the characteristic polynomials of the restriction of `e` to `W` and of the map
induced by `e` on `V ⧸ W`, when `W` and `V ⧸ W` are free of finite rank. -/
theorem charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (e : V →ₗ[R] V)
    (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  classical
  let m := Module.Free.ChooseBasisIndex R W
  let bW : Module.Basis m R W := Module.Free.chooseBasis R W
  let n := Module.Free.ChooseBasisIndex R (V ⧸ W)
  let bQ : Module.Basis n R (V ⧸ W) := Module.Free.chooseBasis R (V ⧸ W)
  let b := sumQuot bW bQ
  let A : Matrix m m R := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix m n R := Matrix.of fun i l ↦
    ((sumQuot bW bQ).repr (e ((sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n R := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  have hblock : LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D := by
    ext u v
    cases u with
    | inl i =>
      cases v with
      | inl k =>
        simp only [b, sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
        apply sumQuot_repr_inl_of_mem
      | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
    | inr j =>
      cases v with
      | inl k =>
        suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact he (Submodule.coe_mem (bW k))
      | inr l =>
        simp only [LinearMap.toMatrix_apply, sumQuot_repr_inr,
          Matrix.fromBlocks_apply₂₂, b, D]
        rw [← sumQuot_inr bW bQ l, W.mapQ_apply]
        simp
  rw [← LinearMap.charpoly_toMatrix e b, hblock, Matrix.charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]

end Charpoly

section Semisimple

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A representation all of whose subrepresentations are `⊥` or `⊤` is semisimple. This covers
the zero representation and the irreducible ones. -/
theorem isSemisimpleRepresentation_of_forall {ρ : Representation k G V}
    (h : ∀ S : Subrepresentation ρ, S ≠ ⊥ → S = ⊤) :
    Representation.IsSemisimpleRepresentation ρ := by
  refine ⟨fun S => ?_⟩
  by_cases hS : S = ⊥
  · exact ⟨⊤, by rw [hS]; exact isCompl_bot_top⟩
  · exact ⟨⊥, by rw [h S hS]; exact isCompl_top_bot⟩

/-- The direct sum of two semisimple representations is semisimple. -/
theorem isSemisimpleRepresentation_prod {ρ : Representation k G V} {σ : Representation k G W}
    (hρ : Representation.IsSemisimpleRepresentation ρ)
    (hσ : Representation.IsSemisimpleRepresentation σ) :
    Representation.IsSemisimpleRepresentation (ρ.prod σ) := by
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hρ hσ ⊢
  let F₁ := Representation.IntertwiningMap.equivLinearMapAsModule ρ (ρ.prod σ)
    (Representation.IntertwiningMap.inl k ρ σ)
  let F₂ := Representation.IntertwiningMap.equivLinearMapAsModule σ (ρ.prod σ)
    (Representation.IntertwiningMap.inr k ρ σ)
  have htop : LinearMap.range F₁ ⊔ LinearMap.range F₂ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine Submodule.mem_sup.mpr ⟨F₁ (show V × W from x).1, LinearMap.mem_range_self _ _,
      F₂ (show V × W from x).2, LinearMap.mem_range_self _ _, ?_⟩
    change ((x.1, 0) : V × W) + (0, x.2) = x
    exact Prod.ext (add_zero _) (zero_add _)
  have h := IsSemisimpleModule.sup (IsSemisimpleModule.range F₁) (IsSemisimpleModule.range F₂)
  rw [htop] at h
  exact Submodule.topEquiv.isSemisimpleModule_iff.mp h

end Semisimple

section Continuity

variable {L : Type uL} [Field L] [TopologicalSpace L] {G : Type uG} [TopologicalSpace G]

/-- If `g ↦ ρ g` is continuous for the module topology on endomorphisms, so is
`g ↦ p ∘ ρ g ∘ i` for fixed linear maps `i` and `p`, since `T ↦ p ∘ T ∘ i` is linear. -/
theorem continuous_comp_comp {V X Y : Type*} [AddCommGroup V] [Module L V] [AddCommGroup X]
    [Module L X] [AddCommGroup Y] [Module L Y] {ρ : G → Module.End L V}
    (hρ : @Continuous G (Module.End L V) _ (moduleTopology L (Module.End L V)) ρ)
    (i : X →ₗ[L] V) (p : V →ₗ[L] Y) :
    @Continuous G (X →ₗ[L] Y) _ (moduleTopology L (X →ₗ[L] Y)) (fun g => p ∘ₗ ρ g ∘ₗ i) := by
  let : TopologicalSpace (Module.End L V) := moduleTopology L _
  let : TopologicalSpace (X →ₗ[L] Y) := moduleTopology L _
  have : IsModuleTopology L (Module.End L V) := ⟨rfl⟩
  have : IsModuleTopology L (X →ₗ[L] Y) := ⟨rfl⟩
  have : ContinuousAdd (X →ₗ[L] Y) := IsModuleTopology.toContinuousAdd L _
  let F : Module.End L V →ₗ[L] (X →ₗ[L] Y) :=
    { toFun := fun T => p ∘ₗ T ∘ₗ i
      map_add' := fun S T => by ext; simp
      map_smul' := fun c T => by ext; simp }
  exact (IsModuleTopology.continuous_of_linearMap F).comp hρ

end Continuity

section Main

variable {L : Type uL} [Field L] [TopologicalSpace L] {G : Type uG} [Monoid G]
  [TopologicalSpace G]

/-- **Semisimplification.** Every finite-dimensional representation `A` of a monoid `G` with a
topology over a field `L` with a topology, continuous for the module topology on the
endomorphisms, has a continuous semisimple representation `B`, on a carrier in the same universe,
of the same dimension, with the same characteristic polynomial at every element, and on which
every element acting trivially on `A` acts trivially. -/
theorem exists_semisimplification (A : FiniteRepresentation.{uL, uG, uV} L G)
    (hA : @Continuous G (Module.End L A) _ (moduleTopology L (Module.End L A)) A.representation) :
    ∃ B : FiniteRepresentation.{uL, uG, uV} L G,
      @Continuous G (Module.End L B) _ (moduleTopology L (Module.End L B)) B.representation ∧
      Representation.IsSemisimpleRepresentation B.representation ∧ B.rank = A.rank ∧
      (∀ g, (B.representation g).charpoly = (A.representation g).charpoly) ∧
      ∀ g, A.representation g = 1 → B.representation g = 1 := by
  obtain ⟨n, hn⟩ : ∃ n, A.rank = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  by_cases hS : ∃ S : Subrepresentation A.representation, S ≠ ⊥ ∧ S ≠ ⊤
  swap
  · push Not at hS
    exact ⟨A, hA, isSemisimpleRepresentation_of_forall hS, rfl, fun _ => rfl, fun _ h => h⟩
  obtain ⟨S, hbot, htop⟩ := hS
  have hS0 : S.toSubmodule ≠ ⊥ := fun h => hbot (Subrepresentation.toSubmodule_injective h)
  have hS1 : S.toSubmodule ≠ ⊤ := fun h => htop (Subrepresentation.toSubmodule_injective h)
  -- the subrepresentation and the quotient
  let W : FiniteRepresentation.{uL, uG, uV} L G := of S.toRepresentation
  let Q : FiniteRepresentation.{uL, uG, uV} L G := of S.quotient
  have hsum : Module.finrank L (A ⧸ S.toSubmodule) + Module.finrank L S.toSubmodule = A.rank :=
    Submodule.finrank_quotient_add_finrank S.toSubmodule
  have hpos : 1 ≤ Module.finrank L S.toSubmodule := Submodule.one_le_finrank_iff.mpr hS0
  have hlt : Module.finrank L S.toSubmodule < A.rank := Submodule.finrank_lt hS1
  have hWrank : W.rank = Module.finrank L S.toSubmodule := rfl
  have hQrank : Q.rank = Module.finrank L (A ⧸ S.toSubmodule) := rfl
  -- continuity of the subrepresentation and of the quotient
  have hWc : @Continuous G (Module.End L W) _ (moduleTopology L (Module.End L W))
      W.representation := by
    obtain ⟨p, hp⟩ := S.toSubmodule.subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
    have hW : W.representation = fun g => p ∘ₗ A.representation g ∘ₗ S.toSubmodule.subtype := by
      funext g
      apply LinearMap.ext
      intro v
      change W.representation g v = p (S.toSubmodule.subtype (W.representation g v))
      exact (LinearMap.congr_fun hp (W.representation g v)).symm
    rw [hW]
    exact continuous_comp_comp hA _ _
  have hQc : @Continuous G (Module.End L Q) _ (moduleTopology L (Module.End L Q))
      Q.representation := by
    obtain ⟨s, hs⟩ := S.toSubmodule.mkQ.exists_rightInverse_of_surjective
      (Submodule.range_mkQ _)
    have hQ : Q.representation = fun g => S.toSubmodule.mkQ ∘ₗ A.representation g ∘ₗ s := by
      funext g
      apply LinearMap.ext
      intro q
      change Q.representation g q = Q.representation g (S.toSubmodule.mkQ (s q))
      rw [show S.toSubmodule.mkQ (s q) = q from LinearMap.congr_fun hs q]
    rw [hQ]
    exact continuous_comp_comp hA _ _
  -- semisimplifications of the two pieces
  obtain ⟨BW, hBWc, hBWs, hBWr, hBWchar, hBWtriv⟩ :=
    ih _ (hWrank ▸ hn ▸ by omega) W hWc rfl
  obtain ⟨BQ, hBQc, hBQs, hBQr, hBQchar, hBQtriv⟩ :=
    ih _ (hQrank ▸ hn ▸ by omega) Q hQc rfl
  let B : FiniteRepresentation.{uL, uG, uV} L G := of (BW.representation.prod BQ.representation)
  refine ⟨B, ?_, isSemisimpleRepresentation_prod hBWs hBQs, ?_, fun g => ?_, fun g hg => ?_⟩
  · let : TopologicalSpace (Module.End L B) := moduleTopology L _
    have : ContinuousAdd (Module.End L B) := ModuleTopology.continuousAdd L _
    have hB : B.representation = fun g =>
        (LinearMap.inl L BW BQ ∘ₗ BW.representation g ∘ₗ LinearMap.fst L BW BQ) +
          (LinearMap.inr L BW BQ ∘ₗ BQ.representation g ∘ₗ LinearMap.snd L BW BQ) := by
      funext g
      apply LinearMap.ext
      intro x
      change ((BW.representation g x.1, BQ.representation g x.2) : BW × BQ) =
        (BW.representation g x.1, 0) + (0, BQ.representation g x.2)
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    change Continuous B.representation
    rw [hB]
    exact (continuous_comp_comp hBWc _ _).add (continuous_comp_comp hBQc _ _)
  · change Module.finrank L (BW × BQ) = A.rank
    rw [Module.finrank_prod]
    change BW.rank + BQ.rank = A.rank
    rw [hBWr, hBQr, hWrank, hQrank]
    omega
  · change ((BW.representation g).prodMap (BQ.representation g)).charpoly = _
    rw [LinearMap.charpoly_prodMap, hBWchar g, hBQchar g]
    exact (charpoly_eq_charpoly_restrict_mul_charpoly_mapQ S.toSubmodule (A.representation g)
      (fun v hv => S.apply_mem_toSubmodule g hv)).symm
  · have hWg : W.representation g = 1 :=
      LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hg v.1)
    have hQg : Q.representation g = 1 :=
      Submodule.linearMap_qext _
        (LinearMap.ext fun v => congrArg S.toSubmodule.mkQ (LinearMap.congr_fun hg v))
    change (BW.representation g).prodMap (BQ.representation g) = 1
    rw [hBWtriv g hWg, hBQtriv g hQg]
    exact LinearMap.prodMap_one

end Main

end Langlands.FiniteRepresentation
