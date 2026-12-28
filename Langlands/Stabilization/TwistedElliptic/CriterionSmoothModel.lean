import Langlands.AlgebraicGeometry.AffineMorphismFiniteTypeFactorization
import Langlands.AlgebraicGeometry.ConstructibleAffineLimit
import Langlands.AlgebraicGeometry.GeometricallyConnectedFiberConstructibilityProof
import Langlands.AlgebraicGeometry.UniformLangWeilComponentLiftingProof
import Langlands.AlgebraicGeometry.UniformLangWeilProof
import Mathlib.RingTheory.Smooth.NoetherianDescent

/-! # Affine models with geometric connectedness and a uniform lifting bound -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Set
open scoped TensorProduct

universe u

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Langlands.AlgebraicGeometry Topology TopologicalSpace
open Langlands.AlgebraicGeometry.SchemeFiberGeometry
open _root_.AlgebraicGeometry.SubalgebraStages

set_option backward.isDefEq.respectTransparency false

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- If the image of `Spec A` is contained in a constructible subset of `Spec R`,
this already holds for some finitely generated intermediate algebra. -/
theorem exists_fg_preimage_univ (s : Set (Spec (CommRingCat.of R))) (hs : IsConstructible s)
    (h : (Spec.algebraMap R A) ⁻¹' s = univ) :
    ∃ T : Subalgebra R A, T.FG ∧ (Spec.algebraMap R T) ⁻¹' s = univ := by
  classical
  let I := {T : Subalgebra R A // T.FG}
  have : Nonempty I := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩
  have : IsDirected I (· ≤ ·) := ⟨fun a b =>
    ⟨⟨a.val ⊔ b.val, a.property.sup b.property⟩, le_sup_left (a := a.val) (b := b.val),
      le_sup_right (a := a.val) (b := b.val)⟩⟩
  let S : I →o Subalgebra R A := ⟨Subtype.val, fun _ _ h => h⟩
  have hS : ∀ a : A, ∃ i, a ∈ S i := fun a =>
    ⟨⟨_, Subalgebra.fg_adjoin_finset ({a} : Finset A)⟩, Algebra.subset_adjoin (by simp)⟩
  obtain ⟨hc⟩ :=
    P2MW.S_AlgebraicGeometry_SubalgebraStages_nonempty_isLimit_cone.LimBC.nonempty_isLimit_specCone
      S hS
  have {i j : Iᵒᵖ} (f : i ⟶ j) : IsAffineHom ((specDiagram S).map f) := by
    dsimp [specDiagram, specTrans]
    infer_instance
  obtain ⟨i⟩ := ‹Nonempty I›
  have he : (specLeg S i) ⁻¹' ((specHom S i) ⁻¹' s) = univ := by
    change (specLeg S i ≫ specHom S i) ⁻¹' s = univ
    rw [specLeg_specHom]
    exact h
  have hs' := hs.preimage (specHom S i).continuous
    (fun U hU hc => (QuasiCompact.isCompact_preimage (f := specHom S i) U hU
      hc.isCompact).isRetrocompact (hU.preimage (specHom S i).continuous))
  obtain ⟨j, f, hj⟩ := exists_map_preimage_eq_univ_of_isConstructible (specDiagram S)
    (specCone S) hc (op i) _ hs' he
  refine ⟨S j.unop, j.unop.2, ?_⟩
  change (specTrans S f.unop.le ≫ specHom S i) ⁻¹' s = univ at hj
  rw [specTrans_specHom] at hj
  exact hj

/-- Geometric connectedness after scalar extension of a smooth affine family
is already visible over a finitely generated subalgebra. -/
theorem exists_fg_connected {X : Scheme.{u}} [IsAffine X]
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (h : (Spec.algebraMap R A) ⁻¹' geometricallyConnectedFiberLocus f = univ) :
    ∃ T : Subalgebra R A, T.FG ∧
      GeometricallyConnected (pullback.snd f (Spec.algebraMap R T)) := by
  obtain ⟨T, hT, he⟩ := exists_fg_preimage_univ _
    (isConstructible_geometricallyConnectedFiberLocus_of_localConstructibility
      geometricallyConnectedFiberLocalConstructibility f) h
  refine ⟨T, hT, (geometricallyConnectedFiberLocus_eq_univ_iff _).mp ?_⟩
  rw [geometricallyConnectedFiberLocus_baseChange (IsPullback.of_hasPullback _ _)]
  exact he

/-- A finite type base over the integers has the required structural map. -/
theorem finiteType_base (T : Type u) [CommRing T] [Algebra.FiniteType ℤ T] :
    LocallyOfFiniteType (specULiftZIsTerminal.from (Spec (CommRingCat.of T))) := by
  let g : ULift.{u} ℤ →+* T := (algebraMap ℤ T).comp ULift.ringEquiv.toRingHom
  rw [specULiftZIsTerminal.hom_ext (specULiftZIsTerminal.from _) (Spec.map (CommRingCat.ofHom g))]
  apply HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) |>.mpr
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ULift.{u} ℤ))
  have h : g.comp (algebraMap ℤ (ULift.{u} ℤ)) = algebraMap ℤ T := Subsingleton.elim _ _
  change (g.comp (algebraMap ℤ (ULift.{u} ℤ))).FiniteType
  rw [h]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

variable {B : Type u} [CommRing B] [Algebra R B]

/-- Transport the connectedness hypothesis across the tensor product presentation. -/
theorem connected_preimage {D : Type u} [CommRing D] [Algebra A D]
    [GeometricallyConnected (Spec.algebraMap A D)] (e : D ≃ₐ[A] A ⊗[R] B) :
    (Spec.algebraMap R A) ⁻¹' geometricallyConnectedFiberLocus (Spec.algebraMap R B) = univ := by
  have hp := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R A B)).flip
  refine (geometricallyConnectedFiberLocus_baseChange hp).symm.trans ?_
  apply (geometricallyConnectedFiberLocus_eq_univ_iff _).mpr
  have h : Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ Spec.algebraMap A D =
      Spec.algebraMap A (A ⊗[R] B) := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact e.commutes x
  change GeometricallyConnected (Spec.algebraMap A (A ⊗[R] B))
  rw [← h]
  let := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected.{u})
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected _ _).mpr inferInstance

/-- The uniform Lang-Weil lift over an enlarged base provides maps on the original
coordinate ring, with no need to specify generators for the enlarged model. -/
theorem exists_lift_bound (T : Type u) [CommRing T] [Algebra R T] [Algebra.FiniteType ℤ T]
    [Smooth (Spec.algebraMap R B)]
    (h : GeometricallyConnected (pullback.snd (Spec.algebraMap R B) (Spec.algebraMap R T))) :
    ∃ C : ℝ, ∀ (V : Type u) [CommRing V] [HenselianLocalRing V]
      (K : Type u) [Field K] [Finite K] [Algebra V K],
      Function.Surjective (algebraMap V K) → C ^ 2 < (Nat.card K : ℝ) →
      ∀ p : T →+* V, ∃ q : B →+* V, q.comp (algebraMap R B) = p.comp (algebraMap R T) := by
  let f := Spec.algebraMap R B
  let g := Spec.algebraMap R T
  obtain ⟨C, _, hC⟩ := uniformLangWeilComponentLifting.2.1 uniformLangWeil _ _
    (pullback.snd f g) (finiteType_base T) inferInstance inferInstance inferInstance inferInstance h
  refine ⟨C, ?_⟩
  intro V _ _ K _ _ _ hK hc p
  obtain ⟨q, hq⟩ := hC V K hK hc (Spec.map (CommRingCat.ofHom p))
  refine ⟨(Spec.preimage (q ≫ pullback.fst f g)).hom, ?_⟩
  have he : q ≫ pullback.fst f g ≫ f = Spec.map (CommRingCat.ofHom p) ≫ g := by
    rw [pullback.condition, ← Category.assoc, hq]
  have hh : CommRingCat.ofHom (algebraMap R B) ≫ Spec.preimage (q ≫ pullback.fst f g) =
      CommRingCat.ofHom (algebraMap R T) ≫ CommRingCat.ofHom p := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_comp, Category.assoc]
    exact he
  exact congrArg CommRingCat.Hom.hom hh

/-- A smooth affine family with geometrically connected fibres admits a finite type
model whose points lift uniformly after a finite type enlargement of the base. -/
theorem exists_smooth_model (A D : Type u) [CommRing A] [CommRing D] [Algebra A D]
    [Algebra.Smooth A D] [GeometricallyConnected (Spec.algebraMap A D)] :
    ∃ (R : Subalgebra ℤ A) (T : Subalgebra R A) (B : Type u) (_ : CommRing B) (_ : Algebra R B),
      Algebra.FiniteType ℤ T ∧ Nonempty (D ≃ₐ[A] A ⊗[R] B) ∧
      ∃ C : ℝ, ∀ (V : Type u) [CommRing V] [HenselianLocalRing V]
        (K : Type u) [Field K] [Finite K] [Algebra V K],
        Function.Surjective (algebraMap V K) → C ^ 2 < (Nat.card K : ℝ) →
        ∀ p : T →+* V, ∃ q : B →+* V, q.comp (algebraMap R B) = p.comp (algebraMap R T) := by
  obtain ⟨R, B, _, _, hR, hs, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ A D
  have : Smooth (Spec.algebraMap R B) := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr hs
  obtain ⟨T, hT, hg⟩ := exists_fg_connected (Spec.algebraMap R B) (connected_preimage e)
  have : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans (R.fg_iff_finiteType.mp hR)
    (T.fg_iff_finiteType.mp hT)
  exact ⟨R, T, B, _, _, this, ⟨e⟩, exists_lift_bound T hg⟩

end Langlands.Stabilization.TwistedElliptic.Adelic
