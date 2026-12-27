import Langlands.Stabilization.TwistedElliptic.QuasiTamagawaInputs
import Langlands.Stabilization.TwistedElliptic.LocalComponentBounds
import Langlands.Stabilization.TwistedElliptic.ComponentCompactProof
import Langlands.GroupScheme.GaloisPointTower
import Langlands.GroupScheme.CentralIsogeny.Basic
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement
import Mathlib.FieldTheory.Galois.Infinite

/-! # Reaching Galois-fixed components at almost every place -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Components

open GroupScheme Global AdelicGroupPoints GaloisPoint

universe u

variable {F : Type u} [Field F] {I Q : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine Q.X.left]

/-- Descend a fixed point over an algebraic closure, keeping the original field
of definition of the group scheme. -/
theorem descend_fixed {K : Type u} [Field K] [Algebra F K] [CharZero K]
    (x : Lie.AffinePoints Q (AlgebraicClosure K))
    (hx : ∀ σ : Gal K, Lie.affineMap Q (σ.restrictScalars F).toAlgHom x = x) :
    ∃ y : Lie.AffinePoints Q K, relativeExtend F K (AlgebraicClosure K) Q y = x := by
  let i := IsScalarTower.toAlgHom F K (AlgebraicClosure K)
  let e := AlgEquiv.ofInjective i i.injective
  let f := coordinates F Q (AlgebraicClosure K) x
  have hr (a) : f a ∈ i.range := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (f a)).mpr
    intro σ
    exact (coordinates_relativeConjugate F K (AlgebraicClosure K) Q σ x a).symm.trans
      (congrArg (fun z => coordinates F Q (AlgebraicClosure K) z a) (hx σ))
  let g := f.codRestrict i.range hr
  refine ⟨(coordinates F Q K).symm (e.symm.toAlgHom.comp g), ?_⟩
  apply (coordinates F Q (AlgebraicClosure K)).injective
  ext a
  rw [coordinates_relativeExtend, Equiv.apply_symm_apply]
  exact congrArg Subtype.val (e.apply_symm_apply (g a))

/-- In a compact adelic target, an open image contains every single-place
family away from a fixed finite set of places. -/
theorem eventually_surjective [NumberField F] [CompactSpace (AdelicGroupPoints F Q)]
    (π : I ⟶ Q) (ho : IsOpen (Set.range (AdelicGroupPoints.map F I Q π))) :
    ∀ᶠ v : Place F in cofinite, Function.Surjective (I.affinePointsTarget π (placeCompletion F v)) := by
  classical
  let U (v : Place F) := {b : AdelicGroupPoints F Q | atPlace F Q v b ≠ 1}
  have hU (v) : IsOpen (U v) := isOpen_ne_fun (atPlace F Q v).continuous continuous_const
  have hcov : (Set.range (AdelicGroupPoints.map F I Q π))ᶜ ⊆ ⋃ v, U v := by
    intro b hb
    by_contra h
    apply hb
    refine ⟨1, ?_⟩
    rw [map_one]
    apply ext_atPlace F Q
    intro v
    rw [map_one]
    exact (not_not.mp fun hne => h (Set.mem_iUnion.mpr ⟨v, hne⟩)).symm
  obtain ⟨s, hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover U hU hcov
  rw [eventually_cofinite]
  apply s.finite_toSet.subset
  intro v hv
  by_contra hv'
  apply hv
  intro x
  let q : ∀ i, PlaceGroupPoints F Q i := Function.update (fun _ => 1) v x
  have hq (i) (hi : i ≠ v) : q i = 1 := Function.update_of_ne hi _ _
  obtain ⟨b, hb⟩ := exists_atPlace_eq_of_eventually_one F Q q
    ((eventually_cofinite_ne v).mono hq)
  have hmem : b ∈ Set.range (AdelicGroupPoints.map F I Q π) := by
    by_contra h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs h)
    obtain ⟨his, hne⟩ := Set.mem_iUnion.mp hi
    exact hne ((hb i).trans (hq i (fun e => hv' (e ▸ his))))
  obtain ⟨a, rfl⟩ := hmem
  exact ⟨atPlace F I v a, (atPlace_map F I π v a).symm.trans
    ((hb v).trans (Function.update_self _ _ _))⟩

variable [Smooth I.X.hom] [IsAffineHom I.X.hom]

/-- When every rational point of the component group lifts, so does every
Galois-fixed geometric component. -/
theorem toFixed_surjective_of_lifting (π : I ⟶ Q)
    (K : Type u) [Field K] [Algebra F K] [CharZero K]
    (hker : (I.affinePointsTarget π (CommAlgCat.of F (AlgebraicClosure K))).ker =
      identityPoints I (AlgebraicClosure K))
    (hlift : Function.Surjective (I.affinePointsTarget π (CommAlgCat.of F K))) :
    Function.Surjective (toFixed I K) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  let p := I.affinePointsTarget π (CommAlgCat.of F (AlgebraicClosure K))
  have hfix (σ : Gal K) : Lie.affineMap Q (σ.restrictScalars F).toAlgHom (p x) = p x := by
    have hm : x * (Lie.affineMap I (σ.restrictScalars F).toAlgHom x)⁻¹ ∈
        identityPoints I (AlgebraicClosure K) :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact (hc x rfl σ))
    rw [← hker, MonoidHom.mem_ker] at hm
    rw [map_mul, map_inv, mul_inv_eq_one] at hm
    exact (DFunLike.congr_fun (I.affinePointsTarget_naturality π
      (CommAlgCat.ofHom (σ.restrictScalars F).toAlgHom)) x).trans hm.symm
  obtain ⟨z, hz⟩ := descend_fixed (p x) hfix
  obtain ⟨y, rfl⟩ := hlift z
  refine ⟨Quotient.mk _ y, Subtype.ext ?_⟩
  change Quotient.mk _ (closureExtension I K y) = (Quotient.mk _ x : Image I (AlgebraicClosure K))
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  change x * (closureExtension I K y)⁻¹ ∈ identityPoints I (AlgebraicClosure K)
  rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  exact hz.symm.trans (DFunLike.congr_fun (I.affinePointsTarget_naturality π
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom F K (AlgebraicClosure K)))) y)

omit [IsAffine Q.X.left] in
theorem ker_componentProjection (π : I ⟶ Q)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (identityComponentι I)) π)
    (L : Type u) [Field L] [Algebra F L] :
    (I.affinePointsTarget π (CommAlgCat.of F L)).ker = identityPoints I L := by
  ext x
  change x ≫ π.hom.hom = 1 ↔ x ∈ (SubgroupFunctor.range (identityComponentι I)).carrier _
  rw [← hq.2.2.2, mem_range_kernelι_iff]

theorem hasLocalOrders_of_open_range [NumberField F] [CompactSpace (AdelicGroupPoints F Q)]
    (π : I ⟶ Q)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (identityComponentι I)) π)
    (ho : IsOpen (Set.range (AdelicGroupPoints.map F I Q π))) :
    HasLocalOrders I := by
  refine ⟨localOrders_bounds I, eventually_cofinite.mp ?_⟩
  have heq (K : Type u) [Field K] [Algebra F K]
      (hs : Function.Surjective (I.affinePointsTarget π (CommAlgCat.of F K))) :
      (orders I K).1 = (orders I K).2 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    exact Nat.card_congr (Equiv.ofBijective (toFixed I K)
      ⟨toFixed_injective I K,
        toFixed_surjective_of_lifting π K (ker_componentProjection π hq _) hs⟩)
  filter_upwards [eventually_surjective π ho] with v hv
  cases v with
  | inl w => exact heq w.Completion hv
  | inr v => exact heq (FiniteCompletion F v) hv

end Langlands.Stabilization.TwistedElliptic.Components

namespace Langlands.Stabilization.TwistedElliptic

open ComponentCompactProof Global

universe u

/-- The local component counts agree at almost all places. -/
theorem localComponentOrders : LocalComponentOrdersStatement.{u} := by
  intro F _ _ H _ _
  let D := componentQuotient H
  let Q := D.quotient
  have : IsFinite Q.X.hom := isFinite_quotient H
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  have : CompactSpace (AdelicGroupPoints F Q) := compactSpace_quotient H
  exact Components.hasLocalOrders_of_open_range D.projection D.isFppfQuotient
    (isOpenMap_map H).isOpen_range

end Langlands.Stabilization.TwistedElliptic
