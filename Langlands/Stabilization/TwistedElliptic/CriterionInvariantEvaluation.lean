import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.Cohomology.Tate.CupProof
import Langlands.Cohomology.Tate.ZeroProof
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Invariant linear forms detect degree two for a Tate class -/

noncomputable section
universe u

open CategoryTheory
open scoped MonoidalCategory TensorProduct

namespace Langlands.Tate

set_option backward.isDefEq.respectTransparency false

variable {G : Type u} [Group G] [Fintype G]

section Norm
variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    (X : Rep.{u} R G) [Module.Free R X] [Module.Finite R X]

/-- If the value of every invariant linear form on an invariant vector
is divisible by the group order, the vector is a norm. -/
theorem norm_of_invariant_forms (x : X.ρ.invariants)
    (hx : ∀ f : X ⟶ Rep.trivial R G R, ∃ a : R, Fintype.card G • a = f.hom x.1) :
    x ∈ normImage X := by
  classical
  let N := X.ρ.norm
  let b := Module.Free.chooseBasis R N.range
  let e := b.equivFun
  let f (i : Module.Free.ChooseBasisIndex R N.range) : X ⟶ Rep.trivial R G R :=
    Rep.ofHom ⟨(LinearMap.proj i).comp (e.toLinearMap.comp N.rangeRestrict), fun g => by
      ext y
      change e (N.rangeRestrict (X.ρ g y)) i = e (N.rangeRestrict y) i
      rw [show N.rangeRestrict (X.ρ g y) = N.rangeRestrict y from
        Subtype.ext (X.ρ.norm_self_apply g y)]⟩
  choose a ha using fun i => hx (f i)
  have he : Fintype.card G • e.symm a = N.rangeRestrict x.1 := by
    apply e.injective
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    funext i
    exact ha i
  have hm : Fintype.card G • (e.symm a).1 = Fintype.card G • x.1 := by
    refine (congrArg Subtype.val he).trans ?_
    change X.ρ.norm x.1 = _
    have hfix : ∀ g, X.ρ g x.1 = x.1 := x.2
    simp only [Representation.norm, LinearMap.sum_apply, hfix, Finset.sum_const, Finset.card_univ]
  have hv : (e.symm a).1 = x.1 := by
    apply smul_right_injective X (show (Fintype.card G : R) ≠ 0 from
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simpa only [Nat.cast_smul_eq_nsmul] using hm
  obtain ⟨y, hy⟩ := (e.symm a).2
  exact ⟨y, Subtype.ext (hy.trans hv)⟩

end Norm

variable (X : Rep.{u} IntegralScalar.{u} G) [Module.Free IntegralScalar.{u} X]
    [Module.Finite IntegralScalar.{u} X]

/-- Invariant linear forms jointly detect degree-zero Tate classes. -/
theorem zero_of_invariant_forms (z : tateCohomology X 0)
    (hz : ∀ f : X ⟶ integralTrivial G, (tateCohomologyFunctor 0).map f z = 0) : z = 0 := by
  obtain ⟨x, rfl⟩ := zeroClass_surjective X z
  rw [zeroClass_eq_zero_iff]
  have : IsDomain IntegralScalar.{u} := integralScalarEquiv.toMulEquiv.isDomain ℤ
  have : IsPrincipalIdealRing IntegralScalar.{u} :=
    IsPrincipalIdealRing.of_surjective integralScalarEquiv.symm.toRingHom
      integralScalarEquiv.symm.surjective
  have : CharZero IntegralScalar.{u} :=
    ⟨fun _ _ h => (Nat.cast_injective (R := ℤ)) (congrArg ULift.down h)⟩
  apply norm_of_invariant_forms X x
  intro f
  have hf := hz f
  rw [zeroClass_naturality, zeroClass_eq_zero_iff] at hf
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, Eq.trans ?_ (congrArg Subtype.val ha)⟩
  change _ = (integralTrivial G).ρ.norm a
  simp only [Representation.norm, LinearMap.sum_apply]
  change _ = ∑ _ : G, a
  rw [Finset.sum_const, Finset.card_univ]

section Evaluation
variable {R : Type u} [CommRing R] (X A : Rep.{u} R G)

/-- Contraction of the right tensor factor by an invariant linear form. -/
def invariantEvaluation (f : X ⟶ Rep.trivial R G R) : A ⊗ X ⟶ A :=
  (𝟙 A ⊗ₘ f) ≫ (ρ_ A).hom

omit [Fintype G] in
@[simp] theorem invariantEvaluation_tmul (f : X ⟶ Rep.trivial R G R) (a : A) (x : X) :
    (invariantEvaluation X A f).hom (a ⊗ₜ[R] x) = (f.hom x : R) • a := by
  change TensorProduct.rid R A
    (TensorProduct.map (LinearMap.id : A →ₗ[R] A)
      f.hom.toLinearMap (a ⊗ₜ[R] x)) = _
  rw [TensorProduct.map_tmul, TensorProduct.rid_tmul]
  rfl

end Evaluation

variable (A : Rep.{u} IntegralScalar.{u} G)

omit [Module.Finite IntegralScalar.{u} X] in
/-- Norm surjectivity suffices for vanishing of the whole degree-two group. -/
theorem tensor_two_zero_of_norms (a : groupCohomology A 2) (ha : IsTateClass A a)
    (h : ∀ x : X.ρ.invariants, x ∈ normImage X) :
    CategoryTheory.Limits.IsZero (groupCohomology (A ⊗ X) 2) := by
  have ht : CategoryTheory.Limits.IsZero (tateCohomology (A ⊗ X) (2 + 0)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    suffices ∀ z : tateCohomology (A ⊗ X) (2 + 0), z = 0 from
      ⟨fun z w => (this z).trans (this w).symm⟩
    intro z
    obtain ⟨y, rfl⟩ := (freeTensorCup G A X a ha 0).surjective z
    obtain ⟨x, rfl⟩ := zeroClass_surjective X y
    rw [(zeroClass_eq_zero_iff _).mpr (h x), map_zero]
  rw [add_zero] at ht
  exact ht.of_iso ((TateCohomology.isoGroupCohomology 2).app (A ⊗ X)).symm

/-- In degree two a module with a Tate class tensored with a lattice
is detected by the invariant linear forms on that lattice. -/
theorem two_zero_of_invariant_forms (a : groupCohomology A 2) (ha : IsTateClass A a)
    (c : groupCohomology (A ⊗ X) 2)
    (hc : ∀ f : X ⟶ integralTrivial G,
      groupCohomology.map (MonoidHom.id G) (invariantEvaluation X A f) 2 c = 0) : c = 0 := by
  let i := TateCohomology.isoGroupCohomology (R := IntegralScalar.{u}) (G := G) 2
  let z := (i.app (A ⊗ X)).inv c
  obtain ⟨y, hy⟩ := (freeTensorCup G A X a ha 0).surjective z
  have h : y = 0 := by
    apply zero_of_invariant_forms X y
    intro f
    have hf : groupCohomology.map (MonoidHom.id G) (𝟙 A ⊗ₘ f) 2 c = 0 := by
      have h := hc f
      rw [invariantEvaluation, groupCohomology.map_id_comp, ConcreteCategory.comp_apply] at h
      let u := (groupCohomology.functor IntegralScalar.{u} G 2).mapIso (ρ_ A)
      apply (ModuleCat.mono_iff_injective u.hom).mp inferInstance
      rw [map_zero]
      exact h
    have ht : (tateCohomologyFunctor 2).map (𝟙 A ⊗ₘ f) z = 0 := by
      refine (ConcreteCategory.congr_hom (i.inv.naturality (𝟙 A ⊗ₘ f)) c).symm.trans ?_
      exact (congrArg (i.app _).inv hf).trans (map_zero _)
    apply (freeTensorCup G A (integralTrivial G) a ha 0).injective
    rw [map_zero]
    change (tateCohomologyFunctor (2 + 0)).map (𝟙 A ⊗ₘ f) z = 0 at ht
    rw [← hy, tensorH2Cup, tensorCup_naturality, CategoryTheory.Functor.map_id] at ht
    exact ht
  apply (ModuleCat.mono_iff_injective (i.app (A ⊗ X)).inv).mp inferInstance
  rw [map_zero]
  exact hy.symm.trans ((congrArg (tensorH2Cup A X 0 a) h).trans (map_zero _))

end Langlands.Tate
