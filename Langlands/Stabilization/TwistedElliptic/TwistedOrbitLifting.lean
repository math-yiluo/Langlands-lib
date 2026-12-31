import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Valuation ring lifts on a principal open of a dominant affine map -/

noncomputable section
open scoped TensorProduct
namespace Langlands.Stabilization.TwistedElliptic.OrbitInertia
universe u

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

private theorem integralExtension [Algebra.IsIntegral R B] [FaithfulSMul R B]
    {U : Type u} [Field U] [IsAlgClosed U] (f : R →+* U) :
    ∃ g : B →+* U, ∀ x, g (algebraMap R B x) = f x := by
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨⟨Q, hQ, hQP⟩⟩ := (inferInstance : Nonempty (P.primesOver B))
  let : Algebra (R ⧸ P) U := f.kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ P) U :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr f.kerLift_injective
  have : Module.IsTorsionFree (R ⧸ P) (B ⧸ Q) :=
    Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  let g : (B ⧸ Q) →ₐ[R ⧸ P] U := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun x => g.commutes (Ideal.Quotient.mk P x)⟩

private theorem valuationExtension [Algebra.IsIntegral R B] [FaithfulSMul R B]
    {U : Type u} [Field U] [IsAlgClosed U] (V : ValuationSubring U) (f : R →+* V) :
    ∃ g : B →+* V, ∀ x, g (algebraMap R B x) = f x := by
  obtain ⟨g, hg⟩ := integralExtension (B := B) (V.subtype.comp f)
  let : Algebra R V := f.toAlgebra
  let : Algebra R U := (V.subtype.comp f).toAlgebra
  have : IsScalarTower R V U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a : B →ₐ[R] U := { g with commutes' := hg }
  have hm (b : B) : g b ∈ V := by
    have hi : IsIntegral R (g b) := IsIntegral.map a (Algebra.IsIntegral.isIntegral b)
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral V (g b) from hi.tower_top)
    exact hx ▸ x.property
  exact ⟨g.codRestrict V hm, fun x => Subtype.ext (hg x)⟩

private theorem genericPoint (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [IsDomain R] [IsDomain B] [FaithfulSMul R B] [Algebra.FiniteType R B] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L) (_ : FaithfulSMul R L)
      (_ : Algebra.IsAlgebraic R L), Nonempty (B →ₐ[R] L) := by
  let K := FractionRing R
  let S := K ⊗[R] B
  let i : B →ₐ[R] FractionRing B := IsScalarTower.toAlgHom R B _
  let j : K →ₐ[R] FractionRing B := IsFractionRing.liftAlgHom (g := Algebra.ofId R (FractionRing B))
    (FaithfulSMul.algebraMap_injective R (FractionRing B))
  let h : S →ₐ[R] FractionRing B := Algebra.TensorProduct.lift j i (fun _ _ => Commute.all _ _)
  have : Nontrivial S := h.toRingHom.domain_nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let L := S ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : Algebra.FiniteType K S := inferInstance
  have : Algebra.FiniteType K L := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m)
    Ideal.Quotient.mk_surjective
  have : Module.Finite K L := finite_of_finite_type_of_isJacobsonRing K L
  have : Algebra.IsAlgebraic R L := ⟨fun x =>
    (IsFractionRing.isAlgebraic_iff R K L).mpr (Algebra.IsAlgebraic.isAlgebraic x)⟩
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr (by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K))
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(Ideal.Quotient.mkₐ R m).comp Algebra.TensorProduct.includeRight⟩⟩

/-- For a dominant affine map of integral schemes of finite type over the target,
some nonempty principal open in the target admits lifts over all valuation rings
with algebraically closed fraction field. -/
theorem liftOnOpen (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [IsDomain R] [IsDomain B] [FaithfulSMul R B] [Algebra.FiniteType R B] :
    ∃ d : R, d ≠ 0 ∧ ∀ {U : Type u} [Field U] [IsAlgClosed U] (V : ValuationSubring U)
      (f : R →+* V), IsUnit (f d) → ∃ g : B →+* V, ∀ x, g (algebraMap R B x) = f x := by
  classical
  obtain ⟨L, hL, aL, hf, ha, ⟨p⟩⟩ := genericPoint R B
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := B)
  obtain ⟨d, hd, hds⟩ := Algebra.IsAlgebraic.exists_integral_multiples R (s.image p)
  let A := Localization.Away d
  have hu : IsUnit (algebraMap R L d) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R L)).mpr hd)
  let j : A →+* L := IsLocalization.Away.lift d hu
  let : Algebra A L := j.toAlgebra
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.Away.lift_eq d hu r).symm
  have hinj : Function.Injective j := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers d) (S := A) j
    intro x hx
    rw [show j (algebraMap R A x) = algebraMap R L x from IsLocalization.Away.lift_eq d hu x] at hx
    rw [(map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R L)).mp hx, map_zero]
  let T := integralClosure A L
  have hfT : FaithfulSMul A T := (faithfulSMul_iff_algebraMap_injective A T).mpr
    fun _ _ he => hinj (congrArg Subtype.val he)
  have hmem (b : B) : p b ∈ T := by
    have hb : b ∈ Algebra.adjoin R (s : Set B) := by rw [hs]; trivial
    change IsIntegral A (p b)
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      have h : IsIntegral A (d • p x) := (hds _ (Finset.mem_image_of_mem _ hx)).tower_top
      obtain ⟨e, he⟩ := isUnit_iff_exists_inv'.mp
        (IsLocalization.Away.algebraMap_isUnit (S := A) d)
      rw [← IsScalarTower.algebraMap_smul A d (p x)] at h
      simpa only [smul_smul, he, one_smul] using h.smul e
    | algebraMap x =>
      rw [p.commutes, IsScalarTower.algebraMap_apply R A L]
      exact isIntegral_algebraMap
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
    | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul h₂
  refine ⟨d, hd, ?_⟩
  intro U _ _ V f hfd
  let f' : A →+* V := IsLocalization.Away.lift d hfd
  obtain ⟨g, hg⟩ := valuationExtension (B := T) V f'
  refine ⟨g.comp (p.toRingHom.codRestrict T hmem), fun x => ?_⟩
  have eq : p.toRingHom.codRestrict T hmem (algebraMap R B x) =
      algebraMap A T (algebraMap R A x) := Subtype.ext <|
    (p.commutes x).trans (IsScalarTower.algebraMap_apply R A L x)
  rw [RingHom.comp_apply, eq, hg]
  exact IsLocalization.Away.lift_eq d hfd x

end Langlands.Stabilization.TwistedElliptic.OrbitInertia
