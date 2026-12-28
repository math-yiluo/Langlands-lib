import Langlands.Stabilization.TwistedElliptic.TateMap
import Langlands.Stabilization.TwistedElliptic.TateLevelChange
import Langlands.Stabilization.TwistedElliptic.LevelTensor
import Langlands.GaloisCohomology.Local.FiniteLevelCoboundary

/-! # The Tate–Nakayama map is a bijection from the coinvariants -/

noncomputable section

open _root_.CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Global GroupScheme ClassFieldTheory.Global GroupScheme.TorusPointsTensorGalois
  Endoscopy Endoscopy.LocalDuality Endoscopy.TwistedConjugacy

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance] relativeIdeleClassAction

variable {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))

omit [NumberField F] in
/-- A function on `Gal(F̄/F)` invariant under right translation by the fixing subgroup of `L₁`
only depends on the restriction to any normal `E ⊇ L₁`. -/
theorem eq_of_restrictNormalHom_eq {Y : Type*} {f : Gal F → Y}
    (L₁ E : IntermediateField F (AlgebraicClosure F)) [Normal F E] (hle : L₁ ≤ E)
    (hf : ∀ σ, ∀ n ∈ L₁.fixingSubgroup, f (σ * n) = f σ) {σ σ' : Gal F}
    (h : AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E σ') : f σ = f σ' := by
  have hn := IntermediateField.fixingSubgroup_le hle
    (GaloisCohomology.Local.inv_mul_mem_fixingSubgroup F (AlgebraicClosure F) h)
  have h' := hf σ _ hn
  rw [mul_inv_cancel_left] at h'
  exact h'.symm

section Level

variable (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
  [NumberField L]

omit [FiniteDimensional F L] [NumberField L] in
/-- The cocharacter extension from `L` to `F̄` carries the `Gal(L/F)`-coinvariants to the
`Gal(F̄/F)`-coinvariants: a cocharacter vanishing in the former vanishes in the latter. -/
theorem coinvariant_towerExtension_eq_zero
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U))
    (h : Representation.Coinvariants.mk (integralAction (latticeRepresentation F L U)) x = 0) :
    Representation.Coinvariants.mk (latticeAction U)
      (cocharacterLattice.towerExtension F L (AlgebraicClosure F) U x) = 0 := by
  let f : latticeRepresentation F L U →ₗ[ℤ] Representation.Coinvariants (latticeAction U) :=
    ((Representation.Coinvariants.mk (latticeAction U)).toAddMonoidHom.comp
      (cocharacterLattice.towerExtension F L (AlgebraicClosure F) U)).toIntLinearMap
  have hf : ∀ g : L ≃ₐ[F] L, f ∘ₗ integralAction (latticeRepresentation F L U) g = f := by
    intro g
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L)
      (E := AlgebraicClosure F) g
    refine LinearMap.ext fun y => ?_
    change Representation.Coinvariants.mk (latticeAction U)
        (cocharacterLattice.towerExtension F L (AlgebraicClosure F) U
          (cocharacterLattice.galoisRepresentation F L U (σ.restrictNormal L) y)) =
      Representation.Coinvariants.mk (latticeAction U)
        (cocharacterLattice.towerExtension F L (AlgebraicClosure F) U y)
    rw [cocharacterLattice.towerExtension_galois F L (AlgebraicClosure F) U hs _ σ
      (fun e => (AlgEquiv.restrictNormal_commutes σ L e).symm) y]
    exact Representation.Coinvariants.mk_self_apply _ _ _
  have h' := Representation.Coinvariants.lift_mk _ f hf x
  rw [h, map_zero] at h'
  exact h'.symm

omit [NumberField F] [IsGalois F L] [NumberField L] in
/-- A norm-zero cocharacter has torsion image in the coinvariants. -/
theorem mk_mem_torsion
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U))
    (hx : (∑ g : L ≃ₐ[F] L, cocharacterLattice.galoisRepresentation F L U g x) = 0) :
    Representation.Coinvariants.mk (integralAction (latticeRepresentation F L U)) x ∈
      Submodule.torsion ℤ (Representation.Coinvariants
        (integralAction (latticeRepresentation F L U))) := by
  classical
  rw [Submodule.mem_torsion_iff]
  refine ⟨⟨(Fintype.card (L ≃ₐ[F] L) : ℤ),
    mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast Fintype.card_ne_zero)⟩, ?_⟩
  change ((Fintype.card (L ≃ₐ[F] L) : ℕ) : ℤ) • Representation.Coinvariants.mk
    (integralAction (latticeRepresentation F L U)) x = 0
  rw [Nat.cast_smul_eq_nsmul ℤ, ← Finset.card_univ, ← Finset.sum_const]
  calc ∑ _g : L ≃ₐ[F] L, Representation.Coinvariants.mk
        (integralAction (latticeRepresentation F L U)) x
      = ∑ g : L ≃ₐ[F] L, Representation.Coinvariants.mk
        (integralAction (latticeRepresentation F L U))
          (integralAction (latticeRepresentation F L U) g x) :=
        Finset.sum_congr rfl (fun g _ => (Representation.Coinvariants.mk_self_apply _ _ _).symm)
    _ = 0 := by
        rw [← map_sum]
        exact (congrArg _ hx).trans (map_zero _)

/-- The normalized fundamental class of `L/F` is a Tate class. -/
theorem isTateClass_toCocycle₂ (a : RelativeIdeleCocycle F L)
    (ha : a.cohomologyClass = fundamentalClasses F L) :
    Tate.IsTateClass (relativeIdeleClassRepresentation F L)
      (groupCohomology.H2π _ (NormalizedTwoCocycle.toCocycle₂ a)) := by
  have h := fundamentalTate F L
  rw [← ha] at h
  exact h

/-- Finite Tate–Nakayama, injectivity: a norm-zero cocharacter whose norm-zero tensor cocycle is
a coboundary vanishes in the coinvariants. -/
theorem mk_eq_zero_of_normZeroCochain_eq
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U))
    (hx : (∑ g : L ≃ₐ[F] L, cocharacterLattice.galoisRepresentation F L U g x) = 0)
    (a : RelativeIdeleCocycle F L) (ha : a.cohomologyClass = fundamentalClasses F L)
    (w : (relativeIdeleClassRepresentation F L ⊗ latticeRepresentation F L U :
      Rep (ULift.{u} ℤ) (L ≃ₐ[F] L)))
    (hw : ∀ g, Tate.normZeroCochain (relativeIdeleClassRepresentation F L)
        (latticeRepresentation F L U) (NormalizedTwoCocycle.toCocycle₂ a) x g =
      (relativeIdeleClassRepresentation F L ⊗ latticeRepresentation F L U).ρ g w - w) :
    Representation.Coinvariants.mk (integralAction (latticeRepresentation F L U)) x = 0 := by
  classical
  have : Module.Free (ULift.{u} ℤ) (latticeRepresentation F L U) :=
    latticeRepresentation_free F L U hs
  have : Module.Finite (ULift.{u} ℤ) (latticeRepresentation F L U) :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F L U hs
  obtain ⟨-, e, he, -⟩ := finiteTensor Tate.freeTensorCup Tate.normZeroCocycle (L ≃ₐ[F] L)
    (relativeIdeleClassRepresentation F L) (latticeRepresentation F L U) _
    (isTateClass_toCocycle₂ L a ha)
  have htor := mk_mem_torsion U L x hx
  obtain ⟨-, z, hz, hze⟩ := he (NormalizedTwoCocycle.toCocycle₂ a) rfl ⟨_, htor⟩ x rfl
  have h0 : groupCohomology.H1π _ z = 0 :=
    (groupCohomology.H1π_eq_zero_iff z).mpr ⟨w, funext fun g => ((congrFun hz g).trans (hw g)).symm⟩
  have h1 : (⟨_, htor⟩ : TorsionCoinvariants (integralAction (latticeRepresentation F L U))) = 0 :=
    e.injective (by rw [← hze, h0, map_zero])
  exact congrArg Subtype.val h1

/-- A Tate cocycle is cohomologous to any cocycle whose values come, through the evaluation
map, from a cochain differing from the norm-zero tensor cocycle by a coboundary. -/
theorem lcClass_tateCocycle_eq_of_sub
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U))
    (hx : (∑ g : L ≃ₐ[F] L, cocharacterLattice.galoisRepresentation F L U g x) = 0)
    (a : RelativeIdeleCocycle F L)
    (b : (L ≃ₐ[F] L) × (L ≃ₐ[F] L) → Ideles L) (hb : ∀ p, QuotientGroup.mk (b p) = a p)
    (z : Cocycle (Gal F) (Classes U)) (hz : IsLocallyConstant z.val)
    (w : (L ≃ₐ[F] L) → (relativeIdeleClassRepresentation F L ⊗ latticeRepresentation F L U :
      Rep (ULift.{u} ℤ) (L ≃ₐ[F] L)))
    (hzw : ∀ σ : Gal F, tensorValue U L hs (w (σ.restrictNormal L)) = Additive.ofMul (z.val σ))
    (v : (relativeIdeleClassRepresentation F L ⊗ latticeRepresentation F L U :
      Rep (ULift.{u} ℤ) (L ≃ₐ[F] L)))
    (hv : ∀ g, Tate.normZeroCochain (relativeIdeleClassRepresentation F L)
          (latticeRepresentation F L U) (NormalizedTwoCocycle.toCocycle₂ a) x g - w g =
        (relativeIdeleClassRepresentation F L ⊗ latticeRepresentation F L U).ρ g v - v)
    (ht : IsLocallyConstant (tateCocycle U L hs x hx a b hb).val) :
    lcClass (tateCocycle U L hs x hx a b hb) ht = lcClass z hz := by
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨(Additive.toMul (tensorValue U L hs v))⁻¹, fun σ => ?_⟩
  have h := congrArg (tensorValue U L hs) (hv (σ.restrictNormal L))
  rw [map_sub, map_sub, tensorValue_normZero U L hs a b hb, hzw σ,
    tensorValue_rho U L hs (σ.restrictNormal L) σ
      (fun e => (AlgEquiv.restrictNormal_commutes σ L e).symm)] at h
  change z.val σ = _ * tateCochain U L x b (σ.restrictNormal L) * _
  set t := tateCochain U L x b (σ.restrictNormal L)
  set t' := z.val σ
  set m := Additive.toMul (tensorValue U L hs v)
  have hsm : σ • m = classAction U σ m := rfl
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, smul_inv', inv_inv]
  rw [hsm]
  rw [show Additive.ofMul t' = Additive.ofMul t - (Additive.ofMul t - Additive.ofMul t') by abel,
    h]
  abel

end Level

/-- Injectivity of the Tate–Nakayama map: a cocharacter whose class is trivial vanishes in the
Galois coinvariants. -/
theorem mk_eq_zero_of_tateMap_eq_one (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp)
    (ν : X U) (h : tateMap U hT hA ν = 1) :
    Representation.Coinvariants.mk (latticeAction U) ν = 0 := by
  classical
  have : IsAffine U.toGrp.X.left := GroupScheme.SplittingAssembly.isAffine_of_isTorus _ hT
  have : LocallyOfFiniteType U.toGrp.X.hom := locallyOfFiniteType_of_isTorus hT
  obtain ⟨L₀, hL₀⟩ := exists_finiteGalois_isSplitTorus U hT
  have hs₀ := hL₀ L₀ le_rfl
  have : NumberField L₀ := NumberField.of_module_finite F L₀
  obtain ⟨x₀, rfl⟩ :=
    (cocharacterLattice.towerExtension_bijective F L₀ (AlgebraicClosure F) U hs₀).2 ν
  obtain ⟨a₀, ha₀⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (K := F) (E := L₀)
    (fundamentalClasses F L₀)
  choose b₀ hb₀ using fun p => QuotientGroup.mk_surjective (a₀ p)
  have hx₀ := sum_galoisRepresentation_eq_zero U hT hA L₀.toIntermediateField hs₀ x₀
  rw [tateMap_eq U hT hA (tateImage_of_level U L₀.toIntermediateField hs₀ x₀ hx₀ a₀ ha₀ b₀ hb₀)]
    at h
  obtain ⟨m, hm⟩ := Quotient.exact (congrArg Subtype.val h)
  have hm' : ∀ σ : Gal F, Additive.ofMul (tateCochain U L₀ x₀ b₀ (σ.restrictNormal L₀)) =
      Additive.ofMul m - Additive.ofMul (classAction U σ m) := by
    intro σ
    have h1 : (1 : Classes U) = m⁻¹ * tateCochain U L₀ x₀ b₀ (σ.restrictNormal L₀) *
        classAction U σ m := hm σ
    have h2 := congrArg Additive.ofMul h1
    simp only [ofMul_mul, ofMul_inv, ofMul_one] at h2
    rw [← sub_eq_zero, h2]
    abel
  obtain ⟨L, hle, hmL⟩ := exists_levelClass_finset U L₀ {m}
  obtain ⟨p, hp⟩ := hmL m (Finset.mem_singleton_self m)
  let : Algebra L₀ L := (IntermediateField.inclusion
    (show L₀.toIntermediateField ≤ L.toIntermediateField from hle)).toRingHom.toAlgebra
  have : IsScalarTower F L₀ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L₀ L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : NumberField L := NumberField.of_module_finite F L
  have hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp :=
    isSplitTorus_tower U L₀ L hs₀
  obtain ⟨w, hw⟩ := levelClass_mem_range_tensorValue U L.toIntermediateField hs p
  obtain ⟨a, ha⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (K := F) (E := L)
    (fundamentalClasses F L)
  obtain ⟨v, hv⟩ := normZeroCochain_tower U L₀ L hs₀ x₀ hx₀ a₀ a ha₀ ha
  have key : ∀ σ : Gal F, tensorValue U L hs (TensorProduct.map
      (ideleClassInclusionLinear F L₀ L) (latticeTower U L₀ L hs₀).toLinearMap
      (Tate.normZeroCochain (relativeIdeleClassRepresentation F L₀)
        (latticeRepresentation F L₀ U) (NormalizedTwoCocycle.toCocycle₂ a₀) x₀
        (AlgEquiv.restrictNormalHom L₀ (σ.restrictNormal L)))) =
      tensorValue U L hs ((relativeIdeleClassRepresentation F L ⊗
        latticeRepresentation F L U).ρ (σ.restrictNormal L) (-w) - -w) := by
    intro σ
    rw [tensorValue_tower U L₀ L hs₀, restrictNormal_restrictNormal_tower L₀ L σ,
      tensorValue_normZero U L₀ hs₀ a₀ b₀ hb₀, hm' σ, map_sub,
      tensorValue_rho U L hs (σ.restrictNormal L) σ
        (fun e => (AlgEquiv.restrictNormal_commutes σ L e).symm),
      map_neg (tensorValue U L hs), hw, hp, toMul_neg, toMul_ofMul, map_inv, ofMul_inv]
    abel
  have hx := sum_galoisRepresentation_eq_zero U hT hA L.toIntermediateField hs
    (latticeTower U L₀ L hs₀ x₀)
  have h0 := mk_eq_zero_of_normZeroCochain_eq U L.toIntermediateField hs
    (latticeTower U L₀ L hs₀ x₀) hx a ha (-w - v) (fun g => by
      obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L)
        (E := AlgebraicClosure F) g
      have hσ' : σ.restrictNormal L = g := hσ
      subst hσ'
      have hg := hv (σ.restrictNormal L)
      rw [tensorValue_injective U L.toIntermediateField hs (key σ)] at hg
      rw [map_sub, ← sub_eq_zero]
      rw [← sub_eq_zero] at hg
      rw [← neg_eq_zero, ← hg]
      abel)
  have h1 := coinvariant_towerExtension_eq_zero U L.toIntermediateField hs _ h0
  rwa [latticeTower_apply, Endoscopy.Cover.towerExtension_towerExtension F L₀ L
    (AlgebraicClosure F) U x₀] at h1

/-- Surjectivity of the Tate–Nakayama map: every locally constant class in `H¹(F, C(U))` is the
Tate–Nakayama class of a cocharacter. -/
theorem exists_tateMap_eq (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) (c : First U) :
    ∃ ν : X U, tateMap U hT hA ν = c := by
  classical
  have : IsAffine U.toGrp.X.left := GroupScheme.SplittingAssembly.isAffine_of_isTorus _ hT
  have : LocallyOfFiniteType U.toGrp.X.hom := locallyOfFiniteType_of_isTorus hT
  obtain ⟨q, z, hz, rfl⟩ := c
  obtain ⟨L₀, hL₀⟩ := exists_finiteGalois_isSplitTorus U hT
  obtain ⟨L₁, hL₁⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F
    (AlgebraicClosure F) hz
  choose sec₁ hsec₁ using AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L₁)
    (E := AlgebraicClosure F)
  let s : Finset (Classes U) := Finset.univ.image fun g : L₁ ≃ₐ[F] L₁ => z.val (sec₁ g)
  have hzs : ∀ σ : Gal F, z.val σ ∈ s := fun σ =>
    Finset.mem_image.mpr ⟨AlgEquiv.restrictNormalHom L₁ σ, Finset.mem_univ _,
      eq_of_restrictNormalHom_eq L₁.toIntermediateField L₁.toIntermediateField le_rfl hL₁
        (hsec₁ _)⟩
  obtain ⟨L, hle, hlev⟩ := exists_levelClass_finset U (L₀ ⊔ L₁) s
  have hs := hL₀ L (le_sup_left.trans hle)
  have hL₁L : L₁.toIntermediateField ≤ L.toIntermediateField := le_sup_right.trans hle
  have : NumberField L := NumberField.of_module_finite F L
  choose sec hsec using AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L)
    (E := AlgebraicClosure F)
  have hsecc : ∀ (g : L ≃ₐ[F] L) (e : L), sec g (algebraMap L (AlgebraicClosure F) e) =
      algebraMap L (AlgebraicClosure F) (g e) := by
    intro g e
    rw [← AlgEquiv.restrictNormal_commutes (sec g) L e]
    exact congrArg (fun k : L ≃ₐ[F] L => algebraMap L (AlgebraicClosure F) (k e)) (hsec g)
  have hzsec : ∀ σ : Gal F, z.val (sec (σ.restrictNormal L)) = z.val σ := fun σ =>
    eq_of_restrictNormalHom_eq L₁.toIntermediateField L.toIntermediateField hL₁L hL₁ (hsec _)
  have hrange : ∀ g : L ≃ₐ[F] L, ∃ w' : (relativeIdeleClassRepresentation F L ⊗
      latticeRepresentation F L U : Rep (ULift.{u} ℤ) (L ≃ₐ[F] L)),
      tensorValue U L hs w' = Additive.ofMul (z.val (sec g)) := by
    intro g
    obtain ⟨p, hp⟩ := hlev _ (hzs (sec g))
    rw [← hp]
    exact AddMonoidHom.mem_range.mp (levelClass_mem_range_tensorValue U L.toIntermediateField hs p)
  choose w hw using hrange
  have hzw : ∀ σ : Gal F, tensorValue U L hs (w (σ.restrictNormal L)) =
      Additive.ofMul (z.val σ) :=
    fun σ => (hw _).trans (congrArg Additive.ofMul (hzsec σ))
  have hwc : w ∈ groupCohomology.cocycles₁
      (relativeIdeleClassRepresentation F L ⊗ latticeRepresentation F L U) := by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro g h
    have hmul : z.val (sec (g * h)) = z.val (sec g) * classAction U (sec g) (z.val (sec h)) :=
      (eq_of_restrictNormalHom_eq L₁.toIntermediateField L.toIntermediateField hL₁L hL₁
        (by simp only [map_mul, hsec])).trans (z.property (sec g) (sec h))
    apply tensorValue_injective U L.toIntermediateField hs
    rw [map_add, tensorValue_rho U L hs g (sec g) (hsecc g), hw (g * h), hw h, hw g, toMul_ofMul,
      hmul, ofMul_mul, add_comm]
  obtain ⟨a, ha⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (K := F) (E := L)
    (fundamentalClasses F L)
  choose b hb using fun p => QuotientGroup.mk_surjective (a p)
  have : Module.Free (ULift.{u} ℤ) (latticeRepresentation F L U) :=
    latticeRepresentation_free F L U hs
  have : Module.Finite (ULift.{u} ℤ) (latticeRepresentation F L U) :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F L U hs
  obtain ⟨-, e, he, -⟩ := finiteTensor Tate.freeTensorCup Tate.normZeroCocycle (L ≃ₐ[F] L)
    (relativeIdeleClassRepresentation F L) (latticeRepresentation F L U) _
    (isTateClass_toCocycle₂ L.toIntermediateField a ha)
  obtain ⟨ξ, hξ⟩ := e.surjective (groupCohomology.H1π _ ⟨w, hwc⟩)
  obtain ⟨x, hx⟩ := Representation.Coinvariants.mk_surjective _ ξ.val
  obtain ⟨hx0, z', hz', hze⟩ := he (NormalizedTwoCocycle.toCocycle₂ a) rfl ξ x hx
  rw [hξ] at hze
  obtain ⟨v, hv⟩ := (groupCohomology.H1π_eq_iff z' ⟨w, hwc⟩).mp hze
  refine ⟨cocharacterLattice.towerExtension F L (AlgebraicClosure F) U x, ?_⟩
  rw [tateMap_eq U hT hA (tateImage_of_level U L.toIntermediateField hs x hx0 a ha b hb)]
  refine lcClass_tateCocycle_eq_of_sub U L.toIntermediateField hs x hx0 a b hb z hz w hzw v
    (fun g => ?_) _
  have h1 := congrFun hv g
  have h2 := congrFun hz' g
  rw [← h2]
  exact h1.symm

/-- The Tate–Nakayama map as an additive map on cocharacters. -/
def tateAddHom (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) :
    X U →+ Additive (First U) :=
  AddMonoidHom.mk' (fun ν => Additive.ofMul (tateMap U hT hA ν)) fun ν ν' => by
    rw [tateMap_add, ofMul_mul]

private def descend {G M A : Type*} [Group G] [AddCommGroup M] [CommGroup A]
    (ρ : Representation ℤ G M) (f : M →+ Additive A) (hf : ∀ g x, f (ρ g x) = f x) :
    Multiplicative ρ.Coinvariants →* A :=
  AddMonoidHom.toMultiplicativeLeft
    (Representation.Coinvariants.lift ρ f.toIntLinearMap
      (fun g => LinearMap.ext (hf g))).toAddMonoidHom

/-- The Tate–Nakayama homomorphism `X_*(U)_Γ → H¹(F, C(U))`, the descent of `tateMap` to the
Galois coinvariants. -/
def tateHom (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) : Quot U →* First U :=
  descend (latticeAction U) (tateAddHom U hT hA) fun σ ν =>
    congrArg Additive.ofMul (tateMap_galois U hT hA σ ν)

theorem tateHom_coinvariant (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) (ν : X U) :
    tateHom U hT hA (coinvariant U (Multiplicative.ofAdd ν)) = tateMap U hT hA ν :=
  rfl

theorem tateHom_injective (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) :
    Function.Injective (tateHom U hT hA) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  obtain ⟨ν, hν⟩ := Representation.Coinvariants.mk_surjective (latticeAction U)
    (Multiplicative.toAdd q)
  have e : coinvariant U (Multiplicative.ofAdd ν) = q := congrArg Multiplicative.ofAdd hν
  subst e
  rw [tateHom_coinvariant] at hq
  exact congrArg Multiplicative.ofAdd (mk_eq_zero_of_tateMap_eq_one U hT hA ν hq)

theorem tateHom_surjective (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) :
    Function.Surjective (tateHom U hT hA) := fun c => by
  obtain ⟨ν, hν⟩ := exists_tateMap_eq U hT hA c
  exact ⟨coinvariant U (Multiplicative.ofAdd ν), hν⟩

/-- The normalized global Tate–Nakayama isomorphism for an anisotropic torus. -/
theorem tate (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) : Tate U := by
  refine ⟨finite_quot U hT hA, MulEquiv.ofBijective (tateHom U hT hA)
    ⟨tateHom_injective U hT hA, tateHom_surjective U hT hA⟩, fun ν c => ?_, fun e he => ?_⟩
  · exact (tateImage_iff U hT hA ν c).symm
  · apply MulEquiv.ext
    intro q
    obtain ⟨ν, hν⟩ := Representation.Coinvariants.mk_surjective (latticeAction U)
      (Multiplicative.toAdd q)
    have e' : coinvariant U (Multiplicative.ofAdd ν) = q := congrArg Multiplicative.ofAdd hν
    subst e'
    exact (he ν _).mpr (tateImage_tateMap U hT hA ν)

end Langlands.Stabilization.TwistedElliptic.Adelic
