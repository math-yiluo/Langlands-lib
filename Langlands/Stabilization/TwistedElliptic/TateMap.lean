import Langlands.Stabilization.TwistedElliptic.TateImageUnique
import Langlands.Endoscopy.LocalDuality.FiniteTensorProof
import Langlands.Cohomology.Tate.FreeTensorCupProof

/-! # The Tate–Nakayama map on cocharacters -/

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

section Level

variable (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
  [NumberField L]

/-- A `TateImage` witness at a finite Galois intermediate field splitting `U`. -/
theorem tateImage_of_level
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U))
    (hx : (∑ g : L ≃ₐ[F] L, cocharacterLattice.galoisRepresentation F L U g x) = 0)
    (a : RelativeIdeleCocycle F L) (ha : a.cohomologyClass = fundamentalClasses F L)
    (b : (L ≃ₐ[F] L) × (L ≃ₐ[F] L) → Ideles L) (hb : ∀ p, QuotientGroup.mk (b p) = a p) :
    TateImage U (cocharacterLattice.towerExtension F L (AlgebraicClosure F) U x)
      (lcClass (tateCocycle U L hs x hx a b hb)
        ((isLocallyConstant_restrictNormal L).comp (tateCochain U L x b))) :=
  ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hs, x, a, b, rfl, hx, ha, hb, tateCocycle U L hs x hx a b hb,
    (isLocallyConstant_restrictNormal L).comp (tateCochain U L x b), rfl, fun _ => rfl⟩

omit [IsGalois F L] in
/-- The Tate cochain is multiplicative in the cocharacter for a torus split by `L`. -/
theorem tateCochain_add
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp)
    (x x' : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U))
    (b : (L ≃ₐ[F] L) × (L ≃ₐ[F] L) → Ideles L) (g : L ≃ₐ[F] L) :
    tateCochain U L (x + x') b g = tateCochain U L x b g * tateCochain U L x' b g := by
  simp only [tateCochain, map_add, ideleValue_add U L hs, Finset.prod_mul_distrib]

/-- Norm-zero tensor cocycles that differ by a coboundary give the same class. -/
theorem lcClass_tateCocycle_eq
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp)
    (x x' : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U))
    (hx : (∑ g : L ≃ₐ[F] L, cocharacterLattice.galoisRepresentation F L U g x) = 0)
    (hx' : (∑ g : L ≃ₐ[F] L, cocharacterLattice.galoisRepresentation F L U g x') = 0)
    (a : RelativeIdeleCocycle F L)
    (b : (L ≃ₐ[F] L) × (L ≃ₐ[F] L) → Ideles L) (hb : ∀ p, QuotientGroup.mk (b p) = a p)
    (v : (relativeIdeleClassRepresentation F L ⊗ latticeRepresentation F L U :
      Rep (ULift.{u} ℤ) (L ≃ₐ[F] L)))
    (hv : ∀ g, Tate.normZeroCochain (relativeIdeleClassRepresentation F L)
          (latticeRepresentation F L U) (NormalizedTwoCocycle.toCocycle₂ a) x g -
        Tate.normZeroCochain (relativeIdeleClassRepresentation F L)
          (latticeRepresentation F L U) (NormalizedTwoCocycle.toCocycle₂ a) x' g =
        (relativeIdeleClassRepresentation F L ⊗ latticeRepresentation F L U).ρ g v - v)
    (hz : IsLocallyConstant (tateCocycle U L hs x hx a b hb).val)
    (hz' : IsLocallyConstant (tateCocycle U L hs x' hx' a b hb).val) :
    lcClass (tateCocycle U L hs x hx a b hb) hz = lcClass (tateCocycle U L hs x' hx' a b hb) hz' := by
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨(Additive.toMul (tensorValue U L hs v))⁻¹, fun σ => ?_⟩
  have h := congrArg (tensorValue U L hs) (hv (σ.restrictNormal L))
  rw [map_sub, map_sub, tensorValue_normZero U L hs a b hb, tensorValue_normZero U L hs a b hb,
    tensorValue_rho U L hs (σ.restrictNormal L) σ
      (fun e => (AlgEquiv.restrictNormal_commutes σ L e).symm)] at h
  change tateCochain U L x' b (σ.restrictNormal L) = _ * tateCochain U L x b (σ.restrictNormal L) * _
  set t := tateCochain U L x b (σ.restrictNormal L)
  set t' := tateCochain U L x' b (σ.restrictNormal L)
  set m := Additive.toMul (tensorValue U L hs v)
  have hsm : σ • m = classAction U σ m := rfl
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, smul_inv', inv_inv]
  rw [hsm]
  rw [show Additive.ofMul t' = Additive.ofMul t - (Additive.ofMul t - Additive.ofMul t') by abel,
    h]
  abel

/-- Conjugating a norm-zero cocharacter changes its norm-zero tensor cocycle by a coboundary
(finite Tate–Nakayama). -/
theorem normZeroCochain_galois_sub
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U))
    (hx : (∑ g : L ≃ₐ[F] L, cocharacterLattice.galoisRepresentation F L U g x) = 0)
    (a : RelativeIdeleCocycle F L) (ha : a.cohomologyClass = fundamentalClasses F L)
    (k : L ≃ₐ[F] L) :
    ∃ v : (relativeIdeleClassRepresentation F L ⊗ latticeRepresentation F L U :
        Rep (ULift.{u} ℤ) (L ≃ₐ[F] L)), ∀ g,
      Tate.normZeroCochain (relativeIdeleClassRepresentation F L)
          (latticeRepresentation F L U) (NormalizedTwoCocycle.toCocycle₂ a)
          (cocharacterLattice.galoisRepresentation F L U k x) g -
        Tate.normZeroCochain (relativeIdeleClassRepresentation F L)
          (latticeRepresentation F L U) (NormalizedTwoCocycle.toCocycle₂ a) x g =
        (relativeIdeleClassRepresentation F L ⊗ latticeRepresentation F L U).ρ g v - v := by
  classical
  have : Module.Free (ULift.{u} ℤ) (latticeRepresentation F L U) := latticeRepresentation_free F L U hs
  have : Module.Finite (ULift.{u} ℤ) (latticeRepresentation F L U) :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F L U hs
  have htate : Tate.IsTateClass (relativeIdeleClassRepresentation F L)
      (groupCohomology.H2π _ (NormalizedTwoCocycle.toCocycle₂ a)) := by
    have h := fundamentalTate F L
    rw [← ha] at h
    exact h
  obtain ⟨-, e, he, -⟩ := finiteTensor Tate.freeTensorCup Tate.normZeroCocycle (L ≃ₐ[F] L)
    (relativeIdeleClassRepresentation F L) (latticeRepresentation F L U) _ htate
  have hcl := he (NormalizedTwoCocycle.toCocycle₂ a) rfl
  have htor : Representation.Coinvariants.mk (integralAction (latticeRepresentation F L U)) x ∈
      Submodule.torsion ℤ (Representation.Coinvariants
        (integralAction (latticeRepresentation F L U))) := by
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
  obtain ⟨-, z, hz, hze⟩ := hcl ⟨_, htor⟩ x rfl
  obtain ⟨-, z', hz', hze'⟩ := hcl ⟨_, htor⟩ (cocharacterLattice.galoisRepresentation F L U k x)
    (Representation.Coinvariants.mk_self_apply _ k x)
  have h := (groupCohomology.H1π_eq_iff z' z).mp (hze'.trans hze.symm)
  obtain ⟨v, hv⟩ := h
  refine ⟨v, fun g => ?_⟩
  have hg := congrFun hv g
  rw [← hz, ← hz']
  exact hg.symm

end Level

/-- The Tate–Nakayama map on cocharacters: the unique class in the graph `TateImage`. -/
def tateMap (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) (ν : X U) : First U :=
  (exists_tateImage_of_cocharacter U hT hA ν).choose

theorem tateImage_tateMap (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) (ν : X U) :
    TateImage U ν (tateMap U hT hA ν) :=
  (exists_tateImage_of_cocharacter U hT hA ν).choose_spec

theorem tateMap_eq (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) {ν : X U} {c : First U}
    (h : TateImage U ν c) : tateMap U hT hA ν = c :=
  tateImage_unique U ν _ _ (tateImage_tateMap U hT hA ν) h

theorem tateImage_iff (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) (ν : X U) (c : First U) :
    TateImage U ν c ↔ tateMap U hT hA ν = c :=
  ⟨tateMap_eq U hT hA, fun h => h ▸ tateImage_tateMap U hT hA ν⟩

/-- The Tate–Nakayama map is additive. -/
theorem tateMap_add (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) (ν ν' : X U) :
    tateMap U hT hA (ν + ν') = tateMap U hT hA ν * tateMap U hT hA ν' := by
  classical
  obtain ⟨L, hfin, hgal, hsplit⟩ :=
    Geometry.Building.exists_finiteGaloisSplittingField_inside (AlgebraicClosure F) U.toGrp hT
  have hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp := hsplit
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨x, rfl⟩ := (cocharacterLattice.towerExtension_bijective F L (AlgebraicClosure F) U hs).2 ν
  obtain ⟨x', rfl⟩ :=
    (cocharacterLattice.towerExtension_bijective F L (AlgebraicClosure F) U hs).2 ν'
  obtain ⟨a, ha⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (K := F) (E := L)
    (fundamentalClasses F L)
  choose b hb using fun p => QuotientGroup.mk_surjective (a p)
  have hx := sum_galoisRepresentation_eq_zero U hT hA L hs x
  have hx' := sum_galoisRepresentation_eq_zero U hT hA L hs x'
  have hxx := sum_galoisRepresentation_eq_zero U hT hA L hs (x + x')
  rw [tateMap_eq U hT hA (tateImage_of_level U L hs x hx a ha b hb),
    tateMap_eq U hT hA (tateImage_of_level U L hs x' hx' a ha b hb), ← map_add,
    tateMap_eq U hT hA (tateImage_of_level U L hs (x + x') hxx a ha b hb)]
  have hzz : tateCocycle U L hs (x + x') hxx a b hb =
      mulCocycle (tateCocycle U L hs x hx a b hb) (tateCocycle U L hs x' hx' a b hb) :=
    Subtype.ext (funext fun σ => tateCochain_add U L hs x x' b _)
  apply Subtype.ext
  change Quotient.mk _ (tateCocycle U L hs (x + x') hxx a b hb) =
    Quotient.mk _ (mulCocycle (tateCocycle U L hs x hx a b hb) (tateCocycle U L hs x' hx' a b hb))
  rw [hzz]

/-- The Tate–Nakayama map is invariant under the Galois action on cocharacters. -/
theorem tateMap_galois (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) (σ : Gal F)
    (ν : X U) : tateMap U hT hA (latticeAction U σ ν) = tateMap U hT hA ν := by
  classical
  obtain ⟨L, hfin, hgal, hsplit⟩ :=
    Geometry.Building.exists_finiteGaloisSplittingField_inside (AlgebraicClosure F) U.toGrp hT
  have hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp := hsplit
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨x, rfl⟩ := (cocharacterLattice.towerExtension_bijective F L (AlgebraicClosure F) U hs).2 ν
  obtain ⟨a, ha⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (K := F) (E := L)
    (fundamentalClasses F L)
  choose b hb using fun p => QuotientGroup.mk_surjective (a p)
  let k := σ.restrictNormal L
  have hx := sum_galoisRepresentation_eq_zero U hT hA L hs x
  have hkx := sum_galoisRepresentation_eq_zero U hT hA L hs
    (cocharacterLattice.galoisRepresentation F L U k x)
  have hν : latticeAction U σ (cocharacterLattice.towerExtension F L (AlgebraicClosure F) U x) =
      cocharacterLattice.towerExtension F L (AlgebraicClosure F) U
        (cocharacterLattice.galoisRepresentation F L U k x) :=
    (cocharacterLattice.towerExtension_galois F L (AlgebraicClosure F) U hs k σ
      (fun e => (AlgEquiv.restrictNormal_commutes σ L e).symm) x).symm
  rw [hν, tateMap_eq U hT hA (tateImage_of_level U L hs _ hkx a ha b hb),
    tateMap_eq U hT hA (tateImage_of_level U L hs x hx a ha b hb)]
  obtain ⟨v, hv⟩ := normZeroCochain_galois_sub U L hs x hx a ha k
  exact lcClass_tateCocycle_eq U L hs _ x hkx hx a b hb v hv _ _

end Langlands.Stabilization.TwistedElliptic.Adelic
