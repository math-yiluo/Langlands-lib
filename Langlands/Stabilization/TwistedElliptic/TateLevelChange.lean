import Langlands.Stabilization.TwistedElliptic.TateCochainEnlarge
import Langlands.Stabilization.TwistedElliptic.IdeleClassEvaluation
import Langlands.Stabilization.TwistedElliptic.FundamentalTateProof
import Langlands.Cohomology.Tate.NormZeroInflationProof
import Langlands.ClassFieldTheory.Global.CohomologyMaps
import Langlands.GroupScheme.Rational.NumberFieldTorusCyclotomicSplittingReduction
import Langlands.GroupScheme.Torus.SplitCoverCocycleVanishing

/-! # Changing the splitting field of the norm-zero tensor cocycles -/

noncomputable section

open _root_.CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Global GroupScheme ClassFieldTheory.Global ClassFieldTheory.Local Global.AdelicFunctoriality
  GroupScheme.TorusPointsTensorGalois StarActionFiniteStage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance] relativeIdeleClassAction

variable {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type u) [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  (E' : Type u) [Field E'] [NumberField E'] [Algebra F E']
  [Algebra E' (AlgebraicClosure F)] [IsScalarTower F E' (AlgebraicClosure F)]
  [Algebra E E'] [IsScalarTower F E E'] [IsScalarTower E E' (AlgebraicClosure F)]

omit [NumberField F] [NumberField E] [NumberField E'] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [Algebra E' (AlgebraicClosure F)]
  [IsScalarTower F E' (AlgebraicClosure F)] [IsScalarTower E E' (AlgebraicClosure F)] in
/-- A torus split by `E` is split by any extension `E'` of `E`. -/
theorem isSplitTorus_tower
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp) :
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E')).obj U).toGrp :=
  IsSplitTorus.of_iso (groupTowerIsoOf (algebraBaseMap F E) (algebraBaseMap E E')
    (algebraBaseMap F E') (Lie.algebraBaseMap_tower (k := F) (K := E) (L := E')) U.toGrp)
    (hs.baseChange (algebraBaseMap E E'))

omit [NumberField F] [NumberField E] [NumberField E'] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [Algebra E' (AlgebraicClosure F)]
  [IsScalarTower F E' (AlgebraicClosure F)] [IsScalarTower E E' (AlgebraicClosure F)] in
/-- The extension of cocharacters from `E` to `E'`, for a torus split by `E`, as a linear
equivalence of the cocharacter lattices. -/
def latticeTower
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp) :
    latticeRepresentation F E U ≃ₗ[ULift.{u} ℤ] latticeRepresentation F E' U :=
  ((AddEquiv.ofBijective (cocharacterLattice.towerExtension F E E' U)
    (cocharacterLattice.towerExtension_bijective F E E' U hs)).toIntLinearEquiv).restrictScalars
      (ULift.{u} ℤ)

omit [NumberField F] [NumberField E] [NumberField E'] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [Algebra E' (AlgebraicClosure F)]
  [IsScalarTower F E' (AlgebraicClosure F)] [IsScalarTower E E' (AlgebraicClosure F)] in
theorem latticeTower_apply
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U)) :
    latticeTower U E E' hs x = cocharacterLattice.towerExtension F E E' U x := rfl

/-- Enlarging the field is compatible with the evaluation maps. -/
theorem tensorValue_tower
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    [Normal F E]
    (w : (relativeIdeleClassRepresentation F E ⊗ latticeRepresentation F E U :
      Rep (ULift.{u} ℤ) (E ≃ₐ[F] E))) :
    tensorValue U E' (isSplitTorus_tower U E E' hs) (TensorProduct.map
        (ideleClassInclusionLinear F E E') (latticeTower U E E' hs).toLinearMap w) =
      tensorValue U E hs w := by
  induction w using TensorProduct.inductionOn with
  | tmul c y =>
    obtain ⟨b, rfl⟩ : ∃ b : Ideles E, (Additive.ofMul (QuotientGroup.mk b :
        IdeleClassGroup (𝓞 E) E) : relativeIdeleClassRepresentation F E) = c := by
      obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective
        (Additive.toMul (α := IdeleClassGroup (𝓞 E) E) c)
      exact ⟨b, by rw [hb]; rfl⟩
    let y' : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U) := y
    calc tensorValue U E' (isSplitTorus_tower U E E' hs) (TensorProduct.map
          (ideleClassInclusionLinear F E E') (latticeTower U E E' hs).toLinearMap
          ((Additive.ofMul (QuotientGroup.mk b : IdeleClassGroup (𝓞 E) E) :
            relativeIdeleClassRepresentation F E) ⊗ₜ[ULift.{u} ℤ] y))
        = tensorValue U E' (isSplitTorus_tower U E E' hs)
            ((Additive.ofMul (QuotientGroup.mk (ideleInclusion (K := E) (L := E') b) :
              IdeleClassGroup (𝓞 E') E') : relativeIdeleClassRepresentation F E') ⊗ₜ[ULift.{u} ℤ]
            (cocharacterLattice.towerExtension F E E' U y' : latticeRepresentation F E' U)) := rfl
      _ = Additive.ofMul (ideleValue U E' (cocharacterLattice.towerExtension F E E' U y')
            (ideleInclusion (K := E) (L := E') b)) := tensorValue_tmul U E' _ _ _
      _ = Additive.ofMul (ideleValue U E y' b) :=
            congrArg Additive.ofMul (ideleValue_inclusion U E E' y' b)
      _ = _ := (tensorValue_tmul U E hs b y').symm
  | add w w' hw hw' => rw [map_add, map_add, map_add, hw, hw']

omit [NumberField F] [NumberField E] [NumberField E'] in
/-- Restricting to `E'` and then to `E` is restricting to `E`. -/
theorem restrictNormal_restrictNormal_tower [Normal F E] [Normal F E'] (σ : Gal F) :
    AlgEquiv.restrictNormalHom E (σ.restrictNormal E') = σ.restrictNormal E := by
  ext e
  apply (algebraMap E (AlgebraicClosure F)).injective
  let τ := σ.restrictNormal E'
  calc algebraMap E (AlgebraicClosure F) ((τ.restrictNormal E) e)
      = algebraMap E' (AlgebraicClosure F) (algebraMap E E' ((τ.restrictNormal E) e)) :=
        IsScalarTower.algebraMap_apply E E' (AlgebraicClosure F) _
    _ = algebraMap E' (AlgebraicClosure F) (τ (algebraMap E E' e)) := by
        rw [AlgEquiv.restrictNormal_commutes]
    _ = σ (algebraMap E' (AlgebraicClosure F) (algebraMap E E' e)) :=
        AlgEquiv.restrictNormal_commutes σ E' _
    _ = σ (algebraMap E (AlgebraicClosure F) e) := by
        rw [← IsScalarTower.algebraMap_apply]
    _ = algebraMap E (AlgebraicClosure F) (σ.restrictNormal E e) :=
        (AlgEquiv.restrictNormal_commutes σ E e).symm

/-- The normalized fundamental classes satisfy the inflation law. -/
theorem fundamentalClasses_inflationLaw :
    FundamentalClass.Inflation fundamentalClasses.{u} :=
  (fundamentalClass_exists (fun p _ => (localRelativeClassFormation.{u} p).choose)
    fun p _ => ⟨(localRelativeClassFormation.{u} p).choose_spec.2.1,
      (localRelativeClassFormation.{u} p).choose_spec.1⟩).choose_spec.2.2.1

omit [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [Algebra E' (AlgebraicClosure F)] [IsScalarTower F E' (AlgebraicClosure F)]
  [IsScalarTower E E' (AlgebraicClosure F)] in
/-- The inflation law of the fundamental classes, on the additive cocycles. -/
theorem toCocycle₂_inflation [IsGalois F E] [IsGalois F E']
    (a : RelativeIdeleCocycle F E) (a' : RelativeIdeleCocycle F E')
    (ha : a.cohomologyClass = fundamentalClasses F E)
    (ha' : a'.cohomologyClass = fundamentalClasses F E') :
    ∃ β : (E' ≃ₐ[F] E') → relativeIdeleClassRepresentation F E', ∀ g g' : E' ≃ₐ[F] E',
      ideleClassInclusionLinear F E E' (NormalizedTwoCocycle.toCocycle₂ a
          (AlgEquiv.restrictNormalHom E g, AlgEquiv.restrictNormalHom E g')) =
        Module.finrank E E' • NormalizedTwoCocycle.toCocycle₂ a' (g, g') +
          ((relativeIdeleClassRepresentation F E').ρ g (β g') - β (g * g') + β g) := by
  obtain ⟨c, hc⟩ := fundamentalClasses_inflationLaw F E E' a a' ha ha'
  refine ⟨fun g => Additive.ofMul (c g), fun g g' => ?_⟩
  have h := eq_div_of_mul_eq' (hc g g')
  change Additive.ofMul (ideleClassInclusion (K := E) (L := E')
      (a (AlgEquiv.restrictNormalHom E g, AlgEquiv.restrictNormalHom E g'))) =
    Module.finrank E E' • Additive.ofMul (a' (g, g')) +
      (Additive.ofMul (relativeIdeleClassAut F E' g (c g')) - Additive.ofMul (c (g * g')) +
        Additive.ofMul (c g))
  rw [h, ofMul_div, ofMul_mul, ofMul_mul, ofMul_pow]
  abel

omit [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [Algebra E' (AlgebraicClosure F)] [IsScalarTower F E' (AlgebraicClosure F)]
  [IsScalarTower E E' (AlgebraicClosure F)] in
/-- Enlarging the splitting field from `E` to `E'` changes the norm-zero tensor cocycle of a
norm-zero cocharacter, pushed to `C_{E'} ⊗ X_*(U)`, by a coboundary. -/
theorem normZeroCochain_tower [IsGalois F E] [IsGalois F E']
    [Fintype (E ≃ₐ[F] E)] [Fintype (E' ≃ₐ[F] E')]
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (hx : (∑ g : E ≃ₐ[F] E, cocharacterLattice.galoisRepresentation F E U g x) = 0)
    (a : RelativeIdeleCocycle F E) (a' : RelativeIdeleCocycle F E')
    (ha : a.cohomologyClass = fundamentalClasses F E)
    (ha' : a'.cohomologyClass = fundamentalClasses F E') :
    ∃ v : (relativeIdeleClassRepresentation F E' ⊗ latticeRepresentation F E' U :
        Rep (ULift.{u} ℤ) (E' ≃ₐ[F] E')), ∀ g : E' ≃ₐ[F] E',
      TensorProduct.map (ideleClassInclusionLinear F E E') (latticeTower U E E' hs).toLinearMap
          (Tate.normZeroCochain (relativeIdeleClassRepresentation F E)
            (latticeRepresentation F E U) (NormalizedTwoCocycle.toCocycle₂ a) x
            (AlgEquiv.restrictNormalHom E g)) -
        Tate.normZeroCochain (relativeIdeleClassRepresentation F E')
          (latticeRepresentation F E' U) (NormalizedTwoCocycle.toCocycle₂ a')
          (latticeTower U E E' hs x) g =
        (relativeIdeleClassRepresentation F E' ⊗ latticeRepresentation F E' U).ρ g v - v := by
  have hcard : Fintype.card (E' ≃ₐ[F] E') =
      Module.finrank E E' * Fintype.card (E ≃ₐ[F] E) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank F E E', mul_comm]
  have hι : ∀ (g : E' ≃ₐ[F] E') (c : relativeIdeleClassRepresentation F E),
      ideleClassInclusionLinear F E E'
          ((relativeIdeleClassRepresentation F E).ρ (AlgEquiv.restrictNormalHom E g) c) =
        (relativeIdeleClassRepresentation F E').ρ g (ideleClassInclusionLinear F E E' c) :=
    fun g c => congrArg Additive.ofMul (ideleClassInclusion_relativeIdeleClassAut g _)
  have hτ : ∀ (g : E' ≃ₐ[F] E') (y : latticeRepresentation F E U),
      latticeTower U E E' hs
          ((latticeRepresentation F E U).ρ (AlgEquiv.restrictNormalHom E g) y) =
        (latticeRepresentation F E' U).ρ g (latticeTower U E E' hs y) :=
    fun g y => cocharacterLattice.towerExtension_galois F E E' U hs
      (AlgEquiv.restrictNormalHom E g) g (fun e => (AlgEquiv.restrictNormal_commutes g E e).symm) y
  have htate : Tate.IsTateClass (relativeIdeleClassRepresentation F E')
      (groupCohomology.H2π _ (NormalizedTwoCocycle.toCocycle₂ a')) := by
    have h := fundamentalTate F E'
    rw [← ha'] at h
    exact h
  obtain ⟨β, hβ⟩ := toCocycle₂_inflation E E' a a' ha ha'
  exact Tate.inflateNormZero (AlgEquiv.restrictNormalHom E)
    (AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) (E := E')) (Module.finrank E E')
    hcard (relativeIdeleClassRepresentation F E) (relativeIdeleClassRepresentation F E')
    (latticeRepresentation F E U) (latticeRepresentation F E' U)
    (latticeRepresentation_free F E' U (isSplitTorus_tower U E E' hs))
    (NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E' U
      (isSplitTorus_tower U E E' hs))
    (ideleClassInclusionLinear F E E') (latticeTower U E E' hs) hι hτ
    (NormalizedTwoCocycle.toCocycle₂ a) (NormalizedTwoCocycle.toCocycle₂ a') htate ⟨β, hβ⟩ x hx

end Langlands.Stabilization.TwistedElliptic.Adelic
