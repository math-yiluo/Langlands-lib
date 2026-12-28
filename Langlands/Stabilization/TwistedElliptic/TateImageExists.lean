import Langlands.Stabilization.TwistedElliptic.TateCocycle
import Langlands.Endoscopy.Rigid.AnisotropicTorusH2
import Langlands.Geometry.Building.KPZeroDatumConstruction
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence

/-! # Every cocharacter has a Tate–Nakayama image -/

noncomputable section

open _root_.CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Global GroupScheme ClassFieldTheory.Global

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance] relativeIdeleClassAction

variable {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))

/-- For an anisotropic torus split by a finite Galois `L ⊆ F̄`, every cocharacter over `L`
has norm zero. -/
theorem sum_galoisRepresentation_eq_zero (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U)) :
    (∑ g : L ≃ₐ[F] L, cocharacterLattice.galoisRepresentation F L U g x) = 0 := by
  set y := ∑ g : L ≃ₐ[F] L, cocharacterLattice.galoisRepresentation F L U g x with hy
  have hfix : ∀ g : L ≃ₐ[F] L, cocharacterLattice.galoisRepresentation F L U g y = y := by
    intro g
    rw [hy, map_sum]
    exact Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _
      (fun h => by rw [map_mul, Module.End.mul_apply])
  have h0 : cocharacterLattice.towerExtension F L (AlgebraicClosure F) U y = 0 :=
    Endoscopy.Rigid.AnisotropicTorusH2.cocharacter_eq_zero_of_fixed F (AlgebraicClosure F) U hT hA
      _ (fun σ => by
        rw [← cocharacterLattice.towerExtension_galois F L (AlgebraicClosure F) U hs
          (σ.restrictNormal L) σ (fun e => (AlgEquiv.restrictNormal_commutes σ L e).symm) y,
          hfix])
  exact (cocharacterLattice.towerExtension_bijective F L (AlgebraicClosure F) U hs).1
    (h0.trans (map_zero _).symm)

/-- Every cocharacter of an anisotropic torus over `F̄` lies in the domain of `TateImage`. -/
theorem exists_tateImage_of_cocharacter (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) (ν : X U) :
    ∃ c, TateImage U ν c := by
  classical
  obtain ⟨L, hfin, hgal, hsplit⟩ :=
    Geometry.Building.exists_finiteGaloisSplittingField_inside (AlgebraicClosure F) U.toGrp hT
  have hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp := hsplit
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨x, hxν⟩ := (cocharacterLattice.towerExtension_bijective F L (AlgebraicClosure F) U hs).2 ν
  have hx := sum_galoisRepresentation_eq_zero U hT hA L hs x
  obtain ⟨a, ha⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (K := F) (E := L)
    (fundamentalClasses F L)
  choose b hb using fun p => QuotientGroup.mk_surjective (a p)
  have hz : IsLocallyConstant (tateCocycle U L hs x hx a b hb).val :=
    (isLocallyConstant_restrictNormal L).comp (tateCochain U L x b)
  exact ⟨_, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hgal,
    inferInstance, hs, x, a, b, hxν, hx, ha, hb, tateCocycle U L hs x hx a b hb, hz, rfl,
    fun σ => rfl⟩

/-- The cocharacter coinvariants of an anisotropic torus are finite. -/
theorem finite_quot (hT : IsTorus U.toGrp) (hA : IsAnisotropic U.toGrp) : Finite (Quot U) := by
  classical
  obtain ⟨L, hfin, hgal, hsplit⟩ :=
    Geometry.Building.exists_finiteGaloisSplittingField_inside (AlgebraicClosure F) U.toGrp hT
  have hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp := hsplit
  have hsF : IsSplitTorus ((CommGroupScheme.baseChange
      (algebraBaseMap F (AlgebraicClosure F))).obj U).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := AlgebraicClosure F) U hT
  have : Module.Finite ℤ (X U) := hsF.finite_cocharacterLattice
  have : Module.Finite ℤ (Representation.Coinvariants (latticeAction U)) :=
    Module.Finite.of_surjective (Representation.Coinvariants.mk (latticeAction U))
      (Representation.Coinvariants.mk_surjective _)
  have htor : Module.IsTorsion ℤ (Representation.Coinvariants (latticeAction U)) := by
    intro m
    obtain ⟨ν, rfl⟩ := Representation.Coinvariants.mk_surjective _ m
    obtain ⟨x, rfl⟩ :=
      (cocharacterLattice.towerExtension_bijective F L (AlgebraicClosure F) U hs).2 ν
    have hx := sum_galoisRepresentation_eq_zero U hT hA L hs x
    choose lift hlift using
      AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L) (E := AlgebraicClosure F)
    have hg : ∀ g : L ≃ₐ[F] L,
        Representation.Coinvariants.mk (latticeAction U)
            (cocharacterLattice.towerExtension F L (AlgebraicClosure F) U
              (cocharacterLattice.galoisRepresentation F L U g x)) =
          Representation.Coinvariants.mk (latticeAction U)
            (cocharacterLattice.towerExtension F L (AlgebraicClosure F) U x) := by
      intro g
      have h : ∀ e : L, lift g (algebraMap L (AlgebraicClosure F) e) =
          algebraMap L (AlgebraicClosure F) (g e) := by
        intro e
        have := AlgEquiv.restrictNormal_commutes (lift g) L e
        rw [show (lift g).restrictNormal L = g from hlift g] at this
        exact this.symm
      rw [cocharacterLattice.towerExtension_galois F L (AlgebraicClosure F) U hs g (lift g) h x]
      exact Representation.Coinvariants.mk_self_apply _ _ _
    refine ⟨⟨(Fintype.card (L ≃ₐ[F] L) : ℤ),
      mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast Fintype.card_ne_zero)⟩, ?_⟩
    change ((Fintype.card (L ≃ₐ[F] L) : ℕ) : ℤ) • Representation.Coinvariants.mk (latticeAction U)
      (cocharacterLattice.towerExtension F L (AlgebraicClosure F) U x) = 0
    rw [Nat.cast_smul_eq_nsmul ℤ, ← Finset.card_univ, ← Finset.sum_const]
    calc ∑ _g : L ≃ₐ[F] L, Representation.Coinvariants.mk (latticeAction U)
          (cocharacterLattice.towerExtension F L (AlgebraicClosure F) U x)
        = ∑ g : L ≃ₐ[F] L, Representation.Coinvariants.mk (latticeAction U)
          (cocharacterLattice.towerExtension F L (AlgebraicClosure F) U
            (cocharacterLattice.galoisRepresentation F L U g x)) :=
          Finset.sum_congr rfl (fun g _ => (hg g).symm)
      _ = 0 := by rw [← map_sum, ← map_sum, hx, map_zero, map_zero]
  have : Finite (Representation.Coinvariants (latticeAction U)) :=
    Module.finite_of_fg_torsion _ htor
  exact inferInstanceAs (Finite (Multiplicative (Representation.Coinvariants (latticeAction U))))

end Langlands.Stabilization.TwistedElliptic.Adelic
