import Langlands.Stabilization.TwistedElliptic.IdeleClassEvaluation
import Langlands.Cohomology.Tate.NormZeroCocycleProof

/-! # The inflated Tate cochain is a locally constant cocycle -/

noncomputable section

open _root_.CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Global GroupScheme ClassFieldTheory.Global GroupScheme.TorusPointsTensorGalois

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance] relativeIdeleClassAction

variable {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type u) [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [IsGalois F E] [Fintype (E ≃ₐ[F] E)]

/-- For a torus split by `E` and a norm-zero cocharacter, the Tate cochain inflated to the
absolute Galois group satisfies the cocycle identity. -/
theorem tateCochain_mul
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (hx : (∑ g : E ≃ₐ[F] E, cocharacterLattice.galoisRepresentation F E U g x) = 0)
    (a : RelativeIdeleCocycle F E) (b : (E ≃ₐ[F] E) × (E ≃ₐ[F] E) → Ideles E)
    (hb : ∀ p, QuotientGroup.mk (b p) = a p) (σ τ : Gal F) :
    tateCochain U E x b ((σ * τ).restrictNormal E) =
      tateCochain U E x b (σ.restrictNormal E) * σ • tateCochain U E x b (τ.restrictNormal E) := by
  have hcoc := (Tate.normZeroCocycle (relativeIdeleClassRepresentation F E)
    (latticeRepresentation F E U) (NormalizedTwoCocycle.toCocycle₂ a) x hx).1
  have h := congrArg (tensorValue U E hs)
    ((groupCohomology.mem_cocycles₁_iff _).mp hcoc (σ.restrictNormal E) (τ.restrictNormal E))
  have hm : (σ * τ).restrictNormal E = σ.restrictNormal E * τ.restrictNormal E :=
    map_mul (AlgEquiv.restrictNormalHom E) σ τ
  rw [map_add, tensorValue_rho U E hs (σ.restrictNormal E) σ
      (fun e => (AlgEquiv.restrictNormal_commutes σ E e).symm),
    tensorValue_normZero U E hs a b hb, tensorValue_normZero U E hs a b hb,
    tensorValue_normZero U E hs a b hb, ← hm] at h
  have h3 := congrArg Additive.toMul h
  simp only [toMul_add, toMul_ofMul] at h3
  rw [h3, mul_comm]
  rfl

/-- The inflated Tate cochain as a cocycle of the absolute Galois group. -/
def tateCocycle
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (hx : (∑ g : E ≃ₐ[F] E, cocharacterLattice.galoisRepresentation F E U g x) = 0)
    (a : RelativeIdeleCocycle F E) (b : (E ≃ₐ[F] E) × (E ≃ₐ[F] E) → Ideles E)
    (hb : ∀ p, QuotientGroup.mk (b p) = a p) :
    Endoscopy.TwistedConjugacy.Cocycle (Gal F) (Classes U) :=
  ⟨fun σ => tateCochain U E x b (σ.restrictNormal E), tateCochain_mul U E hs x hx a b hb⟩

end Langlands.Stabilization.TwistedElliptic.Adelic

namespace Langlands.Stabilization.TwistedElliptic.Adelic

universe v

/-- Restriction to a finite Galois intermediate field of `F̄/F` is locally constant. -/
theorem isLocallyConstant_restrictNormal {F : Type v} [Field F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L] :
    IsLocallyConstant (fun σ : Gal F => σ.restrictNormal L) :=
  (IsLocallyConstant.iff_continuous _).mpr (InfiniteGalois.restrictNormalHom_continuous L)

end Langlands.Stabilization.TwistedElliptic.Adelic
