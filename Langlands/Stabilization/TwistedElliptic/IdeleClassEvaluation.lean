import Langlands.Stabilization.TwistedElliptic.IdeleValueAlgebra
import Langlands.Cohomology.Tate.NormZeroCocycle

/-! # Evaluation of idele classes tensor cocharacters -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Global GroupScheme ClassFieldTheory.Global Global.AdelicFunctoriality
  GroupScheme.TorusPointsTensorGalois

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance] relativeIdeleClassAction

variable {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type u) [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

/-- For a torus split by `E`, the value on idele classes is additive in the cocharacter. -/
theorem ideleClassValue_add
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (x y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (c : IdeleClassGroup (𝓞 E) E) :
    ideleClassValue U E (x + y) c = ideleClassValue U E x c * ideleClassValue U E y c := by
  induction c using QuotientGroup.induction_on with
  | H b => exact ideleValue_add U E hs x y b

/-- The evaluation pairing of idele classes with cocharacters. -/
def evalPairing
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp) :
    relativeIdeleClassRepresentation F E →+ latticeRepresentation F E U →+
      Additive (Classes U) :=
  AddMonoidHom.mk' (fun c => AddMonoidHom.mk'
      (fun x => Additive.ofMul (ideleClassValue U E x (Additive.toMul c))) (fun x y => by
        change Additive.ofMul (ideleClassValue U E (x + y) (Additive.toMul c)) = _
        rw [ideleClassValue_add U E hs, ofMul_mul]))
    (fun c c' => by
      ext x
      change Additive.ofMul (ideleClassValue U E x
        (Additive.toMul (α := IdeleClassGroup (𝓞 E) E) c *
          Additive.toMul (α := IdeleClassGroup (𝓞 E) E) c')) = _
      rw [map_mul, ofMul_mul]
      rfl)

/-- The evaluation map `C_E ⊗ X_*(U_E) → Classes U` for a torus split by `E`. -/
def tensorValue
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp) :
    (relativeIdeleClassRepresentation F E ⊗ latticeRepresentation F E U :
      Rep (ULift.{u} ℤ) (E ≃ₐ[F] E)) →+ Additive (Classes U) :=
  TensorProduct.liftAddHom (evalPairing U E hs) (fun r m n => by
    obtain ⟨k⟩ := r
    change evalPairing U E hs (k • m) n = evalPairing U E hs m (k • n)
    rw [map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply])

theorem tensorValue_tmul
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (b : Ideles E)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U)) :
    tensorValue U E hs ((Additive.ofMul (QuotientGroup.mk b : IdeleClassGroup (𝓞 E) E) :
        relativeIdeleClassRepresentation F E) ⊗ₜ[ULift.{u} ℤ]
        (x : latticeRepresentation F E U)) =
      Additive.ofMul (ideleValue U E x b) :=
  TensorProduct.liftAddHom_tmul _ _ _ _

/-- The evaluation map is equivariant: `σ ∈ Gal(E/F)` acts on the value through any absolute
Galois element `s` restricting to `σ`. -/
theorem tensorValue_rho
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (σ : E ≃ₐ[F] E) (s : Gal F)
    (hσ : ∀ a : E, s (algebraMap E (AlgebraicClosure F) a) =
      algebraMap E (AlgebraicClosure F) (σ a))
    (w : (relativeIdeleClassRepresentation F E ⊗ latticeRepresentation F E U :
      Rep (ULift.{u} ℤ) (E ≃ₐ[F] E))) :
    tensorValue U E hs ((relativeIdeleClassRepresentation F E ⊗
        latticeRepresentation F E U).ρ σ w) =
      Additive.ofMul (classAction U s (Additive.toMul (tensorValue U E hs w))) := by
  induction w using TensorProduct.inductionOn with
  | tmul c y =>
    obtain ⟨b, rfl⟩ : ∃ b : Ideles E, (Additive.ofMul (QuotientGroup.mk b :
        IdeleClassGroup (𝓞 E) E) : relativeIdeleClassRepresentation F E) = c := by
      obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective
        (Additive.toMul (α := IdeleClassGroup (𝓞 E) E) c)
      exact ⟨b, by rw [hb]; rfl⟩
    let y' : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U) := y
    calc tensorValue U E hs ((relativeIdeleClassRepresentation F E ⊗
          latticeRepresentation F E U).ρ σ ((Additive.ofMul (QuotientGroup.mk b :
            IdeleClassGroup (𝓞 E) E) : relativeIdeleClassRepresentation F E) ⊗ₜ[ULift.{u} ℤ] y))
        = tensorValue U E hs ((Additive.ofMul (QuotientGroup.mk (ideleEquiv σ.toRingEquiv b) :
            IdeleClassGroup (𝓞 E) E) : relativeIdeleClassRepresentation F E) ⊗ₜ[ULift.{u} ℤ]
            (cocharacterLattice.galoisRepresentation F E U σ y' :
              latticeRepresentation F E U)) := rfl
      _ = Additive.ofMul (ideleValue U E (cocharacterLattice.galoisRepresentation F E U σ y')
            (ideleEquiv σ.toRingEquiv b)) := tensorValue_tmul U E hs _ _
      _ = Additive.ofMul (classAction U s (ideleValue U E y' b)) :=
            congrArg Additive.ofMul (ideleValue_semilinear U E σ s hσ y' b)
      _ = _ := by rw [tensorValue_tmul U E hs b y']; rfl
  | add w w' hw hw' =>
    rw [map_add, map_add, hw, hw', map_add, toMul_add, map_mul, ofMul_mul]

/-- The evaluation of the norm-zero tensor cochain is the Tate cochain. -/
theorem tensorValue_normZero
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    [Fintype (E ≃ₐ[F] E)] (a : RelativeIdeleCocycle F E)
    (b : (E ≃ₐ[F] E) × (E ≃ₐ[F] E) → Ideles E) (hb : ∀ p, QuotientGroup.mk (b p) = a p)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (g : E ≃ₐ[F] E) :
    tensorValue U E hs (Tate.normZeroCochain (relativeIdeleClassRepresentation F E)
        (latticeRepresentation F E U) (NormalizedTwoCocycle.toCocycle₂ a) x g) =
      Additive.ofMul (tateCochain U E x b g) := by
  rw [Tate.normZeroCochain, map_sum, tateCochain, ofMul_prod]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [NormalizedTwoCocycle.toCocycle₂_apply, ← hb (g, t)]
  exact tensorValue_tmul U E hs (b (g, t)) _

end Langlands.Stabilization.TwistedElliptic.Adelic
