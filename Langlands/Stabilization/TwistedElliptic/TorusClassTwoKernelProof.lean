import Langlands.Stabilization.TwistedElliptic.TorusClassTwoKernel
import Langlands.Stabilization.TwistedElliptic.TorusClassTwoDualityProof
import Langlands.Cohomology.Profinite.TorsionDual

/-! # Counting the kernel by duality with the character quotient -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme CentralSequence Adelic ClassFieldTheory.Local

universe u

namespace ClassTwo

/-- Descent of a functional annihilating a subgroup to the quotient. -/
def annihilatorEquiv {X : Type*} [AddCommGroup X] (R : AddSubgroup X) :
    {φ : X →+ RationalModIntegers // ∀ x ∈ R, φ x = 0} ≃ (X ⧸ R →+ RationalModIntegers) where
  toFun φ := QuotientAddGroup.lift R φ.1 fun x hx => φ.2 x hx
  invFun ψ := ⟨ψ.comp (QuotientAddGroup.mk' R), fun x hx => by
    simp [(QuotientAddGroup.eq_zero_iff x).2 hx]⟩
  left_inv φ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)
  right_inv ψ := by
    apply AddMonoidHom.ext
    intro q
    induction q using QuotientAddGroup.induction_on
    rfl

/-- Count a subgroup by the vanishing conditions on a perfect dual. -/
theorem card_annihilator {A X : Type*} [Group A] [AddCommGroup X]
    (K : Subgroup A) (e : Additive A ≃+ (X →+ RationalModIntegers)) (R : AddSubgroup X)
    (he : ∀ a, a ∈ K ↔ ∀ x ∈ R, e (.ofMul a) x = 0) (hR : 0 < R.index) :
    Nat.card K = R.index := by
  let : Finite (X ⧸ R) := Nat.finite_of_card_ne_zero hR.ne'
  let E : K ≃ (X ⧸ R →+ RationalModIntegers) :=
    ((Additive.ofMul.trans e.toEquiv).subtypeEquiv he).trans (annihilatorEquiv R)
  exact (Nat.card_congr E).trans
    (ProfiniteCohomology.card_addMonoidHom_rationalModIntegers (X := X ⧸ R))

end ClassTwo

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

theorem torusClassTwoKernel : TorusClassTwoKernelStatement.{u} := by
  intro F _ _ S T hS hT k h
  obtain ⟨e, he⟩ := torusClassTwoDuality F
  refine ClassTwo.card_annihilator (classTwoMap k).onH0.ker (e S hS)
    (characterRestrict k).range (fun a => ?_) h
  rw [MonoidHom.mem_ker]
  constructor
  · rintro ha _ ⟨χ, rfl⟩
    rw [← he S T hS hT k, ha, ofMul_one, map_zero]
    rfl
  · intro ha
    apply Additive.ofMul.injective
    apply (e T hT).injective
    apply AddMonoidHom.ext
    intro χ
    rw [he S T hS hT k, ha _ ⟨χ, rfl⟩, ofMul_one, map_zero]
    rfl

end Langlands.Stabilization.TwistedElliptic
