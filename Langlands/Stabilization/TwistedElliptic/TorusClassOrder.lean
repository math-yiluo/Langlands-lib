import Langlands.Stabilization.TwistedElliptic.CentralPairSequence
import Langlands.Stabilization.TwistedElliptic.CocenterComplex
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.AmbientClassFiniteProof
import Langlands.Stabilization.TwistedElliptic.TorusFixedClassIndexProof
import Langlands.Stabilization.TwistedElliptic.TorusClassTwoKernelProof

/-! # Orders in the class cohomology sequence of three tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.TorusClassOrder

open GroupScheme Adelic KernelLevel CentralSequence CoeffComplex

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] [NumberField F]
    {K B H : CommGroupScheme (Spec (CommRingCat.of F))}
    {k : K.toGrp ⟶ B.toGrp} {π : B.toGrp ⟶ H.toGrp}

/-- The two terms of the class sequence in degrees `-2,-1`. -/
abbrev pair (k : K.toGrp ⟶ B.toGrp) : CoeffComplex (Gal F) where
  A := Classes K
  B := Classes B
  C := PUnit
  α := classAction K
  β := classAction B
  «γ» := 1
  f := classMap k
  g := 1
  naturalF := classMap_action k
  naturalG _ _ := rfl
  complex _ := rfl

private theorem discrete (hK : IsTorus K.toGrp) (hB : IsTorus B.toGrp) :
    (pair k).DiscreteAction :=
  ⟨AdelicCoefficient.isLocallyConstant_classes K hK,
    AdelicCoefficient.isLocallyConstant_classes B hB, fun x => IsLocallyConstant.const x⟩

private theorem first_card (hK : IsTorus K.toGrp) (hB : IsTorus B.toGrp)
    (hH : IsTorus H.toGrp) (h : CentralSequence k π) :
    Nat.card (pair k).firstOnOne.onH0.ker = (fixedClassMap π).range.index := by
  obtain ⟨hi, he, hs⟩ := TorusResolution.TorusQuotient.classes_exact hK hB hH h.1 h.2.2
  let M := (fixedClasses H).comap (classMap π)
  let p : M →* fixedClasses H := ((classMap π).comp M.subtype).codRestrict _ fun x => x.property
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x, hx⟩ := hs y.val
    exact ⟨⟨x, show classMap π x ∈ fixedClasses H from hx.symm ▸ y.property⟩, Subtype.ext hx⟩
  rw [← Subgroup.index_comap_of_surjective (H := (fixedClassMap π).range) hp]
  apply (pair k).first_kernel_card (discrete hK hB) hi M
  · intro b
    change (∀ σ, classAction H σ (classMap π b) = classMap π b) ↔
      ∀ σ, classAction B σ b / b ∈ (classMap k).range
    simp only [← he, map_div, classMap_action, div_eq_one]
  · intro b
    change (∃ y : fixedClasses B, fixedClassMap π y = p b) ↔
      ∃ a : Classes K, b.val / classMap k a ∈ fixedClasses B
    constructor
    · rintro ⟨y, hy⟩
      have eq : classMap π y.val = classMap π b.val := congrArg Subtype.val hy
      obtain ⟨a, ha⟩ := (he (b.val / y.val)).mp (by rw [map_div, eq, div_self'])
      refine ⟨a, ?_⟩
      rw [ha, div_div_cancel]
      exact y.property
    · rintro ⟨a, ha⟩
      refine ⟨⟨_, ha⟩, Subtype.ext ?_⟩
      change classMap π (b.val / classMap k a) = classMap π b.val
      rw [map_div, (he _).mpr ⟨a, rfl⟩, div_one]

/-- Replace the shifted pair by its quotient in degree `-1`. -/
theorem quotient_card (hK : IsTorus K.toGrp) (hB : IsTorus B.toGrp) (hH : IsTorus H.toGrp)
    (hk : IsClosedSubgroup k) (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range k) π) :
    Nat.card (pair k).H0 = Nat.card (H1 (classAction H)) := by
  obtain ⟨hi, he, hs⟩ := TorusResolution.TorusQuotient.classes_exact hK hB hH hk hp
  let φ : (pair k).Map (degreeOne (classAction H)) := {
    a := 1, b := classMap π, c := 1
    actA := fun _ _ => rfl
    actB := classMap_action π
    actC := fun _ _ => rfl
    squareF := fun x => (he _).mpr ⟨x, rfl⟩
    squareG := fun _ => rfl }
  exact Nat.card_congr (Equiv.ofBijective φ.onH0
      (CocenterIntegration.project_bijective φ (discrete hK hB) hi hs he))

/-- The class orders satisfy the exact-sequence identity. Both factors
from the ends of the sequence are expressed as indices. -/
theorem card (hK : IsTorus K.toGrp) (hB : IsTorus B.toGrp) (hH : IsTorus H.toGrp)
    (h : CentralSequence k π) (hl : 0 < characterIndex k) :
    0 < (fixedClassMap π).range.index ∧
    Nat.card (H1 (classAction K)) * Nat.card (H1 (classAction H)) =
      (fixedClassMap π).range.index * Nat.card (H1 (classAction B)) * characterIndex k := by
  have hc := quotient_card hK hB hH h.1 h.2.2
  have ht : Nat.card (pair k).firstOnTwo.onH0.ker = characterIndex k :=
    torusClassTwoKernel F K B hK hB k hl
  rw [← first_card hK hB hH h, ← hc, ← ht]
  have : Finite (H1 (pair k).α) := torusClassH1Finite K hK
  exact ⟨Nat.card_pos, (pair k).pair_card⟩

end Langlands.Stabilization.TwistedElliptic.TorusClassOrder
