import Langlands.TraceFormula.IsotypicTwistPermutation
import Langlands.TraceFormula.QuotientTwistIsometry
import Langlands.TraceFormula.CanonicalCompactTwistedTraceExpansion
import Langlands.TraceFormula.CanonicalCompactL2Decomposition

/-! # Twisted traces on the isotypic components of a compact canonical quotient -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.TraceFormula

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "H" => AdelicGroupPoints F G
local notation "ΓC" => canonicalRationalSubgroup F G
local notation "νC" => canonicalMeasure F G
local notation "L2" => Lp ℂ 2 (canonicalMeasure F G)
local notation "Rb" => canonicalL2BoundedRightAction hG

/-- The canonical integrated action `R(f) = ∫ f(g) R(g) dg` maps every closed subspace
invariant under the right regular representation into itself. -/
theorem canonicalIntegratedAction_mem_of_invariant {Q : Submodule ℂ L2}
    (hQc : IsClosed (Q : Set L2)) (hQi : ∀ g, ∀ x ∈ Q, Rb g x ∈ Q)
    (f : H → ℂ) (hf : Integrable f (Measure.haar : Measure H)) {x : L2} (hx : x ∈ Q) :
    canonicalIntegratedAction F G hG f hf x ∈ Q := by
  rw [L2Factorization.canonicalIntegratedAction_apply, ← hQc.submodule_topologicalClosure_eq,
    ← Submodule.orthogonal_orthogonal_eq_closure]
  intro y hy
  by_cases hint : Integrable (fun g => f g • Rb g x) (Measure.haar : Measure H)
  · have hzero : ∀ g, inner ℂ y (f g • Rb g x) = 0 := fun g => by
      rw [inner_smul_right, (Submodule.mem_orthogonal' Q y).mp hy _ (hQi g x hx), mul_zero]
    change inner ℂ y (∫ g, f g • Rb g x ∂Measure.haar) = 0
    rw [← integral_inner hint]
    simp only [hzero, integral_zero]
  · change inner ℂ y (∫ g, f g • Rb g x ∂Measure.haar) = 0
    rw [integral_undef hint, inner_zero_right]

section Twist

variable (θ : AdelicGroupPoints F G ≃ₜ* AdelicGroupPoints F G)
  (hN : ∀ x : AdelicGroupPoints F G, θ x ∈ normOneSubgroup F G ↔ x ∈ normOneSubgroup F G)
  (hC : ∀ x : AdelicGroupPoints F G,
    θ x ∈ canonicalRationalSubgroup F G ↔ x ∈ canonicalRationalSubgroup F G)
  (hR : ∀ x : normOneSubgroup F G,
    subgroupAutomorphism (normOneSubgroup F G) θ hN x ∈ rationalNormOneSubgroup F G ↔
      x ∈ rationalNormOneSubgroup F G)
  (hθν : MeasurePreserving
    (quotientAutomorphism (rationalNormOneSubgroup F G)
      (subgroupAutomorphism (normOneSubgroup F G) θ hN) hR).symm
    (normOneRationalQuotientHaarMeasure F G) (normOneRationalQuotientHaarMeasure F G))

/-- The twist `I_θ φ = φ ∘ θ⁻¹` on the canonical `L²` as a linear isometric equivalence. -/
def canonicalTwistIsometry : L2 ≃ₗᵢ[ℂ] L2 :=
  haveI := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  quotientTwistIsometry ΓC νC θ hC
    (measurePreserving_canonicalQuotientAutomorphism_symm F G hG θ hN hC hR hθν)

theorem canonicalTwistIsometry_apply (φ : L2) :
    canonicalTwistIsometry F G hG θ hN hC hR hθν φ =
      twistOperator ΓC θ hC νC
        (measurePreserving_canonicalQuotientAutomorphism_symm F G hG θ hN hC hR hθν) φ :=
  rfl

/-- The twist intertwines right translation by `g` with right translation by `θ g`. -/
theorem canonicalTwistIsometry_rightAction (g : H) (φ : L2) :
    canonicalTwistIsometry F G hG θ hN hC hR hθν (Rb g φ) =
      Rb (θ g) (canonicalTwistIsometry F G hG θ hN hC hR hθν φ) := by
  have := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  exact quotientTwistIsometry_rightRegular ΓC νC θ hC
    (measurePreserving_canonicalQuotientAutomorphism_symm F G hG θ hN hC hR hθν)
    (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG) g φ

/-- The canonical twisted integrated action is `R(f) ∘ I_θ`. -/
theorem canonicalTwistedIntegratedAction_eq (f : H → ℂ)
    (hf : Integrable f (Measure.haar : Measure H)) :
    canonicalTwistedIntegratedAction F G hG θ hN hC hR hθν f hf =
      canonicalIntegratedAction F G hG f hf ∘L
        ContinuousLinearEquiv.toContinuousLinearMap
          (canonicalTwistIsometry F G hG θ hN hC hR hθν).toContinuousLinearEquiv :=
  ContinuousLinearMap.ext fun _ => rfl

/-- **The twisted trace on a compact canonical quotient as a sum over fixed isotypic
classes.** On a compact canonical quotient, the right regular representation is a Hilbert sum
of irreducible invariant subspaces `A` with finite multiplicities. The twist `I_θ` permutes
the isotypic components `C(b)` by a map `τ` of the classes, the components form a Hilbert sum,
and if `R(f) ∘ I_θ` is trace class its trace is the sum, over the classes fixed by `τ`, of the
traces of its compressions to `C(b)`. -/
theorem canonicalTwistedIntegratedAction_hasSum_isotypic
    (hX : CompactSpace (CanonicalQuotient F G)) (f : H → ℂ)
    (hf : Integrable f (Measure.haar : Measure H))
    (htr : IsTraceClass (canonicalTwistedIntegratedAction F G hG θ hN hC hR hθν f hf)) :
    ∃ (A : Set (Submodule ℂ L2)) (hA : ∀ P ∈ A, IsIrreducibleInvariantSubspace Rb P),
      IsHilbertSum ℂ (fun P : A => ↥P.val) (fun P => P.val.subtypeₗᵢ) ∧
      (∀ P ∈ A, ∀ hP : (∀ g, ∀ x ∈ P, Rb g x ∈ P),
        {Q : Submodule ℂ L2 | Q ∈ A ∧ UnitarilyEquivalentSubspaces Rb P Q hP}.Finite) ∧
      ∃ hClosed : ∀ b, IsClosed (unitaryIsotypicComponent Rb hA b : Set L2),
      ∃ τ : Quotient (irreducibleUnitarySetoid Rb hA) → Quotient (irreducibleUnitarySetoid Rb hA),
        (∀ b, twistImage (canonicalTwistIsometry F G hG θ hN hC hR hθν)
            (unitaryIsotypicComponent Rb hA b) = unitaryIsotypicComponent Rb hA (τ b)) ∧
        letI (b : Quotient (irreducibleUnitarySetoid Rb hA)) :
            CompleteSpace (unitaryIsotypicComponent Rb hA b) := (hClosed b).completeSpace_coe
        IsHilbertSum ℂ (fun b => ↥(unitaryIsotypicComponent Rb hA b))
            (fun b => (unitaryIsotypicComponent Rb hA b).subtypeₗᵢ) ∧
          HasSum (fun b : {b // τ b = b} =>
              operatorTrace (summandCompression (unitaryIsotypicComponent Rb hA b.1)
                (canonicalTwistedIntegratedAction F G hG θ hN hC hR hθν f hf)))
            (operatorTrace (canonicalTwistedIntegratedAction F G hG θ hN hC hR hθν f hf)) := by
  obtain ⟨A, hA, hSum, hMult⟩ := canonicalCompactL2Decomposition hG hX
  have hinner (g : H) (x y : L2) : inner ℂ (Rb g x) (Rb g y) = inner ℂ x y :=
    L2Factorization.inner_Rb F G hG g x y
  let U := canonicalTwistIsometry F G hG θ hN hC hR hθν
  have hU (g : H) (x : L2) : U (Rb g x) = Rb (θ g) (U x) :=
    canonicalTwistIsometry_rightAction F G hG θ hN hC hR hθν g x
  have hX' : ∀ Q : Submodule ℂ L2, IsClosed (Q : Set L2) → (∀ g, ∀ x ∈ Q, Rb g x ∈ Q) →
      ∀ x ∈ Q, canonicalIntegratedAction F G hG f hf x ∈ Q :=
    fun Q hQc hQi x hx => canonicalIntegratedAction_mem_of_invariant F G hG hQc hQi f hf hx
  rw [canonicalTwistedIntegratedAction_eq F G hG θ hN hC hR hθν f hf] at htr ⊢
  obtain ⟨hClosed, τ, hτ, hHilb, hTrace⟩ := hasSum_unitaryIsotypic_twistedTrace Rb
    θ.toMulEquiv U hU hinner hA hSum hMult (canonicalIntegratedAction F G hG f hf) hX' htr
  exact ⟨A, hA, hSum, hMult, hClosed, τ, hτ, hHilb, hTrace⟩

end Twist

end Langlands.TraceFormula
