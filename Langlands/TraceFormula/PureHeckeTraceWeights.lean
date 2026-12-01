import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Extending pure Hecke tests to algebra-valued trace weights -/

noncomputable section

open scoped BigOperators

namespace Langlands.TraceFormula

universe uX uI uJ uV uM

/-- Extend a multiplicative character of the pure tests to their monoid algebra. -/
abbrev pureHeckeCharacter {M : Type uM} [Monoid M] (χ : M →* ℂ) :
    MonoidAlgebra ℂ M →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ M χ

@[simp] theorem pureHeckeCharacter_of {M : Type uM} [Monoid M] (χ : M →* ℂ) (h : M) :
    pureHeckeCharacter χ (MonoidAlgebra.of ℂ M h) = χ h :=
  MonoidAlgebra.lift_of χ h

/-- Extension to the monoid algebra preserves uniform bounds and simultaneous
conjugation, and introduces no new equalities between the pure characters. -/
def PureHeckeCharacterExtensionStatement : Prop :=
  ∀ (I : Type uI) (M : Type uM) [Monoid M] (χ : I → M →* ℂ),
    (∀ h : M, ∃ C : ℝ, ∀ i, ‖χ i h‖ ≤ C) →
    (∀ h : M, ∃ h' : M, ∀ i, χ i h' = starRingEnd ℂ (χ i h)) →
    (∀ f : MonoidAlgebra ℂ M, ∃ C : ℝ, ∀ i, ‖pureHeckeCharacter (χ i) f‖ ≤ C) ∧
    (∀ f : MonoidAlgebra ℂ M, ∃ f', ∀ i,
      pureHeckeCharacter (χ i) f' = starRingEnd ℂ (pureHeckeCharacter (χ i) f)) ∧
    (∀ i j, pureHeckeCharacter (χ i) = pureHeckeCharacter (χ j) ↔ χ i = χ j)

theorem pureHeckeCharacterExtension : PureHeckeCharacterExtensionStatement.{uI, uM} := by
  classical
  intro I M _ χ hBound hConj
  choose C hC using hBound
  choose adj hadj using hConj
  refine ⟨?_, ?_, fun i j => (MonoidAlgebra.lift ℂ ℂ M).injective.eq_iff⟩
  · intro f
    refine ⟨∑ h ∈ f.coeff.support, ‖f.coeff h‖ * C h, fun i => ?_⟩
    rw [pureHeckeCharacter, MonoidAlgebra.lift_apply]
    calc
      ‖∑ h ∈ f.coeff.support, f.coeff h • χ i h‖ ≤
          ∑ h ∈ f.coeff.support, ‖f.coeff h • χ i h‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun h _ => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hC h i) (norm_nonneg _)
  · intro f
    refine ⟨∑ h ∈ f.coeff.support, MonoidAlgebra.single (adj h) (starRingEnd ℂ (f.coeff h)),
      fun i => ?_⟩
    rw [map_sum, pureHeckeCharacter, MonoidAlgebra.lift_apply]
    simp only [MonoidAlgebra.lift_single, hadj, Finsupp.sum, map_sum, smul_eq_mul, map_mul]

/-- A common trace comparison for every pure test array extends to arbitrary
finitely supported linear combinations at each varied place. -/
def PureHeckeTraceWeightsStatement : Prop :=
  ∀ (X : Type uX) (I : Type uI) (J : Type uJ) (V : Type uV) (M : V → Type uM)
    [∀ v, Monoid (M v)] (χ : I ⊕ J → (v : V) → M v →* ℂ)
    (upper : I → X → ℂ) (lower : J → X → ℂ) (c : ℂ),
    (∀ (x : X) (S : Finset V) (h : (v : V) → M v), ∃ A B : ℂ,
      HasSum (fun i => upper i x * ∏ v ∈ S, χ (.inl i) v (h v)) A ∧
      HasSum (fun j => lower j x * ∏ v ∈ S, χ (.inr j) v (h v)) B ∧ A = c * B) →
    ∀ (x : X) (S : Finset V) (h : (v : V) → MonoidAlgebra ℂ (M v)), ∃ A B : ℂ,
      HasSum (fun i => upper i x * ∏ v ∈ S, pureHeckeCharacter (χ (.inl i) v) (h v)) A ∧
      HasSum (fun j => lower j x * ∏ v ∈ S, pureHeckeCharacter (χ (.inr j) v) (h v)) B ∧
      A = c * B

/-- Expand the product over the coefficient supports and take the same finite
linear combination of the pure trace identities on both sides. -/
theorem pureHeckeTraceWeights : PureHeckeTraceWeightsStatement.{uX, uI, uJ, uV, uM} := by
  classical
  intro X I J V M _ χ upper lower c hPure x S h
  let Y := (p : S) → M p.1
  let T : Finset Y := Fintype.piFinset fun p : S => (h p.1).coeff.support
  let test (y : Y) (p : V) : M p := if hp : p ∈ S then y ⟨p, hp⟩ else 1
  let coeff (y : Y) := ∏ p : S, (h p.1).coeff (y p)
  choose A B hA hB hAB using fun y => hPure x S (test y)
  have hWeight (z : I ⊕ J) :
      (∏ p ∈ S, pureHeckeCharacter (χ z p) (h p)) =
        ∑ y ∈ T, coeff y * ∏ p ∈ S, χ z p (test y p) := by
    calc
      (∏ p ∈ S, pureHeckeCharacter (χ z p) (h p)) =
          (∏ p : S, pureHeckeCharacter (χ z p.1) (h p.1)) :=
        (Finset.prod_attach S (fun p => pureHeckeCharacter (χ z p) (h p))).symm
      _ =
          ∏ p : S, ∑ a ∈ (h p.1).coeff.support, (h p.1).coeff a * χ z p.1 a := by
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [pureHeckeCharacter, MonoidAlgebra.lift_apply]
        rfl
      _ = ∑ y ∈ T, ∏ p : S, (h p.1).coeff (y p) * χ z p.1 (y p) :=
        Finset.prod_univ_sum _ _
      _ = _ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.prod_mul_distrib, ← Finset.prod_attach S (fun p => χ z p (test y p))]
        apply congrArg (fun u => coeff y * u)
        refine Finset.prod_congr rfl fun p _ => ?_
        simp only [test, dite_eq_left p.2]
  refine ⟨∑ y ∈ T, coeff y * A y, ∑ y ∈ T, coeff y * B y, ?_, ?_, ?_⟩
  · have hsum := hasSum_sum (s := T) fun y _ => (hA y).mul_left (coeff y)
    convert hsum using 1
    funext i
    rw [hWeight (.inl i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  · have hsum := hasSum_sum (s := T) fun y _ => (hB y).mul_left (coeff y)
    convert hsum using 1
    funext j
    rw [hWeight (.inr j), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [hAB]
    ring

/-- The character of a pure tensor multiplies the individual character values. -/
def productSphericalCharacter {Q : Type*} [Fintype Q] {H : Q → Type*}
    [∀ q, Semiring (H q)] [∀ q, Algebra ℂ (H q)]
    (χ : ∀ q, H q →ₐ[ℂ] ℂ) : ((q : Q) → H q) →* ℂ where
  toFun h := ∏ q, χ q (h q)
  map_one' := by simp
  map_mul' h k := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

/-- The product character determines all its coordinate characters. -/
theorem productSphericalCharacter_injective {Q : Type*} [Fintype Q] {H : Q → Type*}
    [∀ q, Semiring (H q)] [∀ q, Algebra ℂ (H q)] :
    Function.Injective (productSphericalCharacter (H := H)) := by
  classical
  intro χ η heq
  funext q
  apply AlgHom.ext
  intro h
  have hvalue (ν : ∀ q, H q →ₐ[ℂ] ℂ) :
      productSphericalCharacter ν (Pi.mulSingle q h) = ν q h := by
    change (∏ j, ν j (Pi.mulSingle q h j)) = _
    rw [Finset.prod_eq_single_of_mem q (Finset.mem_univ q)]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one]
  exact (hvalue χ).symm.trans ((DFunLike.congr_fun heq _).trans (hvalue η))

end Langlands.TraceFormula
