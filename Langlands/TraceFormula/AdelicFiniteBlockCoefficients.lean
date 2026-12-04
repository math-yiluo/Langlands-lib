import Langlands.Global.AdelicFiniteFactorSplitting
import Langlands.TraceFormula.DivisionComplementCharacter
import Langlands.TraceFormula.RestrictedTensor.Tail
import Mathlib.Algebra.BigOperators.Finprod

/-! # Common complementary coefficients in two finite adelic products -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints

set_option allowUnsafeReducibility true in
attribute [local reducible] finitePlaceSelection

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  (S : Finset (FinitePlace F))

local notation "Ad" => AdelicGroupPoints F G
local notation "sel" => finitePlaceSelection F S
local notation "C" => finiteFactorComplement F G sel
local notation "Gp" p:max => PlaceGroupPoints F G (Sum.inr p)

variable (c : ∀ p : FinitePlace F, PlaceGroupPoints F G (Sum.inr p) → ℂ)
  (α : InfiniteAdelicGroupPoints F G → ℂ)

/-- The given product of local coefficients times its archimedean coefficient. -/
def adelicCoefficientProduct (a : Ad) : ℂ :=
  (∏ᶠ p, c p (atPlace F G (.inr p) a)) * α (infinite F G a)

/-- The coefficients on the finite block contribute their local factors under insertion. -/
theorem adelicCoefficientProduct_insert
    (hc : ∀ p, c p 1 = 1)
    (hfin : ∀ a : Ad, Function.HasFiniteMulSupport (fun p => c p (atPlace F G (.inr p) a)))
    (z : ∀ p : S, Gp p.val) (k : C) :
    adelicCoefficientProduct F G c α (insertFiniteFactors F G sel z * k.val) =
      (∏ p : S, c p.val (z p)) * adelicCoefficientProduct F G c α k.val := by
  classical
  let g := insertFiniteFactors F G sel z
  have hg (p : S) : atPlace F G (.inr p.val) g = z p :=
    atPlace_insertFiniteFactors F G sel z p
  have hk (p : S) : atPlace F G (.inr p.val) k.val = 1 :=
    (mem_finiteFactorComplement F G sel k.val).mp k.property p
  have hgout (p : FinitePlace F) (hp : p ∉ S) : atPlace F G (.inr p) g = 1 :=
    atPlace_insertFiniteFactors_of_notMem F G sel z (by
      rintro ⟨q, hq⟩
      exact hp ((Sum.inr_injective hq) ▸ q.property))
  have hginf : infinite F G g = 1 := by
    apply (RestrictedTensor.infinite_eq_one_iff _).mpr
    intro p
    apply atPlace_insertFiniteFactors_of_notMem F G sel z
    rintro ⟨q, hq⟩
    change (Sum.inr q.val : Place F) = Sum.inl p at hq
    cases hq
  have hmul (p : FinitePlace F) :
      c p (atPlace F G (.inr p) (g * k.val)) =
        c p (atPlace F G (.inr p) g) * c p (atPlace F G (.inr p) k.val) := by
    by_cases hp : p ∈ S
    · rw [map_mul, hk ⟨p, hp⟩, mul_one, hc, mul_one]
    · rw [map_mul, hgout p hp, one_mul, hc, one_mul]
  have hsub : Function.mulSupport (fun p => c p (atPlace F G (.inr p) g)) ⊆ ↑S := by
    intro p hp
    by_contra hpS
    exact hp (show c p (atPlace F G (.inr p) g) = 1 by rw [hgout p hpS, hc])
  have hprod : (∏ᶠ p, c p (atPlace F G (.inr p) g)) = ∏ p : S, c p.val (z p) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub, ← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl fun p _ => congrArg (c p.val) (hg p)
  change adelicCoefficientProduct F G c α (g * k.val) = _
  unfold adelicCoefficientProduct
  have he : (fun p => c p (atPlace F G (.inr p) (g * k.val))) =
      fun p => c p (atPlace F G (.inr p) g) * c p (atPlace F G (.inr p) k.val) :=
    funext hmul
  rw [he, map_mul, hginf, one_mul, finprod_mul_distrib (hfin g) (hfin k.val), hprod, mul_assoc]

/-- Matching coefficients off the finite block give the same coefficient on the
complement, including after inversion. -/
theorem adelicCoefficientProduct_complement_eq
    (c' : ∀ p : FinitePlace F, Gp p → ℂ)
    (hc : ∀ p, c p 1 = 1) (hc' : ∀ p, c' p 1 = 1)
    (hmatch : ∀ p ∉ S, c p = c' p) (k : C) :
    adelicCoefficientProduct F G c α k.val = adelicCoefficientProduct F G c' α k.val := by
  have h : (fun p => c p (atPlace F G (.inr p) k.val)) =
      fun p => c' p (atPlace F G (.inr p) k.val) := by
    funext p
    by_cases hp : p ∈ S
    · have hk : atPlace F G (.inr p) k.val = 1 :=
        (mem_finiteFactorComplement F G sel k.val).mp k.property ⟨p, hp⟩
      rw [hk, hc, hc']
    · rw [hmatch p hp]
  unfold adelicCoefficientProduct
  rw [h]

/-- Evaluating the coefficient at the inverse uses the same local and complementary
functions evaluated at the inverses of their respective arguments. -/
theorem adelicCoefficientProduct_insert_inv
    (hc : ∀ p, c p 1 = 1)
    (hfin : ∀ a : Ad, Function.HasFiniteMulSupport (fun p => c p (atPlace F G (.inr p) a)))
    (z : ∀ p : S, Gp p.val) (k : C) :
    adelicCoefficientProduct F G c α (insertFiniteFactors F G sel z * k.val)⁻¹ =
      (∏ p : S, c p.val (z p)⁻¹) * adelicCoefficientProduct F G c α (k⁻¹).val := by
  have h := (finiteFactorSplitting F G sel).map_inv (z, k)
  change insertFiniteFactors F G sel z⁻¹ * (k⁻¹).val =
    (insertFiniteFactors F G sel z * k.val)⁻¹ at h
  rw [← h, adelicCoefficientProduct_insert F G S c α hc hfin]
  rfl

end Langlands.TraceFormula
