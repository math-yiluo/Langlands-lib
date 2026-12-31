import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.End

/-! # Extending a local neutralization over cosets -/

namespace Langlands.Stabilization.TwistedElliptic

set_option autoImplicit false

/-- Extend a solution at the identity projection to an equivariant solution
at every conjugate projection. The subgroup `N` tracks integrality when needed. -/
theorem extendNeutralization {H G M : Type*} [Group H] [Group G] [Group M]
    [MulDistribMulAction H M] (r : H →* G)
    (U : G → MulAut M) (D : G → G → M)
    (B : G → G → MulAut M) (V : G → G → G → M)
    (hU : ∀ g h x, U g (B g h x) * D g h = D g h * U (g * h) x)
    (hD : ∀ g h l, U g (V g h l) * D g (h * l) = D g h * D (g * h) l)
    (hB : ∀ σ g x, B (r σ) g (σ • x) = σ • U g x)
    (hV : ∀ σ g h, V (r σ) g h = σ • D g h)
    (a : H → M) (ha : ∀ σ τ, a σ * U (r σ) (σ • a τ) * D (r σ) (r τ) = a (σ * τ))
    (hf : ∀ σ τ, r σ = r τ → a σ = a τ)
    (N : Subgroup M) (hNa : ∀ σ, a σ ∈ N) (hND : ∀ g h, D g h ∈ N)
    (hNU : ∀ g x, x ∈ N → (U g).symm x ∈ N) :
    ∃ k : G → G → M, (∀ g h, k g h ∈ N) ∧ (∀ σ g h, σ • k g h = k (r σ * g) h) ∧
      ∀ g h l, k g h * B g h (k (g * h) l) * V g h l = k g (h * l) := by
  classical
  let op (g h : G) (x y : M) := x * U g y * D g h
  have assoc (g h l : G) (x y z : M) :
      op g (h * l) x (y * B g h z * V g h l) = op (g * h) l (op g h x y) z := by
    dsimp only [op]
    rw [map_mul, map_mul, ← mul_assoc x, mul_assoc _ (U g (V g h l)), hD]
    simp only [← mul_assoc]
    rw [mul_assoc _ (U g (B g h z)), hU]
    simp only [mul_assoc]
  let q := Quotient.mk (QuotientGroup.rightRel r.range)
  let t (g : G) := (q g).out
  have hmem (g : G) : g * (t g)⁻¹ ∈ r.range :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (q g).out_eq)
  choose s hs using hmem
  have hst (g : G) : r (s g) * t g = g := by rw [hs, inv_mul_cancel_right]
  let b (g : G) := a (s g) * D (r (s g)) (t g)
  have hNb (g : G) : b g ∈ N := N.mul_mem (hNa _) (hND _ _)
  have hb (σ : H) (g : G) : op (r σ) g (a σ) (σ • b g) = b (r σ * g) := by
    have hq : q g = q (r σ * g) := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      exact ⟨σ, by simp⟩
    have ht : t (r σ * g) = t g := by simp only [t, hq.symm]
    have hr : r (σ * s g) = r (s (r σ * g)) := by rw [map_mul, hs, hs, ht, mul_assoc]
    have e := assoc (r σ) (r (s g)) (t g) (a σ) (σ • a (s g)) 1
    rw [map_one, mul_one, hst, hV, ← smul_mul'] at e
    change op _ _ _ (σ • b g) = op _ _ (a σ * _ * _) 1 at e
    rw [ha, ← map_mul, hf _ _ hr, hr] at e
    rw [e]
    simp only [op, map_one, mul_one, b, ht]
  let k (g h : G) := (U g).symm ((b g)⁻¹ * b (g * h) * (D g h)⁻¹)
  have hk (g h : G) : op g h (b g) (k g h) = b (g * h) := by simp [op, k, mul_assoc]
  have uniq (g h : G) (x : M) (e : op g h (b g) x = b (g * h)) : x = k g h :=
    (U g).injective (mul_left_cancel (mul_right_cancel (e.trans (hk g h).symm)))
  refine ⟨k, fun g h => hNU _ _ (N.mul_mem (N.mul_mem (N.inv_mem (hNb _)) (hNb _))
    (N.inv_mem (hND _ _))), ?_, ?_⟩
  · intro σ g h
    apply uniq
    have e := assoc (r σ) g h (a σ) (σ • b g) (σ • k g h)
    rw [hB, hV, ← smul_mul', ← smul_mul', hb] at e
    change op _ _ _ (σ • op g h (b g) (k g h)) = _ at e
    rw [← e, hk, hb, mul_assoc]
  · intro g h l
    apply uniq
    rw [assoc, hk, hk, mul_assoc]

end Langlands.Stabilization.TwistedElliptic
