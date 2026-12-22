import Langlands.TraceFormula.Ordinary.OutsideFrobenius

/-! # From a cleared identity on the initial half-plane to partial L-functions -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Set
open scoped CategoryTheory.MonObj Topology
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

/-- Only the values of `f` sufficiently far to the right occur in this condition. -/
def HasContinuation (f : ℂ → ℂ) : Prop :=
  ∃ P Q : ℂ → ℂ, EntireOfFiniteOrder P ∧ EntireOfFiniteOrder Q ∧ (∃ c, Q c ≠ 0) ∧
    ∃ σ : ℝ, ∀ z : ℂ, σ < z.re → P z = f z * Q z

theorem HasContinuation.partialL {V : Type*} {A : Set V} {B : V → EulerBlock} {f : ℂ → ℂ}
    (hc : HasContinuation f) (hf : HasEulerProduct A B f) (k : ℝ) (hk : k ≠ 0) :
    ∃ L : PartialL, L.scale = k ∧ HasEulerProduct A B L.value ∧ L.FiniteOrder := by
  obtain ⟨P, Q, hp, hq, hn, σ, hσ⟩ := hc
  let g := fun z : ℂ => if σ < z.re then f z else P z / Q z
  have hne (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, Q w ≠ 0 := by
    by_contra! h
    obtain ⟨c, hc⟩ := hn
    exact hc (hq.1.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ _) h (mem_univ c))
  have he (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, P w = g w * Q w := by
    filter_upwards [hne z] with w hw
    dsimp only [g]
    split
    · exact hσ w ‹_›
    · exact (div_mul_cancel₀ _ hw).symm
  have hg : MeromorphicOn g univ := by
    intro z _
    refine ((hp.1 z trivial).meromorphicAt.div (hq.1 z trivial).meromorphicAt).congr ?_
    filter_upwards [hne z, he z] with w hw hw'
    exact (div_eq_iff hw).mpr hw'
  have hprod : HasEulerProduct A B g := by
    obtain ⟨τ, hτ⟩ := hf
    refine ⟨max σ τ, fun z hz => ?_⟩
    rw [show g z = f z from ite_eq_left (max_lt_iff.mp hz).1]
    exact hτ z (max_lt_iff.mp hz).2
  exact ⟨PartialL.ofEulerProduct k hk hg hprod, rfl, hprod,
    PartialL.finiteOrder_of_germ hp hq hn he⟩

namespace Satake
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}
  {n : ℕ} {k : ℝ} {J : Type*} {S : Finset J} {D : S → Weight U}

/-- Choose continuations only for the weights used by the family. -/
theorem Moderate.finiteOrder (hm : Moderate p n k)
    (hc : ∀ β, HasContinuation (product (D β) p)) : FiniteOrder D p := by
  choose L hL hprod horder using fun β => (hc β).partialL (hm.hasEulerProduct (D β))
    (D β).scale (D β).nonzero
  let unit : PartialL := ⟨1, one_ne_zero, fun _ => 1, MeromorphicOn.const _,
    0, Eventually.of_forall fun _ => one_ne_zero⟩
  let f := fun β : J => if h : β ∈ S then L ⟨β, h⟩ else unit
  have he (β : S) : f β.val = L β := dite_eq_left β.property
  refine ⟨f, fun β => ?_, fun β hβ => ?_⟩
  · rw [he β]
    exact ⟨hL β, hprod β⟩
  · rw [he ⟨β, hβ⟩]
    exact horder _

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
