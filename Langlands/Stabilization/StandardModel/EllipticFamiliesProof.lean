import Langlands.Stabilization.StandardModel.EllipticFamilies

/-! # Realizing both elliptic pairs -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Tempered MokComponents Coefficient CriticalBalance EllipticFamilies

universe u i w r t l k

private theorem arthur_pair {C : ComponentTerms.{0,0}} (Q : MokSummed.GlobalFamilies.{0,0,i,i} C)
    (H : PlaceExpansion.{0,0,0,0,t,l,k} C) (hH : FamilyPlace.Ready Q.spectral H)
    (q n : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n) (hn : 1 < n) (c : ℚ) (hc : 0 < c)
    (h : ∀ Y, Q.spectral.lhs Y = (c : ℂ) * C.signedSum C.ell (Q.member Y)) :
    Arthur Q H q n c := by
  refine ⟨{ C := C, generic := hH.generic, q := q, r := n, one_le_q := hq, q_le_r := hqn,
            one_lt_r := hn, L := Q.spectral, embeds := hH.embeds, c := c, c_pos := ?_,
            lhs_eq := ?_, place := H, factorizes := hH.factorizes, expands := hH.expands,
            trivialOnlyAtOne := hH.trivialOnlyAtOne, regular := hH.regular,
            vanishing := hH.supplementary }, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩
  · exact_mod_cast hc
  · exact h

private theorem mok_pair {C : ComponentTerms.{0,0}} (Q : MokSummed.GlobalFamilies.{0,0,i,i} C)
    (H : PlaceExpansion.{0,0,0,0,t,l,k} C) (hH : FamilyPlace.Ready Q.spectral H)
    (q n : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n) (hn : 1 < n) (loc : Case1 q n ≃* C.S)
    (hell : C.ell = (ell1 q n).map loc.toEquiv.toEmbedding) (hi : ∀ e, Q.iota e = 1 / 2)
    (h : ∀ Y, Q.spectral.lhs Y = ((1 / 2 ^ (q + n - tIndex q n + 1) : ℚ) : ℂ) *
      C.signedSum C.ell (Q.member Y)) : Mok Q H q n loc := by
  refine ⟨{ one_le_q := hq, q_le_r := hqn, one_lt_r := hn, C := C, generic := hH.generic,
            loc := loc, ell_eq := hell, Q := Q, iota_eq := hi, identity := ?_, P := H,
            factorizes := hH.factorizes, expands := hH.expands,
            trivialOnlyAtOne := hH.trivialOnlyAtOne, regular := hH.regular,
            supplementary := hH.supplementary }, rfl, HEq.rfl, HEq.rfl⟩
  intro Y
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using h Y

set_option maxHeartbeats 600000 in
theorem ellipticFamilies : EllipticFamiliesStatement.{u,i,w,r,t,l,k} := by
  intro F _ _ K _ _ _ A N Z E W _ _ L a B P C' J φ M hs ha h g D R _ ψ p X hc
  have hell (x : ψ.Components) := hc.terms.2.1 x
  have hweights : Weights J φ M hs ha h g D X := by
    have hw (c : ℚ) (hbar : HasBarredWeight D ψ X.barred h c) :
        Weighted J φ M hs ha h g X (X.terms hs ha).ell c := by
      refine ⟨arthurCoefficient D, classicalConstant (outerStabilizer (J.datum g.val) ψ)
        ψ.Components, hc.coefficient, hc.compared, ?_⟩
      intro x
      exact (hbar x).trans (if_congr (hell x).symm rfl rfl)
    refine ⟨hw, ?_, ?_, ?_⟩
    · intro c hbar hu
      have heq : (X.terms hs ha).ell = Finset.univ := by
        ext x
        exact (hell x).trans (by rw [hu]; exact ⟨fun _ => Finset.mem_univ x, fun _ => Set.mem_univ x⟩)
      exact heq ▸ hw c hbar
    · rintro ⟨x, hx, huniq⟩
      refine ⟨x, ?_⟩
      ext y
      exact (hell y).trans ((show y ∈ ψ.ellipticSet X.barred ↔ y = x from
        ⟨huniq y, fun hy => hy.symm ▸ hx⟩).trans Finset.mem_singleton.symm)
    · intro q n loc hloc
      ext x
      exact (hell x).trans (by rw [hloc]; rfl)
  refine ⟨hweights, ?_⟩
  intro U he H Q hid hoff hH q n hq hqn hn
  constructor
  · intro c hc hbar
    exact arthur_pair Q H hH q n hq hqn hn c hc
      (hid.ordinary c (hweights.elliptic c hbar) hoff)
  · intro hi hbar loc hloc
    exact mok_pair Q H hH q n hq hqn hn loc (hweights.labels q n loc hloc) hi
      (hid.ordinary _ (hweights.elliptic _ hbar) hoff)

end Langlands.Stabilization.StandardModel
