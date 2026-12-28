import Langlands.Stabilization.StandardModel.SliceFolded

/-! # Equality of the regular averages from connected Weyl lifts -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RegularSlice

open Endoscopy.Parameter Coefficient CommutingPair SliceNormalizer WeylCoordinates SigmaRecursion
open Langlands.LinearAlgebra

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s g : ComplexGL n}

theorem ratio {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a*d = c*b) (ε : ℝ) :
    (b : ℝ)⁻¹ * (a * ε) = (d : ℝ)⁻¹ * (c * ε) := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have h' : (a : ℝ)*d = c*b := by exact_mod_cast h
  field_simp
  linear_combination ε * h'

theorem compare (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hW : MatrixWeylStatement) (hfold : FoldingEllipticStatement.{0,0,0})
    (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s) (hg : s ∈ Component G g)
    (P : BasedTorus (cent G s)) (D : WeylFibre (group G s P.T) (group G s P.T))
    (hD : D.base.T = P.T) (Q : BasedTorus G) (hl : P.T ≤ Q.T)
    (ho : Ordered D.base Q (hD.le.trans hl)) (hn : s ∈ Subgroup.normalizer (Q.T : Set _))
    (F : Change Q.chart Q.chart s) (U : ChartWeyl.Data Q) (hL : Lifts Q P F U) :
    ∃ E : WeylFibre G G, RegularComparison.twisted hf P D hD = RegularComparison.connected E g := by
  obtain ⟨E,rfl⟩ := ChartWeyl.enumeration hr Q
  have hq : RegularComparison.connected E g = RegularComparison.connected E s := by
    unfold RegularComparison.connected WeylDisplacement.regularAverage
    rw [SigmaUnionReduction.same.mpr hg]
  have hp := fixed_positive D.base E.base (hD.le.trans hl) hs (s := s)
    (fun _ hx => (neutral_le_self _ (P.le (hD.le hx))).2) ho F
  have he := matches_of_ordered D.base E.base (hD.le.trans hl) hm hw hr hs hf P hD ho hn
  have lift (i : D.W) (_ : (D.action i-1).det ≠ 0) :
      ∃ b ∈ group G s P.T, b*s = s*b ∧ D.rep i*b⁻¹ ∈ E.base.T := by
    obtain ⟨b,hb,hs',hx,_⟩ := lift_rep E.base P hr hs hf F U D hl hL i
    exact ⟨b,hb,hs',hx⟩
  refine ⟨E,?_⟩
  rw [hq,ChartWeyl.connected_formula E U hn hr hs hf F hp,
    fixed_rank D.base E.base (hD.le.trans hl) P hD hn F hr hs hf,
    twisted_formula P E.base D hD hl hr hs hf hn he _ lift
      (slice_sign E.base P hr hs hf F U D hD hl hm hw hW hL)]
  split
  · let _ := D.finite
    have : Nonempty D.W := ⟨(D.complete 1 (Subgroup.one_mem _) (Subgroup.one_mem _)).exists.choose⟩
    exact (ratio Nat.card_pos Nat.card_pos (fixed_count E.base P hr hs hf hn F U D hD hl hL) _).trans
      (ratio Nat.card_pos Nat.card_pos (U.folded hfold hs hn F hp) _).symm
  · rfl

end Langlands.Stabilization.StandardModel.RegularSlice
