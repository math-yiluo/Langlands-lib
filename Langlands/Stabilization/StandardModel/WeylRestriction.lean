import Langlands.Stabilization.StandardModel.WeylExchange

/-! Restricting a full normalizer enumeration to a subgroup containing its torus. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.WeylRestriction

open Endoscopy.Parameter Coefficient SigmaRecursion SigmaUnionReduction
  CommutingPair CentralQuotientReduction MatrixTangentLie

variable {n : ℕ} {G H : Subgroup (ComplexGL n)} {S : Set (ComplexGL n)}

theorem mono (h : H ≤ G) {T : Subgroup (ComplexGL n)} (c : TorusChart T) {α}
    (ha : IsRoot H c α) : IsRoot G c α := by
  obtain ⟨hn,X,hx,ht,he⟩ := ha
  exact ⟨hn,X,hx,fun p hp => ht p (fun x hx => hp x (h hx)),he⟩

def base (P : BasedTorus G) (h : H ≤ G) (hl : P.T ≤ H) : BasedTorus H where
  T := P.T
  chart := P.chart
  le := ComponentSlice.torus_neutral P.chart hl
  maximal U h1 h2 := P.maximal U h1 (h2.trans (InfiniteCenter.neutral_mono h))
  positive := P.positive.filter (IsRoot (neutral H) P.chart)
  chamber := by
    obtain ⟨v,hv,hp⟩ := P.chamber
    have hh := fun {α} (ha : IsRoot (neutral H) P.chart α) =>
      mono (InfiniteCenter.neutral_mono h) P.chart ha
    refine ⟨v,fun a ha => hv a (hh ha),?_⟩
    intro a
    rw [Finset.mem_filter,hp]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hh h.1,h.2⟩,h.1⟩⟩

def fibre (D : WeylFibre G G) (h : H ≤ G) (hl : D.base.T ≤ H) (hS : ComponentUnion H S) :
    WeylFibre H S where
  base := base D.base h hl
  W := {w : D.W // D.rep w ∈ S}
  finite := by let _ := D.finite; infer_instance
  rep w := D.rep w.val
  mem w := ⟨w.property,(D.mem w.val).2⟩
  complete x hx hn := by
    obtain ⟨w,hw,hu⟩ := D.complete x (h (hS.1 hx)) hn
    have hm : D.rep w ∈ H := by
      simpa [mul_assoc] using H.mul_mem (hS.1 hx) (H.inv_mem (hl hw))
    have he := right_mul hm ((base D.base h hl).le hw)
    rw [mul_inv_cancel_left] at he
    exact ⟨⟨w,hS.2 x hx (same.mp he.symm)⟩,hw,fun v hv => Subtype.ext (hu v.val hv)⟩
  action w := D.action w.val
  induced w := D.induced w.val

theorem contains (P : BasedTorus G) {s} (hs : s ∈ P.T) : P.T ≤ full G s := by
  intro t ht
  exact ⟨neutral_le_self _ (P.le ht),Subgroup.mem_centralizer_singleton_iff.mpr
    (WeylCoordinates.commutes P.chart ht hs)⟩

theorem adj_weight (P : BasedTorus G) {α} {X : TangentExp.Mat n}
    (he : ∀ z, (P.chart.coord z).val.val * X = torusCharacter α z • (X * (P.chart.coord z).val.val))
    (z) : adj (P.chart.coord z).val X = torusCharacter α z • X := by
  rw [adj,he,smul_mul_assoc,mul_assoc,Units.mul_inv,mul_one]

theorem root (ha : Algebraic G) (P : BasedTorus G) (z α) :
    IsRoot (neutral (full G (P.chart.coord z).val)) P.chart α ↔
      IsRoot (neutral G) P.chart α ∧ torusCharacter α z = 1 := by
  let s := (P.chart.coord z).val
  have he : neutral (full G s) = neutral (cent (neutral G) s) := by
    rw [ComponentCentralizer.cent_neutral,CommutingPair.connected]
  constructor
  · intro h
    refine ⟨mono (InfiniteCenter.neutral_mono (show full G s ≤ G from inf_le_left)) P.chart h,?_⟩
    obtain ⟨_,X,hx,ht,hw⟩ := h
    rw [he] at ht
    have h := (adj_weight P hw z).symm.trans
      (CentralizerReductive.fixed ha.neutral (neutral_idem G) ht)
    exact (smul_left_injective ℂ hx) (h.trans (one_smul ℂ X).symm)
  · rintro ⟨⟨hn,X,hx,ht,hw⟩,h⟩
    rw [he]
    refine ⟨hn,X,hx,CentralizerReductive.tangent ha.neutral (neutral_idem G) ht ?_,hw⟩
    exact (adj_weight P hw z).trans (by rw [h,one_smul])

theorem positive (ha : Algebraic G) (P : BasedTorus G) (z) :
    (base P (show full G (P.chart.coord z).val ≤ G from inf_le_left)
      (contains P (P.chart.coord z).property)).positive =
      P.positive.filter (fun α => torusCharacter α z = 1) := by
  obtain ⟨_,_,hp⟩ := P.chamber
  exact Finset.filter_congr fun α h => (root ha P z α).trans (and_iff_right ((hp α).mp h).1)

end Langlands.Stabilization.StandardModel.WeylRestriction
