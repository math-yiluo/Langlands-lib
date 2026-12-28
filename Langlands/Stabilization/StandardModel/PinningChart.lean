import Langlands.Stabilization.StandardModel.PinningTranslation

/-! # Compatible torus charts for the translated centralizer and its slice -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.Pinning

open Endoscopy.Parameter Coefficient CentralQuotientReduction SigmaRecursion WeylCoordinates
  RegularSlice CommutingPair SliceNormalizer
open Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s t : ComplexGL n}
  (P : BasedTorus (cent G s)) (Q : BasedTorus G) (hl : P.T ≤ Q.T)
  (hz : neutral G ⊓ Subgroup.centralizer (P.T : Set _) = Q.T) (ht : t ∈ Q.T)

def shift : BasedTorus (cent G (s*t)) where
  T := P.T
  chart := P.chart
  le := by
    apply ComponentSlice.torus_neutral P.chart
    intro y hy
    have h := neutral_le_self _ (P.le hy)
    refine ⟨h.1,Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    rw [← mul_assoc,Subgroup.mem_centralizer_singleton_iff.mp h.2,mul_assoc,
      commutes Q.chart (hl hy) ht,mul_assoc]
  maximal := by
    intro V hv hv' hc
    obtain ⟨c⟩ := hc
    refine P.maximal V hv (ComponentSlice.torus_neutral c ?_) ⟨c⟩
    intro x hx
    have h := neutral_le_self _ (hv' hx)
    have hx' : x ∈ Q.T := hz.le ⟨h.1,Subgroup.mem_centralizer_iff.mpr fun _ hy =>
      commutes c (hv hy) hx⟩
    refine ⟨h.1,Subgroup.mem_centralizer_singleton_iff.mpr (mul_right_cancel (b := t) ?_)⟩
    rw [mul_assoc,Subgroup.mem_centralizer_singleton_iff.mp h.2,mul_assoc,
      commutes Q.chart ht hx',mul_assoc]
  positive := by
    have h : Set.Finite {a | IsRoot (neutral (cent G (s*t))) P.chart a} :=
      Set.finite_coe_iff.mp (TorusChamber.finite_roots _ P.chart)
    exact h.toFinset.filter (SliceSpectrum.positive G P)
  chamber := by
    have h : neutral (cent G (s*t)) ≤ neutral G := (neutral_le_self _).trans inf_le_left
    refine ⟨_,fun a ha => (TorusChamber.chamber (neutral G) P.chart).choose_spec a
      (WeylRestriction.mono h _ ha),?_⟩
    intro a
    simp only [Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,SliceSpectrum.positive]

theorem pinned (U : ChartWeyl.Data Q) (ho : Ordered P Q hl)
    (hp : ∀ i : U.base.support, IsRoot (neutral (cent G (s*t))) P.chart
      (restriction P Q hl (simple Q U i))) : Pinned (shift P Q hl hz ht) Q hl U := by
  intro i
  have h : simple Q U i ∈ Q.positive :=
    (U.pos _).mpr ⟨Set.mem_range_self i.val,root_mem_positiveCone U.Φ U.base i⟩
  have hfin : Set.Finite {a | IsRoot (neutral (cent G (s*t))) P.chart a} :=
    Set.finite_coe_iff.mp (TorusChamber.finite_roots _ P.chart)
  change restriction P Q hl (simple Q U i) ∈ hfin.toFinset.filter (SliceSpectrum.positive G P)
  exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (hp i),((ho _).mp h).2⟩

variable (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)

def sliceBase : BasedTorus (group G s P.T) where
  T := P.T
  chart := P.chart
  le := (SliceNormalizer.identity hr hs hf P).ge
  maximal V h h' _ := le_antisymm (h'.trans (SliceNormalizer.identity hr hs hf P).le) h
  positive := by
    let H := neutral (group G s P.T)
    let v := (TorusChamber.chamber H P.chart).choose
    have h : Set.Finite {a | IsRoot H P.chart a} :=
      Set.finite_coe_iff.mp (TorusChamber.finite_roots H P.chart)
    exact h.toFinset.filter fun a => 0 < ∑ i, (a i : ℝ) * v i
  chamber := by
    refine ⟨_,(TorusChamber.chamber (neutral (group G s P.T)) P.chart).choose_spec,?_⟩
    intro a
    simp only [Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]

include hr hs hf in
theorem ordered_fibre (ho : Ordered P Q hl) :
    ∃ (D : WeylFibre (group G s P.T) (group G s P.T)) (hD : D.base.T = P.T),
      Ordered D.base Q (hD.le.trans hl) := by
  obtain ⟨D,hD⟩ := SliceNormalizer.enumeration hr hs hf P
  have h : ∀ B : BasedTorus (group G s P.T), B = sliceBase P hr hs hf →
      ∃ e : B.T = P.T, Ordered B Q (e.le.trans hl) := by
    rintro _ rfl
    exact ⟨rfl,ho⟩
  obtain ⟨E,hE⟩ := ChartWeyl.rebase (sliceBase P hr hs hf) D hD
  exact ⟨E,h _ hE⟩

end Langlands.Stabilization.StandardModel.Pinning
