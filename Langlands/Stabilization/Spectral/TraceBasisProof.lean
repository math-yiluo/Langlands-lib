import Langlands.Stabilization.Spectral.TraceBasis

/-! # Finite truncation of a formal change of character coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Spectral.TraceBasis

universe x t i j b d

variable {X : Type x} {T : Type t} {I : Type i} {J : Type j} {B : Type b} {D : Type d}
  {U : T → X → Prop} {φ : I → X → ℂ} {ψ : J → X → ℂ}
  {p : I → B} {q : J → D} {M : (I →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ)}

private theorem finite_over {a : I → ℂ} (ha : ∀ b, {i | a i ≠ 0 ∧ p i = b}.Finite)
    {s : Set B} (hs : s.Finite) : {i | a i ≠ 0 ∧ p i ∈ s}.Finite := by
  refine (hs.biUnion (fun b _ => ha b)).subset ?_
  rintro i ⟨hi, his⟩
  exact Set.mem_biUnion his ⟨hi, rfl⟩

theorem Blocks.finite_iff (hp : Blocks U φ p) (a : I → ℂ) :
    FiniteAtTypes U φ a ↔ ∀ b, {i | a i ≠ 0 ∧ p i = b}.Finite := by
  constructor
  · intro ha b
    obtain ⟨s, hs⟩ := hp.detect b
    refine (s.finite_toSet.biUnion (fun t _ => ha t)).subset ?_
    rintro i ⟨hi, hib⟩
    obtain ⟨t, ht, hit⟩ := hs i hib
    exact Set.mem_biUnion ht ⟨hi, hit⟩
  · intro ha t
    exact (finite_over ha (hp.finite t)).subset fun i hi => ⟨hi.1, Set.mem_image_of_mem p hi.2⟩

private theorem linear_value (l : (I →₀ ℂ) →ₗ[ℂ] ℂ) (a : I →₀ ℂ) :
    l a = ∑' i, a i * l (Finsupp.single i 1) := by
  rw [tsum_eq_sum (s := a.support) (fun i hi => by
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul])]
  conv_lhs => rw [← a.sum_single]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem change_finsupp (M : (I →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ)) (a : I →₀ ℂ) :
    change M a = M a := by
  funext j
  exact (linear_value ((Finsupp.lapply j).comp M.toLinearMap) a).symm

private theorem finite_trace (φ : I → X → ℂ) (a : I →₀ ℂ) (f : X) :
    trace φ a f = Finsupp.linearCombination ℂ (fun i => φ i f) a := by
  rw [trace, tsum_eq_sum (s := a.support) (fun i hi => by
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul]), Finsupp.linearCombination_apply]
  rfl

theorem Represents.finite_trace_eq (h : Represents φ ψ M) (a : I →₀ ℂ) (f : X) :
    trace ψ (M a) f = trace φ a f := by
  rw [finite_trace]
  let l := (Finsupp.linearCombination ℂ (fun j => ψ j f)).comp M.toLinearMap
  change l a = _
  rw [linear_value, trace]
  refine tsum_congr fun i => ?_
  rw [h i f]
  change a i * Finsupp.linearCombination ℂ (fun j => ψ j f) (column M i) = _
  rw [Finsupp.linearCombination_apply]
  rfl

private def sources (p : I → B) (q : J → D) (M : (I →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ)) (d : D) : Set B :=
  {b | ∃ i j, p i = b ∧ q j = d ∧ column M i j ≠ 0}

private theorem mem_sources {i : I} {j : J} (h : column M i j ≠ 0) :
    p i ∈ sources p q M (q j) := ⟨i, j, rfl, rfl, h⟩

private theorem change_congr {a a' : I → ℂ} {j : J}
    (h : ∀ i, column M i j ≠ 0 → a i = a' i) : change M a j = change M a' j := by
  refine tsum_congr fun i => ?_
  by_cases hi : column M i j = 0
  · rw [hi, mul_zero, mul_zero]
  · rw [h i hi]

/-- Keep any finite list of input blocks as well as all blocks affecting the
prescribed finite list of output blocks. -/
private theorem truncate {a : I → ℂ} (ha : ∀ b, {i | a i ≠ 0 ∧ p i = b}.Finite)
    (hM : FiniteSources p q M) {s : Set B} (hs : s.Finite) {t : Set D} (ht : t.Finite) :
    ∃ z : I →₀ ℂ, (∀ i, p i ∈ s → z i = a i) ∧ (∀ j, q j ∈ t → M z j = change M a j) := by
  classical
  let F := s ∪ ⋃ d ∈ t, sources p q M d
  have hF : F.Finite := hs.union (ht.biUnion fun d _ => hM d)
  have hu := finite_over ha hF
  let z := Finsupp.onFinset hu.toFinset (fun i => if p i ∈ F then a i else 0) (by
    intro i hi
    rw [Set.Finite.mem_toFinset]
    split at hi
    · exact ⟨hi, by assumption⟩
    · exact (hi rfl).elim)
  have hz (i : I) (hi : p i ∈ F) : z i = a i := ite_eq_left hi
  refine ⟨z, fun i hi => hz i (.inl hi), ?_⟩
  intro j hj
  rw [← change_finsupp]
  exact change_congr fun i hi => hz i (.inr (Set.mem_biUnion hj (mem_sources hi)))

private theorem extend {a : I → ℂ} (hp : Blocks U φ p) (hq : Blocks U ψ q)
    (hM : FiniteSources p q M) (hN : FiniteSources q p M.symm)
    (htr : ∀ z : I →₀ ℂ, ∀ f, trace ψ (M z) f = trace φ z f)
    (ha : FiniteAtTypes U φ a) :
    (∀ j, (Function.support fun i => a i * column M i j).Finite) ∧
      FiniteAtTypes U ψ (change M a) ∧ change M.symm (change M a) = a ∧
      ∀ t f, U t f → trace ψ (change M a) f = trace φ a f := by
  have h := (hp.finite_iff a).mp ha
  refine ⟨?_, (hq.finite_iff _).mpr ?_, ?_, ?_⟩
  · intro j
    refine (finite_over h (hM (q j))).subset ?_
    intro i hi
    exact ⟨left_ne_zero_of_mul hi, mem_sources (right_ne_zero_of_mul hi)⟩
  · intro d
    obtain ⟨z, _, hz⟩ := truncate h hM Set.finite_empty (Set.finite_singleton d)
    refine (M z).support.finite_toSet.subset ?_
    rintro j ⟨hj, hjd⟩
    exact Finsupp.mem_support_iff.mpr ((hz j hjd).symm ▸ hj)
  · funext i
    obtain ⟨z, hi, hz⟩ := truncate h hM (Set.finite_singleton (p i)) (hN (p i))
    calc
      change M.symm (change M a) i = change M.symm (M z) i :=
        change_congr fun j hj => (hz j (mem_sources hj)).symm
      _ = a i := by rw [change_finsupp, M.symm_apply_apply, hi i rfl]
  · intro t f hf
    obtain ⟨z, hi, hz⟩ := truncate h hM (hp.finite t) (hq.finite t)
    calc
      trace ψ (change M a) f = trace ψ (M z) f := by
        refine tsum_congr fun j => ?_
        by_cases hj : ψ j f = 0
        · rw [hj, mul_zero, mul_zero]
        · rw [hz j (Set.mem_image_of_mem q ⟨f, hf, hj⟩)]
      _ = trace φ z f := htr z f
      _ = trace φ a f := by
        refine tsum_congr fun i => ?_
        by_cases hj : φ i f = 0
        · rw [hj, mul_zero, mul_zero]
        · rw [hi i (Set.mem_image_of_mem p ⟨f, hf, hj⟩)]

theorem change_basis : ChangeStatement.{x,t,i,j,b,d} := by
  intro X T I J B D U φ ψ p q M hp hq hM hN h
  have hr (z : J →₀ ℂ) (f : X) : trace φ (M.symm z) f = trace ψ z f := by
    rw [← h.finite_trace_eq, M.apply_symm_apply]
  exact ⟨hp.finite_iff, hq.finite_iff, fun _ => extend hp hq hM hN h.finite_trace_eq,
    fun _ => extend hq hp hN hM hr⟩

end Langlands.Stabilization.Spectral.TraceBasis
