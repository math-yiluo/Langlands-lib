import Langlands.TraceFormula.TwoPlaceBasePoint
import Langlands.Representation.MatrixCoefficient.ModuloCenter
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-!
# Auxiliary facts for the output of the two-place identity

Facts used to put the identity of `Langlands.TraceFormula.TwoPlaceGlobalIdentity` into the
form of the two-place trace identity: a local representation embedded in a representation by
isometries has a unitary central character; the trace of a test function that isolates a
supercuspidal representation is `0` or `1`; and a sum with weights in `{0, 1}` is the sum over the
indices of weight `1`, which reindexes an identity of weighted sums. See the paired Markdown.
-/

noncomputable section

open MeasureTheory

namespace Langlands.TraceFormula

section Central

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L] {M : Type} [Group M]

/-- **Unitary central character of an embedded local representation.** An irreducible
admissible representation `ρ` of `H` with a nonzero equivariant map into a representation `R`
of `M` by isometries, through a homomorphism `emb : H →* M`, has a unitary central character. -/
theorem nonempty_unitaryCentralCharacter_of_embedding (ρ : Representation ℂ H V)
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (R : Representation ℂ M L)
    (hR : ∀ a y, ‖R a y‖ = ‖y‖) (emb : H →* M) (j : V →ₗ[ℂ] L) (hj0 : j ≠ 0)
    (hj : ∀ g x, j (ρ g x) = R (emb g) (j x)) :
    Nonempty (UnitaryCentralCharacter ρ) := by
  obtain ⟨χ, ⟨hlc, hχ⟩, -⟩ := admissibleSchur_centralCharacter ρ hρ hirr
  obtain ⟨x, hx⟩ : ∃ x, j x ≠ 0 := by
    by_contra! h
    exact hj0 (LinearMap.ext h)
  refine ⟨⟨χ, ?_, fun z => ?_, hχ⟩⟩
  · have : IsOpen ((χ : Subgroup.center H → ℂˣ) ⁻¹' {1}) := hlc.isOpen_fiber 1
    exact this
  · have h1 : ‖j (ρ z x)‖ = ‖j x‖ := by rw [hj, hR]
    rw [hχ z x, map_smul, norm_smul] at h1
    have hpos : 0 < ‖j x‖ := norm_pos_iff.mpr hx
    calc ‖(χ z : ℂ)‖ = ‖(χ z : ℂ)‖ * ‖j x‖ / ‖j x‖ := by field_simp
      _ = 1 := by rw [h1, div_self hpos.ne']

end Central

section AuxTest

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G]

/-- If a test function has trace `1` on an admissible representation `π`, and trace `0` on an
admissible representation `ρ` when `ρ` is not equivalent to `π`, then its trace on `ρ` is `1`
(and `ρ ≅ π`) or `0`. -/
theorem distribution_eq_one_or_zero {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (μG : Measure G) [μG.IsHaarMeasure]
    (π : Representation ℂ G V) (hπ : IsAdmissible π)
    (f : Langlands.HarmonicAnalysis.SchwartzBruhat G)
    (hf : Character.distribution μG π hπ f = 1)
    (ρ : Representation ℂ G W) (hρ : IsAdmissible ρ)
    (hf0 : IsEmpty (ρ.Equiv π) → Character.distribution μG ρ hρ f = 0) :
    (Character.distribution μG ρ hρ f = 1 ∧ Nonempty (ρ.Equiv π)) ∨
      Character.distribution μG ρ hρ f = 0 := by
  by_cases h : Nonempty (ρ.Equiv π)
  · left
    rw [Character.distribution_eq_of_equiv μG hρ hπ h.some]
    exact ⟨hf, h⟩
  · right
    exact hf0 (not_nonempty_iff.mp h)

end AuxTest

section Weights

/-- A sum with weights in `{0, 1}` over a filtered set is the sum over the subtype of the indices
of weight `1`. -/
theorem sum_filter_mul_eq_sum_subtype {K : Type*} [Fintype K] (Q : K → Prop)
    {dQ : DecidablePred Q} (a b : K → ℂ) {dS : Fintype {k : K // Q k ∧ b k = 1}}
    (hb : ∀ k, Q k → b k = 0 ∨ b k = 1) :
    ∑ k with Q k, a k * b k = ∑ k : {k : K // Q k ∧ b k = 1}, a k.1 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun k => Q k ∧ b k = 1)) (by simp)
    (fun k => a k), Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hQ : Q k
  · rcases hb k hQ with h | h
    · simp [hQ, h]
    · simp [hQ, h]
  · simp [hQ]

/-- **Reindexing an identity of weighted sums.** Let `∑_{Q₁ ∧ R₁} a₁ x · b₁ = ∑_{Q₂ ∧ R₂} a₂ x · b₂`
for all `x` with `P x`, where the weights `b₁`, `b₂` take the values `0` and `1` where `R₁`,
resp. `R₂`, holds. Then with `S_j k :↔ (Q_j k ∧ R_j k) ∧ b_j k = 1` the identity becomes
`∑_{S₂} a₂ x = ∑_{S₁} a₁ x`, for any finiteness instances on the subtypes. -/
theorem exists_weightReindex {X : Type*} {P : X → Prop} {K₁ K₂ : Type*} [Fintype K₁]
    [Fintype K₂] {Q₁ R₁ : K₁ → Prop} {d₁ : DecidablePred fun k => Q₁ k ∧ R₁ k}
    {a₁ : X → K₁ → ℂ} {b₁ : K₁ → ℂ} {Q₂ R₂ : K₂ → Prop}
    {d₂ : DecidablePred fun k => Q₂ k ∧ R₂ k} {a₂ : X → K₂ → ℂ} {b₂ : K₂ → ℂ}
    (H : ∀ x, P x → ∑ k with Q₁ k ∧ R₁ k, a₁ x k * b₁ k = ∑ k with Q₂ k ∧ R₂ k, a₂ x k * b₂ k)
    (h₁ : ∀ k, R₁ k → b₁ k = 0 ∨ b₁ k = 1) (h₂ : ∀ k, R₂ k → b₂ k = 0 ∨ b₂ k = 1) :
    ∃ (S₁ : K₁ → Prop) (S₂ : K₂ → Prop), (∀ k, S₁ k ↔ (Q₁ k ∧ R₁ k) ∧ b₁ k = 1) ∧
      ∀ x, P x → ∀ {_ : Fintype {k // S₁ k}} {_ : Fintype {k // S₂ k}},
        ∑ k : {k // S₂ k}, a₂ x k.1 = ∑ k : {k // S₁ k}, a₁ x k.1 := by
  refine ⟨fun k => (Q₁ k ∧ R₁ k) ∧ b₁ k = 1, fun k => (Q₂ k ∧ R₂ k) ∧ b₂ k = 1,
    fun k => Iff.rfl, fun x hx _ _ => ?_⟩
  exact ((sum_filter_mul_eq_sum_subtype (fun k => Q₂ k ∧ R₂ k) (a₂ x) b₂
    (fun k hk => h₂ k hk.2)).symm.trans (H x hx).symm).trans
    (sum_filter_mul_eq_sum_subtype (fun k => Q₁ k ∧ R₁ k) (a₁ x) b₁ (fun k hk => h₁ k hk.2))

end Weights

end Langlands.TraceFormula
