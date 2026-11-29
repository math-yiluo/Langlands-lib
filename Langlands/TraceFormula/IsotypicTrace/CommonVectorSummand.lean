import Langlands.TraceFormula.IsotypicTrace.OccurrenceHilbertSum
import Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction

/-! # Projection of a common vector to an irreducible summand -/

noncomputable section

namespace Langlands.TraceFormula.IsotypicTrace

variable {A E : Type*} [Group A] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A nonzero vector in the ranges of several local intertwiners gives all of those
occurrences in a single irreducible summand. If the vector transforms by prescribed
scalars under central elements, that summand transforms by the same scalars. -/
theorem exists_commonVectorSummand
    (π : A →* (E →L[ℂ] E))
    (hinner : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
    (W : Set (Submodule ℂ E))
    (hW : ∀ P ∈ W, P ≠ ⊥ ∧ IsClosed (P : Set E) ∧
      (∀ a x, x ∈ P → π a x ∈ P) ∧
      ∀ Q : Submodule ℂ E, Q ≤ P → IsClosed (Q : Set E) →
        (∀ a x, x ∈ Q → π a x ∈ Q) → Q = ⊥ ∨ Q = P)
    (hsum : IsHilbertSum ℂ (fun P : W => P.val) (fun P => P.val.subtypeₗᵢ))
    {Z : Type*} (z : Z → A) (χ : Z → ℂ) (hz : ∀ t a, Commute (z t) a)
    {S : Type*} {H V : S → Type*}
    [∀ s, Group (H s)] [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    (ι : ∀ s, H s →* A) (ρ : ∀ s, Representation ℂ (H s) (V s))
    (x : E) (hx : x ≠ 0) (hχ : ∀ t, π (z t) x = χ t • x)
    (j : ∀ s, V s →ₗ[ℂ] E) (hj : ∀ s, x ∈ LinearMap.range (j s))
    (hjπ : ∀ s g y, j s (ρ s g y) = π (ι s g) (j s y)) :
    ∃ P ∈ W, (∀ t y, y ∈ P → π (z t) y = χ t • y) ∧
      ∀ s, ∃ jP : V s →ₗ[ℂ] P, jP ≠ 0 ∧
        ∀ g y, (jP (ρ s g y) : E) = π (ι s g) (jP y) := by
  let : ∀ P : W, CompleteSpace P.val := fun P => (hW P.val P.property).2.1.completeSpace_coe
  have htotal : (⨆ P : W, P.val).topologicalClosure = ⊤ := by
    have htop : LinearMap.range hsum.OrthogonalFamily.linearIsometry.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr hsum.surjective_isometry
    rw [hsum.OrthogonalFamily.range_linearIsometry] at htop
    simpa only [Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype] using htop
  obtain ⟨p, y, hy, hxy⟩ := exists_inner_ne_zero (fun P : W => P.val) htotal x hx
  let P := p.val
  obtain ⟨_, hclosed, hinv, hirr⟩ := hW P p.property
  let : CompleteSpace P := hclosed.completeSpace_coe
  let xP := P.orthogonalProjectionOnto x
  have hxP : xP ≠ 0 := by
    intro hzero
    apply hxy
    rw [← P.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨y, hy⟩,
      show P.orthogonalProjectionOnto x = 0 from hzero, inner_zero_right]
  have hproj (a : A) (v : E) :
      P.starProjection (π a v) = π a (P.starProjection v) :=
    starProjection_commute π hinner P a (hinv a) (hinv a⁻¹) v
  let T (t : Z) : E →L[ℂ] E := π (z t) - χ t • 1
  let Q := P ⊓ ⨅ t, LinearMap.ker (T t).toLinearMap
  have hQ (v : E) : v ∈ Q ↔ v ∈ P ∧ ∀ t, π (z t) v = χ t • v := by
    simp only [Q, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      T, ContinuousLinearMap.coe_coe, sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero]
  have hQclosed : IsClosed (Q : Set E) := by
    simp only [Q, Submodule.coe_inf, Submodule.coe_iInf]
    exact hclosed.inter (isClosed_iInter fun t => (T t).isClosed_ker)
  have hQinv (a : A) (v : E) (hv : v ∈ Q) : π a v ∈ Q := by
    obtain ⟨hvP, hvχ⟩ := (hQ v).mp hv
    refine (hQ _).mpr ⟨hinv a v hvP, fun t => ?_⟩
    calc
      π (z t) (π a v) = π (z t * a) v := by rw [map_mul]; rfl
      _ = π (a * z t) v := by rw [(hz t a).eq]
      _ = π a (π (z t) v) := by rw [map_mul]; rfl
      _ = χ t • π a v := by rw [hvχ, map_smul]
  have hxQ : (xP : E) ∈ Q := by
    refine (hQ _).mpr ⟨xP.property, fun t => ?_⟩
    change π (z t) (P.starProjection x) = χ t • P.starProjection x
    rw [← hproj, hχ, map_smul]
  have hQP : Q = P := (hirr Q inf_le_left hQclosed hQinv).resolve_left (by
    intro hbot
    apply hxP
    apply Subtype.ext
    change (xP : E) = 0
    simpa only [hbot, Submodule.mem_bot] using hxQ)
  refine ⟨P, p.property, fun t v hv => ((hQ v).mp (hQP ▸ hv)).2 t, fun s => ?_⟩
  let jP := P.orthogonalProjectionOnto.toLinearMap.comp (j s)
  obtain ⟨v, hv⟩ := hj s
  refine ⟨jP, ?_, fun g u => ?_⟩
  · intro hzero
    apply hxP
    have h := LinearMap.congr_fun hzero v
    change P.orthogonalProjectionOnto (j s v) = 0 at h
    simpa only [hv] using h
  · change P.starProjection (j s (ρ s g u)) = π (ι s g) (P.starProjection (j s u))
    rw [hjπ, hproj]

end Langlands.TraceFormula.IsotypicTrace
