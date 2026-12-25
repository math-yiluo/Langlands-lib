import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSmoothBasis
import Langlands.Representation.Unitary.CompletionIntertwiner
import Langlands.Representation.Unitary.SmoothVectorRecoveryProof

/-! # Recovering the bounded commutant on smooth vectors -/

noncomputable section

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u v w

variable {G : Type v} [Group G] {V : Type w} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} (b : InvariantPositiveForm ρ)

private theorem ext_completed {A B : b.HilbertCompletion →L[ℂ] b.HilbertCompletion}
    (h : ∀ v, A (b.toHilbert v) = B (b.toHilbert v)) : A = B :=
  DFunLike.coe_injective (b.denseRange_toHilbert.equalizer A.continuous B.continuous (funext h))

section Fixed

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (hc : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K)
  (ha : IsAdmissible ρ)

include hc ha in
private theorem fixed_map (K : OpenSubgroup G) :
    (fixedVectors ρ K.toSubgroup).map b.toHilbert =
      fixedVectors b.completedRepresentation K.toSubgroup := by
  let j : ρ.IntertwiningMap b.completedRepresentation :=
    { toLinearMap := b.toHilbert
      isIntertwining' := fun g => LinearMap.ext fun v =>
        (b.completedRepresentation_toHilbert g v).symm }
  have hs := admissibleSmoothVectorRecovery G hc V ρ ha b _ b.completedRepresentation
    (fun g => (b.completedOperator g).continuous) j b.denseRange_toHilbert b.inner_toHilbert
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩ k
    change b.completedRepresentation k.val (b.toHilbert v) = b.toHilbert v
    rw [b.completedRepresentation_toHilbert]
    exact congrArg b.toHilbert (hv k)
  · intro hx
    obtain ⟨v, rfl⟩ := (hs x).mp ⟨K, hx⟩
    refine ⟨v, ?_, rfl⟩
    intro k
    apply b.toHilbert_injective
    exact (b.completedRepresentation_toHilbert k.val v).symm.trans (hx k)

include hc ha in
private theorem restrict_commuting (A : b.HilbertCompletion →L[ℂ] b.HilbertCompletion)
    (hA : ∀ g x, A (b.completedRepresentation g x) = b.completedRepresentation g (A x)) :
    ∃ a : Module.End ℂ V, (∀ g v, a (ρ g v) = ρ g (a v)) ∧
      ∀ v, A (b.toHilbert v) = b.toHilbert (a v) := by
  have hr (v : V) : A (b.toHilbert v) ∈ LinearMap.range b.toHilbert := by
    obtain ⟨K, hv⟩ := ha.1 v
    have h : A (b.toHilbert v) ∈ fixedVectors b.completedRepresentation K.toSubgroup := by
      intro k
      change b.completedRepresentation k.val (A (b.toHilbert v)) = _
      rw [← hA, b.completedRepresentation_toHilbert, show ρ k.val v = v from hv k]
    rw [← fixed_map b hc ha K] at h
    obtain ⟨w, _, hw⟩ := h
    exact ⟨w, hw⟩
  let e := LinearEquiv.ofInjective b.toHilbert b.toHilbert_injective
  let f := LinearMap.codRestrict (LinearMap.range b.toHilbert) (A.toLinearMap.comp b.toHilbert) hr
  let a := e.symm.toLinearMap.comp f
  have he (v : V) : A (b.toHilbert v) = b.toHilbert (a v) :=
    congrArg Subtype.val (e.apply_symm_apply (f v)).symm
  refine ⟨a, ?_, he⟩
  intro g v
  apply b.toHilbert_injective
  rw [← he, ← b.completedRepresentation_toHilbert, hA, he, b.completedRepresentation_toHilbert]

end Fixed

variable {E : Type u} [Group E] {Z : Subgroup E} {χ : Z →* ℂˣ}
  {R : Representation ℂ E V}

private theorem span_iff (T : E →* (b.HilbertCompletion →L[ℂ] b.HilbertCompletion))
    (hT : ∀ r v, T r (b.toHilbert v) = b.toHilbert (R r v))
    (S : Set E) (a : Module.End ℂ V) (A : b.HilbertCompletion →L[ℂ] b.HilbertCompletion)
    (h : ∀ v, A (b.toHilbert v) = b.toHilbert (a v)) :
    A ∈ Submodule.span ℂ (T '' S) ↔ a ∈ Submodule.span ℂ (R '' S) := by
  let i : Module.End ℂ V →ₗ[ℂ] V →ₗ[ℂ] b.HilbertCompletion :=
    { toFun := fun a => b.toHilbert.comp a
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let j : (b.HilbertCompletion →L[ℂ] b.HilbertCompletion) →ₗ[ℂ] V →ₗ[ℂ] b.HilbertCompletion :=
    { toFun := fun A => A.toLinearMap.comp b.toHilbert
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : (Submodule.span ℂ (T '' S)).map j = (Submodule.span ℂ (R '' S)).map i := by
    have hij : j ∘ T = i ∘ R := funext fun r => LinearMap.ext (hT r)
    rw [Submodule.map_span, Submodule.map_span, Set.image_image, Set.image_image]
    exact congrArg (fun f => Submodule.span ℂ (f '' S)) hij
  have hia : j A = i a := LinearMap.ext h
  constructor
  · intro hA
    have hm : i a ∈ (Submodule.span ℂ (R '' S)).map i :=
      he ▸ (show i a ∈ (Submodule.span ℂ (T '' S)).map j from ⟨A, hA, hia⟩)
    obtain ⟨a', ha', he'⟩ := hm
    have ha : a' = a := LinearMap.ext fun v => b.toHilbert_injective (LinearMap.congr_fun he' v)
    exact ha ▸ ha'
  · intro ha
    have hm : j A ∈ (Submodule.span ℂ (T '' S)).map j := by
      rw [he]
      exact ⟨a, ha, hia.symm⟩
    obtain ⟨A', hA', he'⟩ := hm
    have hA : A' = A := ext_completed b fun v => LinearMap.congr_fun he' v
    exact hA ▸ hA'

private theorem complete_action (B : SmoothBasis Z χ b R) :
    ∃ T : E →* (b.HilbertCompletion →L[ℂ] b.HilbertCompletion),
      (∀ r v, T r (b.toHilbert v) = b.toHilbert (R r v)) ∧
      (∀ r x, ‖T r x‖ = ‖x‖) ∧
      ∀ r g x, T r (b.completedRepresentation g x) = b.completedRepresentation g (T r x) := by
  let f (r : E) : ρ.IntertwiningMap ρ :=
    { toLinearMap := R r
      isIntertwining' := fun g => LinearMap.ext (B.commutes r g) }
  let t (r : E) := b.completedContinuousLinearMap b (f r) (B.invariant r)
  have ht (r : E) (v : V) : t r (b.toHilbert v) = b.toHilbert (R r v) :=
    b.completedIsometry_toHilbert b (f r) (B.invariant r) v
  let T : E →* (b.HilbertCompletion →L[ℂ] b.HilbertCompletion) :=
    { toFun := t
      map_one' := by
        apply ext_completed b
        intro v
        rw [ht, map_one]
        rfl
      map_mul' := by
        intro r s
        apply ext_completed b
        intro v
        change t (r * s) (b.toHilbert v) = t r (t s (b.toHilbert v))
        rw [ht, ht, ht, map_mul]
        rfl }
  exact ⟨T, ht, fun r => b.norm_completedIsometry b (f r) (B.invariant r),
    fun r => b.completedIsometry_completedRepresentation b (f r) (B.invariant r)⟩

theorem smoothBasis : SmoothBasisStatement.{u,v,w} := by
  intro G _ _ _ hc V _ _ ρ ha b
  constructor
  · intro K
    have he := fixed_map b hc ha K
    refine ⟨he, ?_⟩
    rw [← he]
    have := ha.2 K
    exact Module.Finite.map _ _
  intro E _ Z χ R B
  obtain ⟨T, ht, hn, hcomm⟩ := complete_action b B
  refine ⟨T, ht, hn, B.central, ?_, hcomm, ?_, ?_⟩
  · intro z
    apply ext_completed b
    intro v
    rw [ht, B.inverse]
    simp
  · intro A hA
    obtain ⟨a, h, he⟩ := restrict_commuting b hc ha A hA
    have hi := span_iff b T ht Set.univ a A he
    rw [Set.image_univ, Set.image_univ] at hi
    exact hi.mpr (B.span a h)
  · exact mt (span_iff b T ht (Z : Set E)ᶜ 1 1 (fun _ => rfl)).mp B.independent

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
