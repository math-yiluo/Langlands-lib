import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation
import Langlands.TraceFormula.IsotypicTrace.RestrictAction
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Analysis.HilbertSumTraceProof

/-!
# The multiplicity space of an irreducible factor of a unitary representation

Let `α` be a unitary action of a group on a Hilbert space `H`, `E ≤ H` a closed subspace and
`W ≤ E` a closed `α`-invariant subspace on which `α` is topologically irreducible, with a unit
vector `w₀ ∈ W`. The elements of the Library's `Archimedean.boundedIntertwiners` from the
action on `W` to `α` with values in `E` form the space `intertwiners`. For two of them,
`⟪S w', T w⟫ = ⟪S w₀, T w₀⟫ ⟪w', w⟫` (Schur's lemma, via the Library's adjoint result
`Archimedean.adjoint_mem_boundedIntertwiners`), and the evaluation at `w₀` is the restriction of
the Library's isometry `Archimedean.boundedIntertwinerEvaluationIsometry`; its range is the
closed subspace `multiplicitySpace` of `E`. Traces are the Library's `operatorTrace`, the
diagonal sum in a chosen Hilbert basis, which is basis independent on trace-class operators.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.IsotypicTrace

namespace Langlands.TraceFormula.L2Factorization

universe uG uH

variable {G : Type uG} [Group G]
variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (α : G →* (H →L[ℂ] H))
variable (E W : Submodule ℂ H) [CompleteSpace W] (hW : ∀ g, ∀ x ∈ W, α g x ∈ W)

/-- Bounded intertwiners from `W` to `H` with values in `E`: the elements of the Library's
`Archimedean.boundedIntertwiners` from the action on `W` to `α` whose range lies in `E`. -/
def intertwiners : Submodule ℂ (W →L[ℂ] H) where
  carrier := {T | (∀ w, T w ∈ E) ∧ T ∈ Archimedean.boundedIntertwiners (restrictAction α W hW) α}
  zero_mem' := ⟨fun _ => E.zero_mem, Submodule.zero_mem _⟩
  add_mem' := fun hS hT => ⟨fun w => E.add_mem (hS.1 w) (hT.1 w), Submodule.add_mem _ hS.2 hT.2⟩
  smul_mem' := fun c _ hT => ⟨fun w => E.smul_mem c (hT.1 w), Submodule.smul_mem _ c hT.2⟩

variable {α E W hW}

theorem mem_intertwiners {T : W →L[ℂ] H} :
    T ∈ intertwiners α E W hW ↔
      (∀ w, T w ∈ E) ∧ ∀ g w, T (restrictAction α W hW g w) = α g (T w) := Iff.rfl

variable (α E W hW)

theorem intertwiners_le :
    intertwiners α E W hW ≤ Archimedean.boundedIntertwiners (restrictAction α W hW) α :=
  fun _ hT => hT.2

theorem isClosed_intertwiners (hE : IsClosed (E : Set H)) :
    IsClosed (intertwiners α E W hW : Set (W →L[ℂ] H)) := by
  have h1 : IsClosed {T : W →L[ℂ] H | ∀ w, T w ∈ E} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => hE.preimage (ContinuousLinearMap.apply ℂ H w).continuous
  exact h1.inter (Archimedean.isClosed_boundedIntertwiners (restrictAction α W hW) α)

variable (hα : ∀ g x y, inner ℂ (α g x) (α g y) = inner ℂ x y)

variable [CompleteSpace E]
variable (hWirr : ∀ Q : Submodule ℂ H, Q ≤ W → IsClosed (Q : Set H) →
  (∀ g, ∀ x ∈ Q, α g x ∈ Q) → Q = ⊥ ∨ Q = W)
variable (w₀ : W) (hw₀ : ‖w₀‖ = 1)

include hWirr hw₀ in
/-- The action on `W` is topologically irreducible. -/
theorem restrictAction_isTopologicallyIrreducible :
    Archimedean.IsTopologicallyIrreducible (restrictAction α W hW) :=
  ⟨⟨⟨w₀, 0, fun h => by simp [h] at hw₀⟩⟩, restrictAction_irreducible α W hW hWirr⟩

include hα hWirr hw₀ in
/-- Schur's lemma: every bounded operator on `W` commuting with the action is a scalar. -/
theorem boundedIntertwiners_self_eq_smul
    (Z : Archimedean.boundedIntertwiners (restrictAction α W hW) (restrictAction α W hW)) :
    ∃ c : ℂ, Z.val = c • ContinuousLinearMap.id ℂ W :=
  Archimedean.exists_eq_scalar_of_unitary_commute (restrictAction α W hW)
    (restrictAction_inner α W hW hα) (restrictAction_isTopologicallyIrreducible α W hW hWirr w₀ hw₀)
    Z.val fun g => ContinuousLinearMap.ext fun w => Z.property g w

include hα hWirr hw₀ in
/-- Schur's lemma for two intertwiners: `S† ∘ T` is a scalar. -/
theorem exists_adjoint_comp_eq_smul {S T : W →L[ℂ] H} (hS : S ∈ intertwiners α E W hW)
    (hT : T ∈ intertwiners α E W hW) :
    ∃ c : ℂ, S.adjoint ∘L T = c • ContinuousLinearMap.id ℂ W := by
  have hSadj := Archimedean.adjoint_mem_boundedIntertwiners (restrictAction α W hW) α
    (restrictAction_inner α W hW hα) hα ⟨S, hS.2⟩
  exact boundedIntertwiners_self_eq_smul α W hW hα hWirr w₀ hw₀
    ⟨S.adjoint ∘L T, fun g w => by
      change S.adjoint (T (restrictAction α W hW g w)) = restrictAction α W hW g (S.adjoint (T w))
      rw [hT.2 g w]
      exact hSadj g (T w)⟩

include hα hWirr hw₀ in
/-- **Schur orthogonality for intertwiners.** -/
theorem inner_intertwiners {S T : W →L[ℂ] H} (hS : S ∈ intertwiners α E W hW)
    (hT : T ∈ intertwiners α E W hW) (w' w : W) :
    inner ℂ (S w') (T w) = inner ℂ (S w₀) (T w₀) * inner ℂ w' w := by
  obtain ⟨c, hc⟩ := exists_adjoint_comp_eq_smul α E W hW hα hWirr w₀ hw₀ hS hT
  have key : ∀ a b : W, inner ℂ (S a) (T b) = c * inner ℂ a b := by
    intro a b
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ a ((S.adjoint ∘L T) b) = _
    rw [hc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
  have h1 : inner ℂ w₀ w₀ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hw₀]
    simp
  rw [key, key, h1, mul_one]

/-- Evaluation at `w₀`, an isometry on the intertwiners: the Library's
`Archimedean.boundedIntertwinerEvaluationIsometry` restricted to `intertwiners`. -/
def evalIsometry : intertwiners α E W hW →ₗᵢ[ℂ] H :=
  (Archimedean.boundedIntertwinerEvaluationIsometry (restrictAction α W hW) α
    (restrictAction_inner α W hW hα) hα (boundedIntertwiners_self_eq_smul α W hW hα hWirr w₀ hw₀)
    w₀ hw₀).comp
    { toLinearMap := Submodule.inclusion (intertwiners_le α E W hW)
      norm_map' := fun _ => rfl }

@[simp]
theorem evalIsometry_apply (T : intertwiners α E W hW) :
    evalIsometry α E W hW hα hWirr w₀ hw₀ T = (T : W →L[ℂ] H) w₀ := rfl

/-- The multiplicity space: the values at `w₀` of the intertwiners. -/
abbrev multiplicitySpace : Submodule ℂ H :=
  LinearMap.range (evalIsometry α E W hW hα hWirr w₀ hw₀).toLinearMap

theorem mem_multiplicitySpace {x : H} :
    x ∈ multiplicitySpace α E W hW hα hWirr w₀ hw₀ ↔
      ∃ T ∈ intertwiners α E W hW, T w₀ = x := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T, T.2, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨⟨T, hT⟩, rfl⟩

theorem multiplicitySpace_le : multiplicitySpace α E W hW hα hWirr w₀ hw₀ ≤ E := by
  intro x hx
  obtain ⟨T, hT, rfl⟩ := (mem_multiplicitySpace α E W hW hα hWirr w₀ hw₀).mp hx
  exact hT.1 w₀

theorem isClosed_multiplicitySpace (hE : IsClosed (E : Set H)) :
    IsClosed (multiplicitySpace α E W hW hα hWirr w₀ hw₀ : Set H) := by
  have : CompleteSpace (intertwiners α E W hW) :=
    (isClosed_intertwiners α E W hW hE).completeSpace_coe
  have h := (evalIsometry α E W hW hα hWirr w₀ hw₀).isometry.antilipschitzWith.isClosed_range
    (evalIsometry α E W hW hα hWirr w₀ hw₀).isometry.uniformContinuous
  exact h

instance completeSpace_multiplicitySpace :
    CompleteSpace (multiplicitySpace α E W hW hα hWirr w₀ hw₀) :=
  (isClosed_multiplicitySpace α E W hW hα hWirr w₀ hw₀
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace E›).isClosed).completeSpace_coe

/-- The intertwiner with a given value at `w₀`. -/
def lift : multiplicitySpace α E W hW hα hWirr w₀ hw₀ ≃ₗᵢ[ℂ] intertwiners α E W hW :=
  let e : intertwiners α E W hW ≃ₗ[ℂ] multiplicitySpace α E W hW hα hWirr w₀ hw₀ :=
    LinearEquiv.ofInjective (evalIsometry α E W hW hα hWirr w₀ hw₀).toLinearMap
      (fun a b h => (evalIsometry α E W hW hα hWirr w₀ hw₀).injective h)
  { toLinearEquiv := e.symm
    norm_map' := fun m => by
      obtain ⟨T, rfl⟩ := e.surjective m
      rw [LinearEquiv.symm_apply_apply]
      exact ((evalIsometry α E W hW hα hWirr w₀ hw₀).norm_map T).symm }

theorem lift_apply_w₀ (m : multiplicitySpace α E W hW hα hWirr w₀ hw₀) :
    ((lift α E W hW hα hWirr w₀ hw₀ m : intertwiners α E W hW) : W →L[ℂ] H) w₀ = m := by
  let e : intertwiners α E W hW ≃ₗ[ℂ] multiplicitySpace α E W hW hα hWirr w₀ hw₀ :=
    LinearEquiv.ofInjective (evalIsometry α E W hW hα hWirr w₀ hw₀).toLinearMap
      (fun a b h => (evalIsometry α E W hW hα hWirr w₀ hw₀).injective h)
  have h : e (e.symm m) = m := e.apply_symm_apply m
  exact congrArg Subtype.val h

/-- The point of the multiplicity space given by an intertwiner. -/
def evalPoint (T : intertwiners α E W hW) : multiplicitySpace α E W hW hα hWirr w₀ hw₀ :=
  ⟨(T : W →L[ℂ] H) w₀, T, rfl⟩

theorem lift_eval (T : intertwiners α E W hW) :
    lift α E W hW hα hWirr w₀ hw₀ (evalPoint α E W hW hα hWirr w₀ hw₀ T) = T := by
  apply (evalIsometry α E W hW hα hWirr w₀ hw₀).injective
  rw [evalIsometry_apply, evalIsometry_apply, lift_apply_w₀]
  rfl

theorem lift_mem (m : multiplicitySpace α E W hW hα hWirr w₀ hw₀) :
    ((lift α E W hW hα hWirr w₀ hw₀ m : intertwiners α E W hW) : W →L[ℂ] H) ∈
      intertwiners α E W hW :=
  (lift α E W hW hα hWirr w₀ hw₀ m).2

/-- An operator commuting with `α` and preserving `E` maps intertwiners to intertwiners. -/
theorem comp_mem_intertwiners {b : H →L[ℂ] H} (hbα : ∀ g, Commute b (α g))
    (hbE : ∀ x ∈ E, b x ∈ E) {T : W →L[ℂ] H} (hT : T ∈ intertwiners α E W hW) :
    b ∘L T ∈ intertwiners α E W hW := by
  refine ⟨fun w => hbE _ (hT.1 w), fun g w => ?_⟩
  change b (T _) = α g (b (T w))
  rw [hT.2 g w]
  exact congrArg (fun A : H →L[ℂ] H => A (T w)) (hbα g).eq

omit [CompleteSpace E] in
theorem subtype_mem_intertwiners (hWE : W ≤ E) : W.subtypeL ∈ intertwiners α E W hW :=
  ⟨fun w => hWE w.2, fun _ _ => rfl⟩

theorem mapsTo_multiplicitySpace {b : H →L[ℂ] H} (hbα : ∀ g, Commute b (α g))
    (hbE : ∀ x ∈ E, b x ∈ E) :
    ∀ x ∈ multiplicitySpace α E W hW hα hWirr w₀ hw₀,
      b x ∈ multiplicitySpace α E W hW hα hWirr w₀ hw₀ := by
  intro x hx
  obtain ⟨T, hT, rfl⟩ := (mem_multiplicitySpace α E W hW hα hWirr w₀ hw₀).mp hx
  exact (mem_multiplicitySpace α E W hW hα hWirr w₀ hw₀).mpr
    ⟨b ∘L T, comp_mem_intertwiners α E W hW hbα hbE hT, rfl⟩

omit [CompleteSpace H] in
/-- A continuous linear map sending a set into itself preserves the closure of its span. -/
theorem mapsTo_closure_span (f : H →L[ℂ] H) (s : Set H) (hs : ∀ x ∈ s, f x ∈ s) :
    ∀ x ∈ (Submodule.span ℂ s).topologicalClosure,
      f x ∈ (Submodule.span ℂ s).topologicalClosure := by
  have h1 : Submodule.span ℂ s ≤ ((Submodule.span ℂ s).topologicalClosure).comap f.toLinearMap := by
    rw [Submodule.span_le]
    intro x hx
    exact (Submodule.span ℂ s).le_topologicalClosure (Submodule.subset_span (hs x hx))
  have h2 := Submodule.topologicalClosure_minimal _ h1
    ((Submodule.isClosed_topologicalClosure _).preimage f.continuous)
  exact fun x hx => h2 hx

/-- The values of the intertwiners. -/
def values : Set H := {x | ∃ T ∈ intertwiners α E W hW, ∃ w, T w = x}

variable (ℬ : Set (H →L[ℂ] H)) (hℬα : ∀ b ∈ ℬ, ∀ g, Commute b (α g))
  (hℬE : ∀ b ∈ ℬ, ∀ x ∈ E, b x ∈ E)
  (hirr : ∀ Q : Submodule ℂ H, Q ≤ E → IsClosed (Q : Set H) →
    (∀ g, ∀ x ∈ Q, α g x ∈ Q) → (∀ b ∈ ℬ, ∀ x ∈ Q, b x ∈ Q) → Q = ⊥ ∨ Q = E)
  (hWE : W ≤ E)

include hℬα hℬE hirr hWE hw₀ in
/-- The values of the intertwiners span a dense subspace of `E`. -/
theorem closure_span_values :
    (Submodule.span ℂ (values α E W hW)).topologicalClosure = E := by
  have hEc : IsClosed (E : Set H) := (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace E›).isClosed
  have hle : (Submodule.span ℂ (values α E W hW)).topologicalClosure ≤ E := by
    apply Submodule.topologicalClosure_minimal _ _ hEc
    rw [Submodule.span_le]
    rintro _ ⟨T, hT, w, rfl⟩
    exact hT.1 w
  rcases hirr _ hle (Submodule.isClosed_topologicalClosure _)
      (fun g => mapsTo_closure_span (α g) _ (by
        rintro _ ⟨T, hT, w, rfl⟩
        exact ⟨T, hT, restrictAction α W hW g w, hT.2 g w⟩))
      (fun b hb => mapsTo_closure_span b _ (by
        rintro _ ⟨T, hT, w, rfl⟩
        exact ⟨b ∘L T, comp_mem_intertwiners α E W hW (hℬα b hb) (hℬE b hb) hT, w, rfl⟩))
    with h | h
  · exfalso
    have hmem : (w₀ : H) ∈ (Submodule.span ℂ (values α E W hW)).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨W.subtypeL, subtype_mem_intertwiners α E W hW hWE, w₀, rfl⟩)
    rw [h, Submodule.mem_bot] at hmem
    have : w₀ = 0 := Subtype.ext hmem
    simp [this] at hw₀
  · exact h

include hw₀ in
/-- A vector orthogonal to the products of two Hilbert bases is orthogonal to every value. -/
theorem inner_eq_zero_of_basis {ι κ : Type*} (hb : HilbertBasis ι ℂ W)
    (eb : HilbertBasis κ ℂ (multiplicitySpace α E W hW hα hWirr w₀ hw₀)) (x : H)
    (hx : ∀ i k, inner ℂ x (((lift α E W hW hα hWirr w₀ hw₀ (eb k) : intertwiners α E W hW) :
      W →L[ℂ] H) (hb i)) = 0)
    {T : W →L[ℂ] H} (hT : T ∈ intertwiners α E W hW) (w : W) : inner ℂ x (T w) = 0 := by
  have h1 : ∀ k (w : W), inner ℂ x (((lift α E W hW hα hWirr w₀ hw₀ (eb k) :
      intertwiners α E W hW) : W →L[ℂ] H) w) = 0 := by
    intro k w
    have hs := (hb.hasSum_repr w).mapL
      ((innerSL ℂ x).comp ((lift α E W hW hα hWirr w₀ hw₀ (eb k) : intertwiners α E W hW) :
        W →L[ℂ] H))
    simp only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply, hx, smul_zero] at hs
    exact hs.unique hasSum_zero
  let m := evalPoint α E W hW hα hWirr w₀ hw₀ ⟨T, hT⟩
  have hTm := lift_eval α E W hW hα hWirr w₀ hw₀ ⟨T, hT⟩
  let Φ : multiplicitySpace α E W hW hα hWirr w₀ hw₀ →L[ℂ] ℂ :=
    (innerSL ℂ x).comp ((ContinuousLinearMap.apply ℂ H w).comp
      ((intertwiners α E W hW).subtypeL.comp
        (lift α E W hW hα hWirr w₀ hw₀).toContinuousLinearEquiv.toContinuousLinearMap))
  have hs := (eb.hasSum_repr m).mapL Φ
  have hz : ∀ k, Φ (eb.repr m k • eb k) = 0 := by
    intro k
    rw [map_smul]
    change eb.repr m k • inner ℂ x (((lift α E W hW hα hWirr w₀ hw₀ (eb k) :
      intertwiners α E W hW) : W →L[ℂ] H) w) = 0
    rw [h1 k w, smul_zero]
  simp only [hz] at hs
  have h2 : Φ m = inner ℂ x (T w) := by
    change inner ℂ x (((lift α E W hW hα hWirr w₀ hw₀ m : intertwiners α E W hW) :
      W →L[ℂ] H) w) = _
    rw [hTm]
  rw [← h2]
  exact hs.unique hasSum_zero

omit [CompleteSpace H] in
/-- A vector in the closure of a span, orthogonal to the generators, vanishes. -/
theorem eq_zero_of_mem_closure_span {s : Set H} {y : H}
    (hy : y ∈ (Submodule.span ℂ s).topologicalClosure) (h : ∀ x ∈ s, inner ℂ y x = 0) :
    y = 0 := by
  have hle : (Submodule.span ℂ s).topologicalClosure ≤
      LinearMap.ker ((innerSL ℂ y : H →L[ℂ] ℂ) : H →ₗ[ℂ] ℂ) := by
    refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
    rw [Submodule.span_le]
    intro x hx
    exact LinearMap.mem_ker.mpr (by simpa using h x hx)
  have h0 : inner ℂ y y = 0 := by simpa using LinearMap.mem_ker.mp (hle hy)
  exact inner_self_eq_zero.mp h0

/-- The products `T_k (h_i)` for Hilbert bases `h` of `W` and `e` of the multiplicity space. -/
def prodVec {ι κ : Type*} (hb : HilbertBasis ι ℂ W)
    (eb : HilbertBasis κ ℂ (multiplicitySpace α E W hW hα hWirr w₀ hw₀)) (p : ι × κ) : E :=
  ⟨((lift α E W hW hα hWirr w₀ hw₀ (eb p.2) : intertwiners α E W hW) : W →L[ℂ] H) (hb p.1),
    (lift_mem α E W hW hα hWirr w₀ hw₀ (eb p.2)).1 _⟩

theorem orthonormal_prodVec {ι κ : Type*} (hb : HilbertBasis ι ℂ W)
    (eb : HilbertBasis κ ℂ (multiplicitySpace α E W hW hα hWirr w₀ hw₀)) :
    Orthonormal ℂ (prodVec α E W hW hα hWirr w₀ hw₀ hb eb) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, k⟩ ⟨i', k'⟩
  rw [Submodule.coe_inner]
  change inner ℂ (((lift α E W hW hα hWirr w₀ hw₀ (eb k) : intertwiners α E W hW) :
      W →L[ℂ] H) (hb i)) (((lift α E W hW hα hWirr w₀ hw₀ (eb k') : intertwiners α E W hW) :
      W →L[ℂ] H) (hb i')) = _
  rw [inner_intertwiners α E W hW hα hWirr w₀ hw₀ (lift_mem α E W hW hα hWirr w₀ hw₀ _)
    (lift_mem α E W hW hα hWirr w₀ hw₀ _), lift_apply_w₀, lift_apply_w₀, ← Submodule.coe_inner,
    orthonormal_iff_ite.mp eb.orthonormal, orthonormal_iff_ite.mp hb.orthonormal]
  by_cases hi : i = i' <;> by_cases hk : k = k' <;> simp [hi, hk]

include hℬα hℬE hirr hWE in
theorem orthogonal_span_prodVec {ι κ : Type*} (hb : HilbertBasis ι ℂ W)
    (eb : HilbertBasis κ ℂ (multiplicitySpace α E W hW hα hWirr w₀ hw₀)) :
    (Submodule.span ℂ (Set.range (prodVec α E W hW hα hWirr w₀ hw₀ hb eb)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : ∀ p, inner ℂ (prodVec α E W hW hα hWirr w₀ hw₀ hb eb p) x = 0 := fun p =>
    (Submodule.mem_orthogonal _ x).mp hx _ (Submodule.subset_span ⟨p, rfl⟩)
  have hv : ∀ T ∈ intertwiners α E W hW, ∀ w, inner ℂ (x : H) (T w) = 0 := by
    intro T hT w
    refine inner_eq_zero_of_basis α E W hW hα hWirr w₀ hw₀ hb eb x (fun i k => ?_) hT w
    have h := hx' (i, k)
    rw [Submodule.coe_inner] at h
    rw [inner_eq_zero_symm]
    exact h
  have hxE : (x : H) ∈ (Submodule.span ℂ (values α E W hW)).topologicalClosure := by
    rw [closure_span_values α E W hW w₀ hw₀ ℬ hℬα hℬE hirr hWE]
    exact x.2
  exact Subtype.ext (eq_zero_of_mem_closure_span hxE (by
    rintro _ ⟨T, hT, w, rfl⟩
    exact hv T hT w))

include hℬα hℬE hirr hWE in
/-- **The product Hilbert basis** of `E`. -/
def prodBasis {ι κ : Type*} (hb : HilbertBasis ι ℂ W)
    (eb : HilbertBasis κ ℂ (multiplicitySpace α E W hW hα hWirr w₀ hw₀)) :
    HilbertBasis (ι × κ) ℂ E :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_prodVec α E W hW hα hWirr w₀ hw₀ hb eb)
    (orthogonal_span_prodVec α E W hW hα hWirr w₀ hw₀ ℬ hℬα hℬE hirr hWE hb eb)

theorem prodBasis_apply {ι κ : Type*} (hb : HilbertBasis ι ℂ W)
    (eb : HilbertBasis κ ℂ (multiplicitySpace α E W hW hα hWirr w₀ hw₀)) (p : ι × κ) :
    prodBasis α E W hW hα hWirr w₀ hw₀ ℬ hℬα hℬE hirr hWE hb eb p =
      prodVec α E W hW hα hWirr w₀ hw₀ hb eb p := by
  simp [prodBasis]

include hℬα hℬE hirr hWE in
/-- **Irreducibility of the multiplicity space** under the operators commuting with `α`. -/
theorem multiplicitySpace_irreducible (Q : Submodule ℂ H)
    (hQM : Q ≤ multiplicitySpace α E W hW hα hWirr w₀ hw₀) (hQc : IsClosed (Q : Set H))
    (hQinv : ∀ b ∈ ℬ, ∀ x ∈ Q, b x ∈ Q) :
    Q = ⊥ ∨ Q = multiplicitySpace α E W hW hα hWirr w₀ hw₀ := by
  have hEc : IsClosed (E : Set H) :=
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace E›).isClosed
  let S : Set H := {x | ∃ T ∈ intertwiners α E W hW, T w₀ ∈ Q ∧ ∃ w, T w = x}
  have hle : (Submodule.span ℂ S).topologicalClosure ≤ E := by
    apply Submodule.topologicalClosure_minimal _ _ hEc
    rw [Submodule.span_le]
    rintro _ ⟨T, hT, -, w, rfl⟩
    exact hT.1 w
  rcases hirr _ hle (Submodule.isClosed_topologicalClosure _)
      (fun g => mapsTo_closure_span (α g) _ (by
        rintro _ ⟨T, hT, hTQ, w, rfl⟩
        exact ⟨T, hT, hTQ, restrictAction α W hW g w, hT.2 g w⟩))
      (fun b hb => mapsTo_closure_span b _ (by
        rintro _ ⟨T, hT, hTQ, w, rfl⟩
        exact ⟨b ∘L T, comp_mem_intertwiners α E W hW (hℬα b hb) (hℬE b hb) hT,
          hQinv b hb _ hTQ, w, rfl⟩))
    with h | h
  · left
    rw [eq_bot_iff]
    intro q hq
    have hqM := hQM hq
    let m : multiplicitySpace α E W hW hα hWirr w₀ hw₀ := ⟨q, hqM⟩
    have hmem : q ∈ (Submodule.span ℂ S).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨_, lift_mem α E W hW hα hWirr w₀ hw₀ m,
          by rw [lift_apply_w₀]; exact hq, w₀, lift_apply_w₀ α E W hW hα hWirr w₀ hw₀ m⟩)
    rw [h] at hmem
    exact hmem
  · right
    apply le_antisymm hQM
    intro m hm
    have : CompleteSpace Q := hQc.completeSpace_coe
    let q := Q.starProjection m
    have hqQ : q ∈ Q := Q.starProjection_apply_mem m
    have hperp : m - q ∈ Qᗮ := Q.sub_starProjection_mem_orthogonal m
    let m' : multiplicitySpace α E W hW hα hWirr w₀ hw₀ := ⟨m - q, Submodule.sub_mem _ hm (hQM hqQ)⟩
    let S' := ((lift α E W hW hα hWirr w₀ hw₀ m' : intertwiners α E W hW) : W →L[ℂ] H)
    have hS' : S' ∈ intertwiners α E W hW := lift_mem α E W hW hα hWirr w₀ hw₀ m'
    have hS'w₀ : S' w₀ = m - q := lift_apply_w₀ α E W hW hα hWirr w₀ hw₀ m'
    have hzero : S' w₀ = 0 := by
      apply eq_zero_of_mem_closure_span (s := S)
      · rw [h]; exact hS'.1 w₀
      · rintro _ ⟨T, hT, hTQ, w, rfl⟩
        rw [inner_intertwiners α E W hW hα hWirr w₀ hw₀ hS' hT, hS'w₀]
        have : inner ℂ (m - q) (T w₀) = 0 := by
          rw [inner_eq_zero_symm]
          exact (Submodule.mem_orthogonal _ _).mp hperp _ hTQ
        rw [this, zero_mul]
    rw [hS'w₀, sub_eq_zero] at hzero
    rw [hzero]
    exact hqQ

section Trace

variable (X Y : H →L[ℂ] H) (XW : W →L[ℂ] W)
  (hX : ∀ T ∈ intertwiners α E W hW, ∀ w, X (T w) = T (XW w))
  (hYα : ∀ g, Commute Y (α g)) (hYE : ∀ x ∈ E, Y x ∈ E)

include hα hWirr hw₀ hX hYα hYE in
/-- The matrix coefficients of `X ∘ Y` between values of intertwiners. -/
theorem inner_comp_intertwiners {S T : W →L[ℂ] H} (hS : S ∈ intertwiners α E W hW)
    (hT : T ∈ intertwiners α E W hW) (w' w : W) :
    inner ℂ (S w') (X (Y (T w))) = inner ℂ (S w₀) (Y (T w₀)) * inner ℂ w' (XW w) := by
  have hYT := comp_mem_intertwiners α E W hW hYα hYE hT
  have h1 : X (Y (T w)) = (Y ∘L T) (XW w) := hX _ hYT w
  rw [h1, inner_intertwiners α E W hW hα hWirr w₀ hw₀ hS hYT]
  rfl

/-- The operator `m ↦ T_m c` from the multiplicity space to `E`. -/
def evalAt (c : W) : multiplicitySpace α E W hW hα hWirr w₀ hw₀ →L[ℂ] E :=
  ((ContinuousLinearMap.apply ℂ H c).comp ((intertwiners α E W hW).subtypeL.comp
    (lift α E W hW hα hWirr w₀ hw₀).toContinuousLinearEquiv.toContinuousLinearMap)).codRestrict E
    (fun m => (lift_mem α E W hW hα hWirr w₀ hw₀ m).1 c)

theorem evalAt_apply (c : W) (m : multiplicitySpace α E W hW hα hWirr w₀ hw₀) :
    (evalAt α E W hW hα hWirr w₀ hw₀ c m : H) =
      ((lift α E W hW hα hWirr w₀ hw₀ m : intertwiners α E W hW) : W →L[ℂ] H) c := rfl

include hX hYα hYE in
/-- If `X_W ≠ 0`, the compression of `Y` to the multiplicity space is trace class whenever the
compression of `X ∘ Y` to `E` is. -/
theorem isTraceClass_compression_multiplicitySpace (hXW0 : XW ≠ 0)
    (hXY : IsTraceClass (E.orthogonalProjectionOnto ∘L (X ∘L Y) ∘L E.subtypeL)) :
    IsTraceClass ((multiplicitySpace α E W hW hα hWirr w₀ hw₀).orthogonalProjectionOnto ∘L Y ∘L
      (multiplicitySpace α E W hW hα hWirr w₀ hw₀).subtypeL) := by
  obtain ⟨a, ha⟩ : ∃ a, XW a ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hXW0 (ContinuousLinearMap.ext h)
  set M := multiplicitySpace α E W hW hα hWirr w₀ hw₀
  set c : ℂ := inner ℂ (XW a) (XW a) with hc
  have hc0 : c ≠ 0 := inner_self_ne_zero.mpr ha
  let Va := evalAt α E W hW hα hWirr w₀ hw₀ a
  let Vb := evalAt α E W hW hα hWirr w₀ hw₀ (XW a)
  have key : (Vb.adjoint.comp (E.orthogonalProjectionOnto ∘L (X ∘L Y) ∘L E.subtypeL)).comp Va =
      c • (M.orthogonalProjectionOnto ∘L Y ∘L M.subtypeL) := by
    apply ContinuousLinearMap.ext
    intro m
    apply ext_inner_left ℂ
    intro m'
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      ContinuousLinearMap.smul_apply, inner_smul_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change inner ℂ (((lift α E W hW hα hWirr w₀ hw₀ m' : intertwiners α E W hW) : W →L[ℂ] H)
        (XW a)) (X (Y (((lift α E W hW hα hWirr w₀ hw₀ m : intertwiners α E W hW) :
          W →L[ℂ] H) a))) = c * inner ℂ (m' : H) (Y m)
    rw [inner_comp_intertwiners α E W hW hα hWirr w₀ hw₀ X Y XW hX hYα hYE
      (lift_mem α E W hW hα hWirr w₀ hw₀ m') (lift_mem α E W hW hα hWirr w₀ hw₀ m),
      lift_apply_w₀, lift_apply_w₀, mul_comm]
  have htc := (traceClassIdeal.{uH, uH} E M).2.2.2.2 _ Vb.adjoint Va hXY
  rw [key] at htc
  have h2 := (traceClassIdeal.{uH, uH} M M).2.2.1 c⁻¹ _ htc
  rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2

include hX hYα hYE hℬα hℬE hirr hWE in
/-- **The trace of `X ∘ Y` on `E` factors** as the trace of `X_W` on `W` times the trace of the
compression of `Y` to the multiplicity space. -/
theorem operatorTrace_compression_comp (hXW : IsTraceClass XW)
    (hXY : IsTraceClass (E.orthogonalProjectionOnto ∘L (X ∘L Y) ∘L E.subtypeL)) :
    operatorTrace (E.orthogonalProjectionOnto ∘L (X ∘L Y) ∘L E.subtypeL) =
      operatorTrace XW *
        operatorTrace ((multiplicitySpace α E W hW hα hWirr w₀ hw₀).orthogonalProjectionOnto ∘L
          Y ∘L (multiplicitySpace α E W hW hα hWirr w₀ hw₀).subtypeL) := by
  set M := multiplicitySpace α E W hW hα hWirr w₀ hw₀
  obtain ⟨sW, hb, -⟩ := exists_hilbertBasis ℂ W
  obtain ⟨sM, eb, -⟩ := exists_hilbertBasis ℂ M
  let B := prodBasis α E W hW hα hWirr w₀ hw₀ ℬ hℬα hℬE hirr hWE hb eb
  have hdiag : ∀ p : sW × sM,
      inner ℂ (B p) ((E.orthogonalProjectionOnto ∘L (X ∘L Y) ∘L E.subtypeL) (B p)) =
        inner ℂ (hb p.1) (XW (hb p.1)) *
          inner ℂ (eb p.2) ((M.orthogonalProjectionOnto ∘L Y ∘L M.subtypeL) (eb p.2)) := by
    intro p
    rw [inner_compression_apply, inner_compression_apply, prodBasis_apply]
    change inner ℂ (((lift α E W hW hα hWirr w₀ hw₀ (eb p.2) : intertwiners α E W hW) :
        W →L[ℂ] H) (hb p.1)) (X (Y (((lift α E W hW hα hWirr w₀ hw₀ (eb p.2) :
          intertwiners α E W hW) : W →L[ℂ] H) (hb p.1)))) = _
    rw [inner_comp_intertwiners α E W hW hα hWirr w₀ hw₀ X Y XW hX hYα hYE
      (lift_mem α E W hW hα hWirr w₀ hw₀ _) (lift_mem α E W hW hα hWirr w₀ hw₀ _),
      lift_apply_w₀, mul_comm]
  obtain ⟨-, htr⟩ := operatorTraceBasis _ _ _ B hXY
  rw [htr, traceIn]
  simp_rw [hdiag]
  by_cases hXW0 : XW = 0
  · subst hXW0
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right, zero_mul, tsum_zero]
    obtain ⟨-, h0⟩ := operatorTraceBasis _ (0 : W →L[ℂ] W) _ hb hXW
    rw [h0, traceIn]
    simp
  · have hYM := isTraceClass_compression_multiplicitySpace α E W hW hα hWirr w₀ hw₀ X Y XW hX hYα
      hYE hXW0 hXY
    obtain ⟨hs1, h1⟩ := operatorTraceBasis _ _ _ hb hXW
    obtain ⟨hs2, h2⟩ := operatorTraceBasis _ _ _ eb hYM
    rw [h1, h2, traceIn, traceIn, tsum_mul_tsum_of_summable_norm hs1 hs2]

end Trace

end Langlands.TraceFormula.L2Factorization
