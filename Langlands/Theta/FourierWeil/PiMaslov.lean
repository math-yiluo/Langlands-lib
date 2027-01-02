import Langlands.Theta.FourierWeil.PiSymplectic
import Langlands.LinearAlgebra.Witt.MaslovCocycle

/-! # Witt and Maslov additivity for finite orthogonal sums -/

noncomputable section

namespace Langlands.Witt

open Langlands.LinearMap.BilinForm (isometryGroup)

universe u

variable {ι : Type} {k : Type u} [Field k] {V : ι → Type u}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

private def replaceComponent [DecidableEq ι] (k : Type u) [Field k] (V : ι → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (i : ι) :
    (V i × (∀ j, V j)) →ₗ[k] (∀ j, V j) where
  toFun x := Function.update x.2 i x.1
  map_add' x y := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]
  map_smul' r x := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]

variable [Invertible (2 : k)] [Fintype ι] [∀ i, FiniteDimensional k (V i)]

/-- Additivity after radical descent, with no regularity assumption on the summands. -/
theorem classOf_pi (q : ∀ i, QuadraticForm k (V i)) :
    classOf (QuadraticMap.pi q) = ∑ i, classOf (q i) := by
  classical
  let Q (s : Finset ι) : QuadraticForm k (∀ i, V i) := ∑ i ∈ s, (q i).comp (LinearMap.proj i)
  suffices ∀ s, classOf (Q s) = ∑ i ∈ s, classOf (q i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Q]
  | @insert i s hi ih =>
    let f := replaceComponent k V i
    have hf : Function.Surjective f := fun x => ⟨(x i, x), Function.update_eq_self i x⟩
    have he : (Q (insert i s)).comp f = (q i).prod (Q s) := by
      ext x
      change Q (insert i s) (Function.update x.2 i x.1) = q i x.1 + Q s x.2
      simp only [Q, sum_apply, Finset.sum_insert hi, add_apply, QuadraticMap.comp_apply,
        LinearMap.proj_apply, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj => congrArg (q j)
        (Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) x.1 x.2)
    rw [← classOf_comp (Q (insert i s)) f hf, he, classOf_prod, ih, Finset.sum_insert hi]

variable (η : ∀ i, LinearMap.BilinForm k (V i))
  (L M N : ∀ i, Submodule k (V i))

private def piTriples :
    (Submodule.pi Set.univ L × Submodule.pi Set.univ M × Submodule.pi Set.univ N) →ₗ[k]
    (∀ i, L i × M i × N i) where
  toFun x i := (piSubspaceEquiv L x.1 i, piSubspaceEquiv M x.2.1 i, piSubspaceEquiv N x.2.2 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem maslov_pi :
    maslov (piPairing η) (Submodule.pi Set.univ L) (Submodule.pi Set.univ M) (Submodule.pi Set.univ N) =
      ∑ i, maslov (η i) (L i) (M i) (N i) := by
  let q := fun i => maslovForm (η i) (L i) (M i) (N i)
  let f := piTriples L M N
  have hf : Function.Surjective f := fun x =>
    ⟨((piSubspaceEquiv L).symm (fun i => (x i).1), (piSubspaceEquiv M).symm (fun i => (x i).2.1),
      (piSubspaceEquiv N).symm (fun i => (x i).2.2)), rfl⟩
  have he : maslovForm (piPairing η) (Submodule.pi Set.univ L) (Submodule.pi Set.univ M)
      (Submodule.pi Set.univ N) = (QuadraticMap.pi q).comp f := by
    ext x
    simp only [maslovForm_apply, piPairing_apply, QuadraticMap.comp_apply, QuadraticMap.pi_apply,
      q, Finset.sum_add_distrib]
    rfl
  exact (congrArg classOf he).trans
    ((classOf_comp _ f hf).trans (classOf_pi q))

/-- Pair the two vectors at each index before forming the direct sum of doubled spaces. -/
def doubleComponents (k : Type u) [Field k] (V : ι → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] :
    ((∀ i, V i) × (∀ i, V i)) →ₗ[k] (∀ i, V i × V i) where
  toFun x i := (x.1 i, x.2 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Invertible (2 : k)] [∀ i, FiniteDimensional k (V i)] in
theorem doubleComponents_pair (x y : (∀ i, V i) × (∀ i, V i)) :
    piPairing (fun i => doubled (η i)) (doubleComponents k V x) (doubleComponents k V y) =
      doubled (piPairing η) x y := by
  change _ = -piPairing η x.1 y.1 + piPairing η x.2 y.2
  rw [piPairing_apply, piPairing_apply, piPairing_apply]
  change (∑ i, (-η i (x.1 i) (y.1 i) + η i (x.2 i) (y.2 i))) = _
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]

omit [Invertible (2 : k)] [∀ i, FiniteDimensional k (V i)] in
theorem doubleComponents_graph (g : ∀ i, isometryGroup (η i)) :
    (graph (piIsometry η g)).map (doubleComponents k V) =
      Submodule.pi Set.univ (fun i => graph (g i)) := by
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩ i _
    change y.2 = (piIsometry η g).val y.1 at hy
    exact congrFun hy i
  · intro x hx
    exact ⟨(fun i => (x i).1, fun i => (x i).2), funext fun i => hx i (Set.mem_univ i), rfl⟩

omit [Invertible (2 : k)] [∀ i, FiniteDimensional k (V i)] [Fintype ι] in
theorem doubleComponents_prod :
    ((Submodule.pi Set.univ L).prod (Submodule.pi Set.univ M)).map (doubleComponents k V) =
      Submodule.pi Set.univ (fun i => (L i).prod (M i)) := by
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩ i hi
    exact ⟨hy.1 i hi, hy.2 i hi⟩
  · intro x hx
    exact ⟨(fun i => (x i).1, fun i => (x i).2), ⟨fun i hi => (hx i hi).1,
      fun i hi => (hx i hi).2⟩, rfl⟩

theorem graphIndex_pi (g h : ∀ i, isometryGroup (η i)) :
    graphIndex (piPairing η) (piIsometry η g) (piIsometry η h) =
      ∑ i, graphIndex (η i) (g i) (h i) := by
  unfold graphIndex
  rw [← map_mul, ← map_one (piIsometry η), ← maslov_map _ _ _ _ _ _ (doubleComponents_pair η),
    doubleComponents_graph, doubleComponents_graph, doubleComponents_graph, maslov_pi]
  rfl

theorem graphComparison_pi (g : ∀ i, isometryGroup (η i)) :
    graphComparison (piPairing η) (Submodule.pi Set.univ L) (piIsometry η g) =
      ∑ i, graphComparison (η i) (L i) (g i) := by
  simp only [graphComparison, maslovPolygon_four, Finset.sum_add_distrib]
  rw [pi_translate, ← map_one (piIsometry η)]
  congr 1
  · rw [← maslov_map _ _ _ _ _ _ (doubleComponents_pair η), doubleComponents_prod,
      doubleComponents_graph, doubleComponents_graph, maslov_pi]
    rfl
  · rw [← maslov_map _ _ _ _ _ _ (doubleComponents_pair η), doubleComponents_prod,
      doubleComponents_graph, doubleComponents_prod, maslov_pi]

end Langlands.Witt
