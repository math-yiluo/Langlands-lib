import Langlands.Topology.CoveringContractibleLift

/-! # Compatible based sections of covering torsors -/

noncomputable section

set_option autoImplicit false

open CategoryTheory ContinuousMap

universe u v w

namespace Langlands.Topology

variable {A : Type u} [TopologicalSpace A] [ContractibleSpace A] (a : A)
variable {E : Type u} [TopologicalSpace E] {G : Type w} [Group G] [MulAction G E]
  [ContinuousConstSMul G E]
variable {p : E → A} (hp : IsCoveringMap p) (hSurj : Function.Surjective p)
  (hP : ∀ (g : G) (x : E), p (g • x) = p x)
  (hT : ∀ x y : E, p x = p y → ∃ g : G, g • x = y)
  (e : E) (he : p e = a)

include hp hSurj hP hT he in
/-- Over a contractible base a covering torsor has a section through any given lift. -/
theorem exists_basedCoveringSection : ∃ s : C(A, E), p ∘ s = id ∧ s a = e := by
  obtain ⟨s, hs⟩ := exists_coveringLift_of_contractible hp hSurj (ContinuousMap.id A)
  have hsa : p (s a) = a := congrFun hs a
  obtain ⟨g, hg⟩ := hT (s a) e (hsa.trans he.symm)
  refine ⟨⟨fun x => g • s x, s.continuous.const_smul g⟩, ?_, hg⟩
  funext x
  exact (hP g (s x)).trans (congrFun hs x)

section Tower

variable {I : Type v} [Category I] (T : I ⥤ TopCat.{u})
  (q : T ⟶ (Functor.const I).obj (TopCat.of A))
  (hq : ∀ i, IsCoveringMap (q.app i))
  (e₀ : ∀ i, T.obj i) (he₀ : ∀ i, q.app i (e₀ i) = a)
  (hmap : ∀ {i j : I} (f : i ⟶ j), T.map f (e₀ i) = e₀ j)
  (hs : ∀ i, ∃ s : C(A, T.obj i), q.app i ∘ s = id ∧ s a = e₀ i)

/-- Pick based sections of the covering maps, using the given compatible lifts of the base point. -/
def coveringSections (i : I) : C(A, T.obj i) := Classical.choose (hs i)

omit [ContractibleSpace A] in
@[simp] theorem coveringSections_proj (i : I) (x : A) :
    q.app i (coveringSections a T q e₀ hs i x) = x :=
  congrFun (Classical.choose_spec (hs i)).1 x

omit [ContractibleSpace A] in
@[simp] theorem coveringSections_base (i : I) : coveringSections a T q e₀ hs i a = e₀ i :=
  (Classical.choose_spec (hs i)).2

include hq hmap in
/-- The based sections are compatible with every map in the tower. -/
theorem coveringSections_naturality {i j : I} (f : i ⟶ j) (x : A) :
    T.map f (coveringSections a T q e₀ hs i x) = coveringSections a T q e₀ hs j x := by
  let si := coveringSections a T q e₀ hs i
  let sj := coveringSections a T q e₀ hs j
  change T.map f (si x) = sj x
  apply congrFun ((hq j).eq_of_comp_eq ((T.map f).hom.continuous.comp si.continuous) sj.continuous ?_ a ?_) x
  · funext y
    have hn := ConcreteCategory.congr_hom (q.naturality f) (si y)
    exact (hn.trans (coveringSections_proj a T q e₀ hs i y)).trans
      (coveringSections_proj a T q e₀ hs j y).symm
  · simp [si, sj, hmap f]

end Tower

end Langlands.Topology
