import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Open preimages in a covering over a discrete product -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Topology TopologicalSpace Set

namespace Langlands.Topology

universe u

variable {I X Y E Z : Type u} [TopologicalSpace I] [DiscreteTopology I]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace Z]
variable (eB : X ≃ₜ I × Y) (eE : E ≃ₜ I × Z) (p : E → X) (q : Z → Y)
  (h : ∀ x, eB (p x) = Prod.map id q (eE x))

/-- The open induced on one copy of the base. -/
def productComponentOpen (O : Opens X) (i : I) : Opens Y :=
  ⟨(fun y => eB.symm (i, y)) ⁻¹' (O : Set X),
    O.isOpen.preimage (eB.symm.continuous.comp (continuous_const.prodMk continuous_id))⟩

private theorem productLabel_eq (O : Opens X) [PreconnectedSpace O] (x y : O) :
    (eB x.val).1 = (eB y.val).1 :=
  ((IsLocallyConstant.iff_continuous (fun z : O => (eB z.val).1)).mpr
    (continuous_fst.comp (eB.continuous.comp continuous_subtype_val))).apply_eq_of_preconnectedSpace x y

/-- Every component open with a label different from that of a point in a preconnected
open is empty. -/
theorem productComponentOpen_eq_bot_of_ne (O : Opens X) [PreconnectedSpace O] (x : O)
    {i : I} (hi : i ≠ (eB x.val).1) :
    productComponentOpen eB O i = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  let z : O := ⟨eB.symm (i, y), hy⟩
  have hz := productLabel_eq eB O z x
  exact (hi (by simpa [z] using hz)).elim

private theorem productComponentOpen_symm_label (O : Opens X) [PreconnectedSpace O]
    (x y : O) : eB.symm ((eB x.val).1, (eB y.val).2) = y.val := by
  rw [productLabel_eq eB O x y, Prod.eta, eB.symm_apply_apply]

private theorem productComponentOpen_mem_label (O : Opens X) [PreconnectedSpace O]
    (x y : O) : (eB y.val).2 ∈ productComponentOpen eB O (eB x.val).1 := by
  change eB.symm ((eB x.val).1, (eB y.val).2) ∈ O
  rw [productComponentOpen_symm_label eB O x y]
  exact y.property

omit [DiscreteTopology I] in
private theorem productComponentOpen_label_symm (j : I) (y : Y) : (eB (eB.symm (j, y))).2 = y := by
  rw [eB.apply_symm_apply]

/-- A preconnected open is homeomorphic to its open in the component of any of its points. -/
def productComponentOpenHomeomorph (O : Opens X) [PreconnectedSpace O] (x : O) :
    O ≃ₜ productComponentOpen eB O (eB x.val).1 where
  toFun y := ⟨(eB y.val).2, productComponentOpen_mem_label eB O x y⟩
  invFun y := ⟨eB.symm ((eB x.val).1, y.val), y.property⟩
  left_inv y := Subtype.ext (productComponentOpen_symm_label eB O x y)
  right_inv y := Subtype.ext (productComponentOpen_label_symm eB _ y.val)
  continuous_toFun := (continuous_snd.comp (eB.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (eB.symm.continuous.comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

/-- A point of a component open identifies that open with the entire preconnected open. -/
def productComponentOpenHomeomorphOfPoint (O : Opens X) [PreconnectedSpace O] {j : I}
    (y : productComponentOpen eB O j) : O ≃ₜ productComponentOpen eB O j := by
  let x : O := ⟨eB.symm (j, y.val), y.property⟩
  have h : (eB x.val).1 = j := by
    change (eB (eB.symm (j, y.val))).1 = j
    rw [eB.apply_symm_apply]
  exact h ▸ productComponentOpenHomeomorph eB O x

/-- Every component open of a preconnected open is preconnected, including the empty ones. -/
theorem preconnectedSpace_productComponentOpen (O : Opens X) [PreconnectedSpace O] (j : I) :
    PreconnectedSpace (productComponentOpen eB O j) := by
  cases isEmpty_or_nonempty (productComponentOpen eB O j) with
  | inl h => exact ⟨by rw [Set.univ_eq_empty_iff.mpr h]; exact isPreconnected_empty⟩
  | inr h =>
    obtain ⟨y⟩ := h
    let e := productComponentOpenHomeomorphOfPoint eB O y
    exact e.surjective.denseRange.preconnectedSpace e.continuous

/-- Over an open of the base, the preimages in the cover split by the original
labels. The open on each copy is cut out by the projection to the base. -/
def productComponentPreimageHomeomorph (O : Opens X) :
    (p ⁻¹' (O : Set X)) ≃ₜ Σ i : I, (q ⁻¹' (productComponentOpen eB O i : Set Y)) := by
  let T (i : I) := q ⁻¹' (productComponentOpen eB O i : Set Y)
  let U := p ⁻¹' (O : Set X)
  have he (i : I) (z : Z) : p (eE.symm (i, z)) = eB.symm (i, q z) := by
    apply eB.injective
    exact (h (eE.symm (i, z))).trans (by simp)
  let d : (Σ i, T i) ≃ U :=
    { toFun := fun x => ⟨eE.symm (x.1, x.2.val), by
        change p (eE.symm (x.1, x.2.val)) ∈ O
        rw [he]
        exact x.2.property⟩
      invFun := fun x => ⟨(eE x.val).1, (eE x.val).2, by
        change eB.symm ((eE x.val).1, q (eE x.val).2) ∈ O
        rw [← show eB (p x.val) = ((eE x.val).1, q (eE x.val).2) from h x.val,
          eB.symm_apply_apply]
        exact x.property⟩
      left_inv := by
        rintro ⟨i, z⟩
        have key : ∀ (w : I × Z) (_ : w = (i, z.val)) (hm : w.2 ∈ T w.1),
            (⟨w.1, ⟨w.2, hm⟩⟩ : Σ j, T j) = ⟨i, z⟩ := by
          rintro w rfl hm
          rfl
        exact key (eE (eE.symm (i, z.val))) (eE.apply_symm_apply (i, z.val)) _
      right_inv x := Subtype.ext (eE.symm_apply_apply x.val) }
  have hcont : Continuous d := continuous_sigma fun i =>
    (eE.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  have hopen : IsOpenMap d := by
    intro W hW
    have hcomp (i : I) : IsOpen ((Sigma.mk i) ⁻¹' W) := isOpen_sigma_iff.mp hW i
    choose V hV hEq using fun i => isOpen_induced_iff.mp (hcomp i)
    have heq : d '' W = ⋃ i, (fun x : U => eE x.val) ⁻¹' ({i} ×ˢ V i) := by
      ext x
      constructor
      · rintro ⟨⟨i, z⟩, hz, rfl⟩
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        change eE (eE.symm (i, z.val)) ∈ {i} ×ˢ V i
        rw [eE.apply_symm_apply]
        have hz' : z ∈ (Sigma.mk i) ⁻¹' W := hz
        rw [← hEq i] at hz'
        exact ⟨rfl, hz'⟩
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        let y := d.symm x
        have hy₁ : y.1 = i := hi.1
        have hy₂ : y.2.val ∈ V i := hi.2
        refine ⟨y, ?_, d.apply_symm_apply x⟩
        cases hy₁
        have hy' : y.2 ∈ Subtype.val ⁻¹' V y.1 := hy₂
        rw [hEq y.1] at hy'
        exact hy'
    rw [heq]
    exact isOpen_iUnion fun i => ((isOpen_discrete _).prod (hV i)).preimage
      (eE.continuous.comp continuous_subtype_val)
  exact (d.toHomeomorphOfContinuousOpen hcont hopen).symm

@[simp] theorem productComponentPreimageHomeomorph_index (O : Opens X) (x : p ⁻¹' (O : Set X)) :
    (productComponentPreimageHomeomorph eB eE p q h O x).1 = (eE x.val).1 := rfl

@[simp] theorem productComponentPreimageHomeomorph_val (O : Opens X) (x : p ⁻¹' (O : Set X)) :
    (productComponentPreimageHomeomorph eB eE p q h O x).2.val = (eE x.val).2 := rfl

section LocallyConstant

variable {V : I → Type u} [∀ i, TopologicalSpace (V i)]
variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- Locally constant functions on a disjoint union are families of locally
constant functions on the individual components. -/
def locallyConstantSigmaEquiv :
    LocallyConstant (Sigma V) M ≃ₗ[R] (∀ i, LocallyConstant (V i) M) where
  toFun f i := ⟨f ∘ Sigma.mk i, f.isLocallyConstant.comp_continuous continuous_sigmaMk⟩
  invFun v := ⟨fun x => v x.1 x.2, fun _ => isOpen_sigma_iff.mpr fun i => (v i).isLocallyConstant _⟩
  left_inv _ := LocallyConstant.ext fun ⟨_, _⟩ => rfl
  right_inv _ := funext fun _ => LocallyConstant.ext fun _ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end LocallyConstant

end Langlands.Topology
