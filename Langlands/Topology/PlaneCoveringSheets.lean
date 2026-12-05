import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Sheets of a covering of a star-convex open set of the plane -/

noncomputable section

open Topology

set_option autoImplicit false

namespace Langlands.Topology.PlaneCoveringSheets

variable {E : Type*} [TopologicalSpace E] {Ψ : E → ℂ} {S : Set ℂ}

/-- `S` is an open star-convex subset of the plane over which the continuous map `Ψ` is a
covering map. -/
structure IsSheeted (Ψ : E → ℂ) (S : Set ℂ) : Prop where
  continuous : Continuous Ψ
  isOpen : IsOpen S
  starConvex : ∃ z, StarConvex ℝ z S
  covering : IsCoveringMapOn Ψ S

namespace IsSheeted

variable (h : IsSheeted Ψ S)
include h

theorem isPreconnected : IsPreconnected S := by
  obtain ⟨z, hz⟩ := h.starConvex
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS]
    exact isPreconnected_empty
  · exact (StarConvex.isPathConnected hz (hz.mem hS)).isConnected.isPreconnected

theorem isOpen_preimage : IsOpen (Ψ ⁻¹' S) := h.isOpen.preimage h.continuous

/-- A continuous section of `Ψ` over `S` through a given point exists and is unique. -/
theorem existsUnique_section (a : S) (x : E) (hx : Ψ x = a) :
    ∃! σ : C(S, E), σ a = x ∧ Ψ ∘ σ = Subtype.val := by
  obtain ⟨z, hz⟩ := h.starConvex
  have : ContractibleSpace S := hz.contractibleSpace ⟨a.1, a.2⟩
  have : LocallyPathConnectedSpace S := h.isOpen.locallyPathConnectedSpace
  exact h.covering.existsUnique_continuousMap_lifts ⟨Subtype.val, continuous_subtype_val⟩ hx
    (fun a => a.2)

/-- Two sections over `S` agreeing at one point are equal. -/
theorem section_eq {σ τ : C(S, E)} (hσ : Ψ ∘ σ = Subtype.val) (hτ : Ψ ∘ τ = Subtype.val)
    (a : S) (he : σ a = τ a) : σ = τ :=
  (h.existsUnique_section a (σ a) (congrFun hσ a)).unique ⟨rfl, hσ⟩ ⟨he.symm, hτ⟩

/-- The section of `Ψ` over `S` through a point of `Ψ ⁻¹' S`. -/
def sec {x : E} (hx : Ψ x ∈ S) : C(S, E) :=
  (h.existsUnique_section ⟨Ψ x, hx⟩ x rfl).exists.choose

theorem sec_apply_self {x : E} (hx : Ψ x ∈ S) : h.sec hx ⟨Ψ x, hx⟩ = x :=
  (h.existsUnique_section ⟨Ψ x, hx⟩ x rfl).exists.choose_spec.1

theorem comp_sec {x : E} (hx : Ψ x ∈ S) : Ψ ∘ h.sec hx = Subtype.val :=
  (h.existsUnique_section ⟨Ψ x, hx⟩ x rfl).exists.choose_spec.2

theorem apply_sec {x : E} (hx : Ψ x ∈ S) (a : S) : Ψ (h.sec hx a) = a :=
  congrFun (h.comp_sec hx) a

variable (a₀ : S)

omit [TopologicalSpace E] h in
theorem mem_of_mem_fiber (e : Ψ ⁻¹' {(a₀ : ℂ)}) : Ψ e.1 ∈ S := by
  have : Ψ e.1 = a₀ := e.2
  rw [this]
  exact a₀.2

/-- The section through a point `e` of the fibre over the base point `a₀`. -/
def σ (e : Ψ ⁻¹' {(a₀ : ℂ)}) : C(S, E) := h.sec (mem_of_mem_fiber a₀ e)

theorem apply_σ (e : Ψ ⁻¹' {(a₀ : ℂ)}) (a : S) : Ψ (h.σ a₀ e a) = a := h.apply_sec _ a

theorem comp_σ (e : Ψ ⁻¹' {(a₀ : ℂ)}) : Ψ ∘ h.σ a₀ e = Subtype.val := h.comp_sec _

theorem σ_base (e : Ψ ⁻¹' {(a₀ : ℂ)}) : h.σ a₀ e a₀ = e.1 := by
  calc h.σ a₀ e a₀ = h.σ a₀ e ⟨Ψ e.1, mem_of_mem_fiber a₀ e⟩ :=
        congrArg (h.σ a₀ e) (Subtype.ext (show Ψ e.1 = a₀ from e.2)).symm
    _ = e.1 := h.sec_apply_self _

/-- The sheet of `Ψ ⁻¹' S` through the point `e` of the fibre over `a₀`. -/
def sheet (e : Ψ ⁻¹' {(a₀ : ℂ)}) : Set E := {y | ∃ hy : Ψ y ∈ S, h.σ a₀ e ⟨Ψ y, hy⟩ = y}

theorem sheet_subset (e : Ψ ⁻¹' {(a₀ : ℂ)}) : h.sheet a₀ e ⊆ Ψ ⁻¹' S := fun _ hy => hy.fst

theorem σ_mem_sheet (e : Ψ ⁻¹' {(a₀ : ℂ)}) (a : S) : h.σ a₀ e a ∈ h.sheet a₀ e := by
  have hΨ := h.apply_σ a₀ e a
  refine ⟨hΨ ▸ a.2, ?_⟩
  congr 1
  exact Subtype.ext hΨ

theorem exists_mem_sheet {y : E} (hy : Ψ y ∈ S) : ∃ e, y ∈ h.sheet a₀ e := by
  refine ⟨⟨h.sec hy a₀, h.apply_sec hy a₀⟩, hy, ?_⟩
  have : h.σ a₀ ⟨h.sec hy a₀, h.apply_sec hy a₀⟩ = h.sec hy :=
    h.section_eq (h.comp_σ a₀ _) (h.comp_sec hy) a₀ (h.σ_base a₀ _)
  rw [this, h.sec_apply_self]

theorem eq_of_mem_sheet {e e' : Ψ ⁻¹' {(a₀ : ℂ)}} {y : E} (he : y ∈ h.sheet a₀ e)
    (he' : y ∈ h.sheet a₀ e') : e = e' := by
  obtain ⟨hy, h₁⟩ := he
  obtain ⟨hy', h₂⟩ := he'
  have : h.σ a₀ e = h.σ a₀ e' :=
    h.section_eq (h.comp_σ a₀ e) (h.comp_σ a₀ e') ⟨Ψ y, hy⟩ (h₁.trans h₂.symm)
  apply Subtype.ext
  rw [← h.σ_base a₀ e, ← h.σ_base a₀ e', this]

theorem sheet_disjoint {e e' : Ψ ⁻¹' {(a₀ : ℂ)}} (hne : e ≠ e') :
    Disjoint (h.sheet a₀ e) (h.sheet a₀ e') :=
  Set.disjoint_left.mpr fun _ he he' => hne (h.eq_of_mem_sheet a₀ he he')

/-- Each sheet is open, when `E` is Hausdorff and the fibre over `a₀` is finite: the sheets
are closed in `Ψ ⁻¹' S`, pairwise disjoint and finitely many, and they cover `Ψ ⁻¹' S`. -/
theorem isOpen_sheet [T2Space E] [Finite (Ψ ⁻¹' {(a₀ : ℂ)})] (e : Ψ ⁻¹' {(a₀ : ℂ)}) :
    IsOpen (h.sheet a₀ e) := by
  let Z : Ψ ⁻¹' {(a₀ : ℂ)} → Set (Ψ ⁻¹' S) := fun e =>
    {w | h.σ a₀ e ⟨Ψ w.1, w.2⟩ = w.1}
  have hZc : ∀ e, IsClosed (Z e) := fun e =>
    isClosed_eq ((h.σ a₀ e).continuous.comp
      ((h.continuous.comp continuous_subtype_val).subtype_mk _)) continuous_subtype_val
  have hZ : Z e = (⋃ e' : {e' // e' ≠ e}, Z e'.1)ᶜ := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro hw e' hw'
      exact e'.2 (h.eq_of_mem_sheet a₀ ⟨w.2, hw'⟩ ⟨w.2, hw⟩)
    · intro hw
      obtain ⟨e', he'⟩ := h.exists_mem_sheet a₀ w.2
      by_cases hee : e' = e
      · subst hee
        exact he'.snd
      · exact absurd he'.snd (hw ⟨e', hee⟩)
  have hZo : IsOpen (Z e) := by
    rw [hZ]
    exact (isClosed_iUnion_of_finite fun e' : {e' // e' ≠ e} => hZc e'.1).isOpen_compl
  have : h.sheet a₀ e = Subtype.val '' Z e := by
    ext y
    constructor
    · rintro ⟨hy, hσ⟩
      exact ⟨⟨y, hy⟩, hσ, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
  rw [this]
  exact h.isOpen_preimage.isOpenMap_subtype_val _ hZo

/-- A sheet is homeomorphic to `S` through `Ψ`. -/
def sheetHomeomorph (e : Ψ ⁻¹' {(a₀ : ℂ)}) : h.sheet a₀ e ≃ₜ S where
  toFun y := ⟨Ψ y.1, y.2.fst⟩
  invFun a := ⟨h.σ a₀ e a, h.σ_mem_sheet a₀ e a⟩
  left_inv y := Subtype.ext y.2.snd
  right_inv a := Subtype.ext (h.apply_σ a₀ e a)
  continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (h.σ a₀ e).continuous.subtype_mk _

theorem contractibleSpace_sheet (e : Ψ ⁻¹' {(a₀ : ℂ)}) : ContractibleSpace (h.sheet a₀ e) := by
  obtain ⟨z, hz⟩ := h.starConvex
  have : ContractibleSpace S := hz.contractibleSpace ⟨a₀.1, a₀.2⟩
  exact (h.sheetHomeomorph a₀ e).contractibleSpace

/-- A locally constant function on the preimage of a preconnected subset `T` of `S` takes the
same value at all points of `T`-part of a sheet. -/
theorem apply_eq_of_mem_sheet {Y : Type*} {T : Set ℂ} (hTS : T ⊆ S) (hT : IsPreconnected T)
    (g : Ψ ⁻¹' T → Y) (hg : IsLocallyConstant g) (e : Ψ ⁻¹' {(a₀ : ℂ)}) (y : Ψ ⁻¹' T)
    (hy : y.1 ∈ h.sheet a₀ e) (a : T) :
    g y = g ⟨h.σ a₀ e ⟨a.1, hTS a.2⟩, by
      change Ψ _ ∈ T
      rw [h.apply_σ]
      exact a.2⟩ := by
  have : PreconnectedSpace T := Subtype.preconnectedSpace hT
  let τ : T → Ψ ⁻¹' T := fun b => ⟨h.σ a₀ e ⟨b.1, hTS b.2⟩, by
    change Ψ _ ∈ T
    rw [h.apply_σ]
    exact b.2⟩
  have hτ : Continuous τ :=
    ((h.σ a₀ e).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hyτ : τ ⟨Ψ y.1, y.2⟩ = y := Subtype.ext hy.snd
  rw [← hyτ]
  exact (hg.comp_continuous hτ).apply_eq_of_preconnectedSpace _ _

end IsSheeted

end Langlands.Topology.PlaneCoveringSheets
