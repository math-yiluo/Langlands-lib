module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Flatness and directed colimits

Let `{R_i, φ_{ii'}}` be a system of commutative rings over a directed set `I`, and let
`R = colim_i R_i` be its direct limit.

1. If `M` is an `R`-module which is flat as an `R_i`-module for every `i`, via the
   structure map `R_i → R`, then `M` is flat as an `R`-module.
2. For each `i` let `M_i` be a flat `R_i`-module, and for `i ≤ i'` let
   `f_{ii'} : M_i → M_{i'}` be a `φ_{ii'}`-semilinear map with `f_{ii} = id` and
   `f_{i'i''} ∘ f_{ii'} = f_{ii''}`. Then `M = colim_i M_i` is a flat `R`-module.

Over a fixed commutative ring, a directed colimit of flat modules is flat, and a directed
colimit of faithfully flat algebras is faithfully flat.

## Main definitions

* `StacksColimitRingsFlat.ColimitRing`: the colimit ring `colim_i R_i`.
* `StacksColimitRingsFlat.ColimitModule`: the `R`-module `colim_i (R ⊗_{R_i} M_i)`; it is
  identified with the colimit `colim_i M_i` of the abelian groups `M_i` in
  `StacksFrontier.RingTheory.Flat.DirectLimitColimitModule`.

## Main results

* `StacksColimitRingsFlat.flat_of_forall_flat`: part (1).
* `StacksColimitRingsFlat.colimitModule_flat`: part (2) for `ColimitModule M f`; part (2) for
  `colim_i M_i` itself, and the registration of both parts, are in
  `StacksFrontier.RingTheory.Flat.DirectLimitColimitModule`.
* `StacksColimitRingsFlat.flat_directLimit`, `directLimit_flat` and `colimit_flat_of_flat`:
  over a fixed commutative ring, a directed colimit of flat modules is flat.
* `StacksColimitRingsFlat.colimitStructMap_comp`: the cocone maps into `ColimitModule` are
  compatible with the transition maps.
* `faithfullyFlat_directLimit_of_faithfullyFlat`: a directed colimit of faithfully flat
  `R`-algebras is faithfully flat over `R`.
* `directLimit_map_injective`: a map of direct limits induced by injective component maps is
  injective.
-/

@[expose] public section

namespace StacksColimitRingsFlat

/-! ### A directed colimit of flat modules over a fixed ring -/

/-- If `g i : G i →ₗ[R] G' i` are injective and commute with the transition maps of two
directed systems (the target system being a `DirectedSystem`), then the induced map
`Module.DirectLimit.map g hg` on the colimits is injective. -/
private theorem flat_directLimit.map_inj_aux
    {R : Type*} [Semiring R] {ι : Type*} [Preorder ι] [DecidableEq ι] [Nonempty ι]
    [IsDirectedOrder ι]
    {G : ι → Type*} [(i : ι) → AddCommMonoid (G i)] [(i : ι) → Module R (G i)]
    {f : (i j : ι) → i ≤ j → G i →ₗ[R] G j}
    {G' : ι → Type*} [(i : ι) → AddCommMonoid (G' i)] [(i : ι) → Module R (G' i)]
    {f' : (i j : ι) → i ≤ j → G' i →ₗ[R] G' j}
    [DirectedSystem G' (fun i j h => (f' i j h : G' i → G' j))]
    (g : (i : ι) → G i →ₗ[R] G' i)
    (hg : ∀ (i j : ι) (h : i ≤ j), g j ∘ₗ f i j h = f' i j h ∘ₗ g i)
    (hinj : ∀ i, Function.Injective (g i)) :
    Function.Injective (Module.DirectLimit.map g hg) := by
  intro z w hzw
  obtain ⟨i, x, y, rfl, rfl⟩ := Module.DirectLimit.exists_of₂ z w
  rw [Module.DirectLimit.map_apply_of, Module.DirectLimit.map_apply_of] at hzw
  obtain ⟨j, hij, hj⟩ := Module.DirectLimit.exists_eq_of_of_eq hzw
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← hg i j hij] at hj
  rw [← Module.DirectLimit.of_f (hij := hij), ← Module.DirectLimit.of_f (hij := hij) (x := y),
    hinj j hj]

/-! ### The colimit ring and its structure maps -/

variable {ι : Type*} [Preorder ι]
variable (G : ι → Type*) [(i : ι) → CommRing (G i)]
variable (φ : (i j : ι) → i ≤ j → G i →+* G j)

/-! ### Flatness over every `R_i` implies flatness over the colimit ring -/

/-! ### The colimit of a semilinear system of modules -/

section ColimitModule

variable {G φ}
variable (M : ι → Type*) [(i : ι) → AddCommGroup (M i)] [(i : ι) → Module (G i) (M i)]
variable (f : (i j : ι) → (h : i ≤ j) → M i →ₛₗ[φ i j h] M j)

end ColimitModule

end StacksColimitRingsFlat

/-! ### A colimit of faithfully flat algebras is faithfully flat -/

@[expose] public section

/-! ### A colimit of flat modules is flat -/

@[expose] public section

open Module

/-- A map of direct limits induced by injective component maps is injective. -/
theorem directLimit_map_injective
    {R : Type*} [Ring R]
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] [DecidableEq ι]
    {G : ι → Type*} [(i : ι) → AddCommGroup (G i)] [(i : ι) → Module R (G i)]
    {f : (i j : ι) → i ≤ j → G i →ₗ[R] G j}
    {G' : ι → Type*} [(i : ι) → AddCommGroup (G' i)] [(i : ι) → Module R (G' i)]
    {f' : (i j : ι) → i ≤ j → G' i →ₗ[R] G' j}
    [DirectedSystem G' (fun i j h => f' i j h)]
    (g : (i : ι) → G i →ₗ[R] G' i)
    (hg : ∀ (i j : ι) (h : i ≤ j), g j ∘ₗ f i j h = f' i j h ∘ₗ g i)
    (hinj : ∀ i, Function.Injective (g i)) :
    Function.Injective (Module.DirectLimit.map g hg) := by
  exact StacksColimitRingsFlat.flat_directLimit.map_inj_aux g hg hinj

/-- Stacks 05UT: the direct limit (colimit) of a directed system of flat
$R$-modules is flat. -/
@[stacks 05UT]
theorem colimit_flat_of_flat
    {R : Type*} [CommRing R]
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] [DecidableEq ι]
    (G : ι → Type*) [(i : ι) → AddCommGroup (G i)] [(i : ι) → Module R (G i)]
    (f : (i j : ι) → i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (fun i j h => f i j h)]
    [∀ i, Module.Flat R (G i)] :
    Module.Flat R (Module.DirectLimit G f) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ p hp
  set e : TensorProduct R N (Module.DirectLimit G f) ≃ₗ[R]
      Module.DirectLimit (fun i ↦ TensorProduct R N (G i))
        (fun i j h ↦ LinearMap.lTensor N (f i j h)) :=
    TensorProduct.directLimitRight f N with he
  set e' : TensorProduct R N' (Module.DirectLimit G f) ≃ₗ[R]
      Module.DirectLimit (fun i ↦ TensorProduct R N' (G i))
        (fun i j h ↦ LinearMap.lTensor N' (f i j h)) :=
    TensorProduct.directLimitRight f N' with he'
  set g : (i : ι) → TensorProduct R N (G i) →ₗ[R] TensorProduct R N' (G i) :=
    fun i ↦ LinearMap.rTensor (G i) p with hgdef
  have hg : ∀ (i j : ι) (h : i ≤ j),
      g j ∘ₗ (LinearMap.lTensor N (f i j h)) =
        (LinearMap.lTensor N' (f i j h)) ∘ₗ g i := by
    intro i j h
    simp only [hgdef, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  have hginj : ∀ i, Function.Injective (g i) := fun _ ↦
    Module.Flat.rTensor_preserves_injective_linearMap p hp
  have hDinj : Function.Injective (Module.DirectLimit.map g hg) :=
    directLimit_map_injective g hg hginj
  have hsq : (LinearMap.rTensor (Module.DirectLimit G f) p) ∘ₗ (e.symm : _ →ₗ[R] _) =
      (e'.symm : _ →ₗ[R] _) ∘ₗ (Module.DirectLimit.map g hg) := by
    refine LinearMap.ext fun z ↦ Module.DirectLimit.induction_on z fun i nx ↦ ?_
    refine nx.inductionOn (fun n x ↦ ?_) (fun a b ha hb ↦ ?_)
    · have hgix : g i (n ⊗ₜ[R] x) = p n ⊗ₜ[R] x := by
        simp only [hgdef, LinearMap.rTensor_tmul]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, he',
        TensorProduct.directLimitRight_symm_of_tmul, LinearMap.rTensor_tmul,
        Module.DirectLimit.map_apply_of, hgix]
    · simp only [map_add, LinearMap.comp_apply] at *
      rw [ha, hb]
  have hcomp : Function.Injective
      ((LinearMap.rTensor (Module.DirectLimit G f) p) ∘ₗ (e.symm.toLinearMap)) := by
    rw [hsq]
    exact e'.symm.injective.comp hDinj
  intro a b hab
  refine e.injective (hcomp ?_)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply] using hab
