module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.Flat.UniversallyInjective

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Examples of universally exact sequences

Fix a commutative ring `R`. All modules are `R`-modules and all maps are
`R`-module homomorphisms. The tensor product `⊗` is taken over `R`.

This formalizes Example 10.82.2 of the Stacks project (tag 058J), in the section
on universally injective module maps.

## Definitions

* **Universally injective map.** Imported from
  `StacksFrontier.RingTheory.Flat.UniversallyInjective`:
  a map `f : M → N` is *universally injective* if for every `R`-module `Q` the
  induced map `f ⊗ id_Q : M ⊗ Q → N ⊗ Q` is injective.  In Lean `f ⊗ id_Q` is
  `LinearMap.rTensor Q f`.

* **Short exact sequence.** `0 → M₁ → M₂ → M₃ → 0` with `f₁` injective, `f₂`
  surjective and `range f₁ = ker f₂`.

* **Universally exact sequence.** A short exact sequence whose first map `f₁` is
  universally injective.  (As noted in the source, since `- ⊗ Q` is right exact,
  this single extra condition is equivalent to exactness of the tensored sequence.)

* **Split short exact sequence.** A short exact sequence whose surjection `f₂`
  admits an `R`-linear section `s : M₃ → M₂` with `f₂ ∘ s = id`.

* **Directed system of short exact sequences.** Indexed by a directed set `(I, ≤)`,
  a family of short exact sequences with transition maps that commute with the
  `f₁, f₂` and form directed systems.  Its colimit is the sequence of (filtered)
  colimits, with the induced maps; the colimits are `Module.DirectLimit` and the
  induced maps are `Module.DirectLimit.map`.

## Main results

1. A split short exact sequence is universally exact (equivalently, its `f₁` is
   universally injective).
2. The colimit of a directed system of universally exact sequences is universally
   exact.
3. (Corollary) The colimit of a directed system of split exact sequences is
   universally exact.

## Notes

* The forward reference of Example 058J ("conversely, any universally exact
  sequence arises in this way", Theorem 058K) is not part of the content here and
  is not formalized.
* "Directed" and "filtered" colimits agree in this `Ab`-enriched / abelian setting.
-/

@[expose] public section
universe u v

variable {R : Type u} [CommRing R]

namespace DirectedSES

variable {ι : Type v} [Preorder ι]
    {M₁ M₂ M₃ : ι → Type v}
    [∀ i, AddCommGroup (M₁ i)] [∀ i, Module R (M₁ i)]
    [∀ i, AddCommGroup (M₂ i)] [∀ i, Module R (M₂ i)]
    [∀ i, AddCommGroup (M₃ i)] [∀ i, Module R (M₃ i)]
    [DecidableEq ι]


end DirectedSES

namespace ColimHelper

open Module

variable {ι : Type v} [Preorder ι]
    {G G' : ι → Type v}
    [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    [∀ i, AddCommGroup (G' i)] [∀ i, Module R (G' i)]
    [DecidableEq ι]

variable [IsDirected ι (· ≤ ·)] [Nonempty ι]

end ColimHelper

-- ===== merged from StacksDraft.Ch10.Sec82.Tag058P =====

/-!
# Flatness in a universally exact sequence

Throughout, `R` is a commutative ring (with unit), and all modules are `R`-modules.
Tensor products are taken over `R`.

## Definitions

* Definition 1 (Flat module): An `R`-module `M` is flat if `- otimes_R M` is exact;
  equivalently, for every injective `R`-module homomorphism `g : N -> N'`, the induced
  map `id_M otimes g : M otimes_R N -> M otimes_R N'` is injective. We use Mathlib's
  `Module.Flat`.

* Definition 2 (Universally injective map): A homomorphism `f : M -> N` is universally
  injective if for every `R`-module `Q`, the map `f otimes id_Q : M otimes_R Q ->
  N otimes_R Q` is injective.

* Definition 3 (Universally exact sequence): A short exact sequence
  `0 -> M_1 ->[u] M_2 ->[v] M_3 -> 0` is universally exact if it is exact and the map
  `u : M_1 -> M_2` is universally injective. Equivalently, for every `Q` the tensored
  sequence `0 -> M_1 otimes Q -> M_2 otimes Q -> M_3 otimes Q -> 0` is short exact.

## Main results
Theorem (Stacks Tag 058P, Lemma 10.82.7): Let `R` be a commutative ring and let
`0 -> M_1 ->[u] M_2 ->[v] M_3 -> 0` be a universally exact sequence of `R`-modules.
Suppose that `M_2` is flat. Then `M_1` and `M_3` are flat.
-/

@[expose] public section
-- We work in a fixed universe `u`, over a fixed commutative ring `R : Type u`, with all
-- modules and the test module `Q` living in `Type u`. Flatness and universal injectivity
-- are robust under change of universe, so this is faithful to the (universe-agnostic)
-- mathematical statement.

variable {R : Type u} [CommRing R]

/--
The short exact sequence `0 -> M_1 ->[u] M_2 ->[v] M_3 -> 0` is *universally exact* if it
is a short exact sequence (`u` injective, `v` surjective, exact at `M_2`) and the map `u`
is universally injective. This is the second of the two notions of Stacks 058I; the first,
universally injective maps, is `UniversallyInjective`. -/
@[stacks 058I "universally exact"]
structure UniversallyExact
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (u : M₁ →ₗ[R] M₂) (v : M₂ →ₗ[R] M₃) : Prop where
  /-- The map `u` is injective. -/
  injective_u : Function.Injective u
  /-- The map `v` is surjective. -/
  surjective_v : Function.Surjective v
  /-- The sequence is exact at `M_2`: `range u = ker v`. -/
  exact : Function.Exact u v
  /-- The map `u` is universally injective (Definition 2). -/
  universally_injective_u : UniversallyInjective u

/-- `rTensor` and `lTensor` commute (naturality of the tensor product in both variables). -/
private theorem rTensor_comp_lTensor_comm {M M' N N' : Type u} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup N] [AddCommGroup N'] [Module R M] [Module R M'] [Module R N] [Module R N']
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    f.rTensor N' ∘ₗ g.lTensor M = g.lTensor M' ∘ₗ f.rTensor N := by
  rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

/-- **Theorem (Stacks Tag 058P, Lemma 10.82.7).**
Let `0 -> M_1 ->[u] M_2 ->[v] M_3 -> 0` be a universally exact sequence of `R`-modules
with `M_2` flat. Then `M_1` is flat and `M_3` is flat. -/
@[stacks 058P]
theorem UniversallyExact.flat_of_middle_flat
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (u : M₁ →ₗ[R] M₂) (v : M₂ →ₗ[R] M₃)
    (hue : UniversallyExact u v) (hM₂ : Module.Flat R M₂) :
    Module.Flat R M₁ ∧ Module.Flat R M₃ := by
  have hM₁ : Module.Flat R M₁ := by
    rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
    intro N N' _ _ _ _ g hg
    refine Function.Injective.of_comp (f := LinearMap.rTensor N' u) ?_
    rw [← LinearMap.coe_comp, rTensor_comp_lTensor_comm u g, LinearMap.coe_comp]
    exact (Module.Flat.lTensor_preserves_injective_linearMap g hg).comp
      (hue.universally_injective_u N)
  refine ⟨hM₁, ?_⟩
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ g hg
  set Qm : Submodule R N' := LinearMap.range g
  set π : N' →ₗ[R] (N' ⧸ Qm) := Qm.mkQ
  have hgπ : Function.Exact g π := LinearMap.exact_map_mkQ_range g
  have hπg : π ∘ₗ g = 0 := by
    ext x
    simpa using (hgπ.apply_apply_eq_zero x)
  have hrowN' : Function.Exact (LinearMap.rTensor N' u) (LinearMap.rTensor N' v) :=
    rTensor_exact N' hue.exact hue.surjective_v
  have hcolM₁ : Function.Exact (LinearMap.lTensor M₁ g) (LinearMap.lTensor M₁ π) :=
    lTensor_exact M₁ hgπ Qm.mkQ_surjective
  rw [injective_iff_map_eq_zero (LinearMap.lTensor M₃ g)]
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective N hue.surjective_v x
  have h1 : (LinearMap.rTensor N' v) ((LinearMap.lTensor M₂ g) y) = 0 :=
    (LinearMap.congr_fun (rTensor_comp_lTensor_comm v g) y).trans hx
  rw [hrowN'] at h1
  obtain ⟨z, hz⟩ := h1
  have h2 : (LinearMap.rTensor (N' ⧸ Qm) u) ((LinearMap.lTensor M₁ π) z) = 0 := by
    have e := LinearMap.congr_fun (rTensor_comp_lTensor_comm u π) z
    simp only [LinearMap.comp_apply] at e
    rw [e, hz, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hπg]
    simp
  have h3 : (LinearMap.lTensor M₁ π) z = 0 := hue.universally_injective_u (N' ⧸ Qm) h2
  rw [hcolM₁] at h3
  obtain ⟨w, hw⟩ := h3
  have h4 : (LinearMap.lTensor M₂ g) y = (LinearMap.lTensor M₂ g) ((LinearMap.rTensor N u) w) := by
    rw [← hz, ← hw]
    exact LinearMap.congr_fun (rTensor_comp_lTensor_comm u g) w
  rw [Module.Flat.lTensor_preserves_injective_linearMap g hg h4]
  exact (rTensor_exact N hue.exact hue.surjective_v).apply_apply_eq_zero w
