# Sheets of a covering over a star-convex open set of the plane

Let `E` be a topological space, `Ψ : E → ℂ` and `S ⊆ ℂ`. The structure `IsSheeted Ψ S` holds
when `Ψ` is continuous, `S` is open and star-convex about some point (`StarConvex ℝ z S`), and
`Ψ` is a covering map over `S` (`IsCoveringMapOn Ψ S`). For `S = ∅`, `IsSheeted Ψ S` holds
exactly when `Ψ` is continuous. A nonempty open star-convex set is contractible and locally
path-connected, so a covering over it is trivial. This module proves that triviality in the
concrete form needed to compute cohomology of `Ψ ⁻¹' S`. Given `IsSheeted Ψ S` and a base
point `a₀ ∈ S`, the preimage `Ψ ⁻¹' S` splits into pairwise disjoint sheets indexed by the
fibre `Ψ ⁻¹' {a₀}`, each homeomorphic to `S` through `Ψ`. The sheets are open when `E` is
Hausdorff and the fibre over `a₀` is finite. Every statement below that needs `S` nonempty
takes a point of `S` as an argument.

## Sections

- `isPreconnected`: `S` is preconnected. An empty `S` is preconnected; a nonempty star-convex
  set contains its centre (`StarConvex.mem`) and is path-connected
  (`StarConvex.isPathConnected`).
- `existsUnique_section a x hx`: for `a ∈ S` and `x` with `Ψ x = a` there is exactly one
  continuous `σ : C(S, E)` with `σ a = x` and `Ψ ∘ σ = Subtype.val`. This is Mathlib's
  unique lifting theorem for coverings, `IsCoveringMapOn.existsUnique_continuousMap_lifts`,
  applied to the inclusion `S → ℂ`. The point `a` makes `S` nonempty, so `S` is contractible
  by `StarConvex.contractibleSpace`, hence simply connected, and it is locally path-connected
  as an open subset of `ℂ`.
- `section_eq`: two sections over `S` that agree at one point are equal.
- `sec hx`: the section through a point `x` with `Ψ x ∈ S`, with `sec_apply_self`,
  `comp_sec` and `apply_sec`.

## Sheets

Fix a base point `a₀ ∈ S`. For a point `e` of the fibre `Ψ ⁻¹' {a₀}`, `σ a₀ e` is the section
through `e` (`σ_base`: it sends `a₀` to `e`), and

`sheet a₀ e = {y | Ψ y ∈ S ∧ σ a₀ e (Ψ y) = y}`

is the image of that section.

- `sheet_subset`: `sheet a₀ e ⊆ Ψ ⁻¹' S`. `σ_mem_sheet`: every value of `σ a₀ e` lies in the
  sheet.
- `exists_mem_sheet`: each `y` with `Ψ y ∈ S` lies in some sheet. The section through `y`
  meets the fibre over `a₀` at some `e`, and then it equals `σ a₀ e` by `section_eq`.
- `eq_of_mem_sheet` and `sheet_disjoint`: sheets of distinct fibre points are disjoint. A
  common point would make the two sections agree there, so they would be equal by
  `section_eq`, and evaluating at `a₀` gives equal fibre points.
- `isOpen_sheet`: if `E` is Hausdorff and the fibre over `a₀` is finite, every sheet is open.
  Inside the subspace `Ψ ⁻¹' S` each sheet is closed, as the equalizer of the identity and
  `σ a₀ e ∘ Ψ`, and Hausdorff spaces have closed equalizers. The sheets cover `Ψ ⁻¹' S` and
  are pairwise disjoint, so a sheet is the complement of the finite union of the other
  sheets, which is closed. A sheet is therefore open in `Ψ ⁻¹' S`, which is open in `E`
  (`isOpen_preimage`).
- `sheetHomeomorph a₀ e : sheet a₀ e ≃ₜ S` is `Ψ`, with inverse `σ a₀ e`.
- `contractibleSpace_sheet`: each sheet is contractible, being homeomorphic to `S`, which is
  nonempty because it contains `a₀`.
- `apply_eq_of_mem_sheet`: let `T ⊆ S` be preconnected and `g` a locally constant function on
  `Ψ ⁻¹' T`. Then `g` takes at a point `y` of a sheet the same value as at the point of that
  sheet over any `a ∈ T`. The map `T → Ψ ⁻¹' T` given by `σ a₀ e` is continuous, and a
  locally constant function composed with it is constant on the preconnected space `T`.
  The point `y` is the value of this map at `Ψ y`.
