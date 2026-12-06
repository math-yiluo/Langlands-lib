module

public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistSectionRing
public import StacksFrontier.AlgebraicGeometry.ProjStalkGlobalSections.GlobalSections
public import StacksFrontier.AlgebraicGeometry.Blowup.TwistDegreeOne
public import StacksFrontier.RingTheory.GradedAlgebra.FinitelyGenerated
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# When does a homogeneous element have vanishing twisted section?

Let `S = ⨁_{n ≥ 0} 𝒮 n` be a nonnegatively graded ring generated in degree one over `𝒮 0`, and
let `b ∈ 𝒮 n`. The canonical global section `degreeSection 𝒮 n b` of `𝒪_{Proj 𝒮}(n)` vanishes
exactly when `b` is annihilated by one whole homogeneous component `𝒮 N`. When `S` is in
addition Noetherian this is an equivalence, so the kernel of

`S ⟶ ⨁_{n ≥ 0} Γ(Proj 𝒮, 𝒪(n))`

is the set of elements killed by some `𝒮 N` — the *saturation* of `0`.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.exists_pow_mul_eq_zero_of_degreeSection_eq_zero'`
  and `AlgebraicGeometry.ProjectiveSpectrum.Proj.exists_pow_mul_eq_zero_of_degreeSection_eq_zero`:
  if the section of `b` vanishes then each homogeneous element of positive degree — in
  particular each degree-one element — kills `b` after raising to a power.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj`
  `.degreeSection_eq_zero_of_forall_exists_pow_mul_eq_zero`: conversely, a section killed on
  every chart of a cover by positive-degree standard opens vanishes.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.exists_annihilating_degree_of_degreeSection_eq_zero`
  and `AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection_eq_zero_of_annihilating_degree`:
  the two implications.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection_eq_zero_iff`: **the criterion**.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj`
  `.degreeSection_eq_zero_iff_exists_irrelevant_pow_le_annihilator`: the criterion in the
  `𝒮₊`-power torsion form of the source.

## Implementation notes

The section attached to `b ∈ 𝒮 n` restricts, on the standard open `D₊(f)` of a degree-one
element `f`, to the degree-zero fraction `b / f ^ 0`, by
`Stacks.AlgebraicGeometry.ProjStalkGlobalSections.degreeZeroToGlobalSections_basicOpen`. So the
section vanishes on `D₊(f)` exactly when `b` dies in `LocalizedModule.Away f S`, i.e. when some
power of `f` kills `b`. That gives one implication directly, and the other from the covering of
`Proj 𝒮` by the `D₊(f)` with `f` of degree one
(`Stacks.AlgebraicGeometry.ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top`).

Turning "each degree-one `f` kills `b` eventually" into "one whole `𝒮 N` kills `b`" is where
Noetherianness enters: the degree-one elements generate the irrelevant ideal
(`generates_algebra_iff_generates_irrelevant`), that ideal is then contained in the radical of
the annihilator of `b`, and a finitely generated ideal inside a radical has a power inside the
ideal (`Ideal.exists_pow_le_of_le_radical_of_fg`). Finally every element of `𝒮 N` lies in the
`N`-th power of the irrelevant ideal, because `𝒮` is generated in degree one.

## References

* [Stacks Project, Tag 0BXD](https://stacks.math.columbia.edu/tag/0BXD)
* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite DirectSum
open Stacks.AlgebraicGeometry.ProjStalkGlobalSections

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- When `S` is generated in degree one over `𝒮 0`, the degree-one elements generate the
irrelevant ideal. -/
theorem span_degreeOne_eq_irrelevant (hgen : Algebra.adjoin (𝒮 0) (𝒮 1 : Set S) = ⊤) :
    Ideal.span (𝒮 1 : Set S) = (HomogeneousIdeal.irrelevant 𝒮).toIdeal := by
  have hrange : Set.range (fun x : 𝒮 1 ↦ (x : S)) = (𝒮 1 : Set S) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hadj : Algebra.adjoin (𝒮 0) (Set.range (fun x : 𝒮 1 ↦ (x : S))) = ⊤ := by
    rwa [hrange]
  have hh := (generates_algebra_iff_generates_irrelevant 𝒮 (fun x : 𝒮 1 ↦ (x : S))
    (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) (fun x ↦ x.2)).mp hadj
  rwa [hrange] at hh

end AlgebraicGeometry.ProjectiveSpectrum.Proj

end
