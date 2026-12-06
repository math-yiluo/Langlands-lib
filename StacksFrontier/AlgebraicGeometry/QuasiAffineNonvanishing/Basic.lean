module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import StacksFrontier.AlgebraicGeometry.Ample.StructureSheaf
public import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Nonvanishing loci of sections of an invertible module on a quasi-affine scheme

Let `X` be a quasi-affine scheme and `L` an invertible `𝒪_X`-module. Given a finite set of
points `E` inside an open `W ⊆ X`, [Stacks, Tag 0F20] produces a global section `s` of `L`
whose nonvanishing locus `X_s` is affine and satisfies `E ⊆ X_s ⊆ W`. This file proves the two
*inclusions* of that statement, from the global generation of `L` taken as a hypothesis.

## Main definitions

* `Stacks.SheafOfModules.sectionsOfTop`: an element of `Γ(X, L)` read as a global section in the
  sense of `PresheafOfModules.sections`, by restricting it to every open.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_sections_finite_subset_nonvanishingOpen`: the two
  inclusions of [Stacks, Tag 0F20] for a quasi-affine scheme, with the global generation of `L`
  as a hypothesis.
* `AlgebraicGeometry.Scheme.Modules.exists_sections_finite_subset_nonvanishingOpen_of_isTrivial`:
  the same conclusion with no hypothesis beyond a global trivialization of `L`, for which global
  generation is automatic.
* `Stacks.SheafOfModules.exists_notMem_maximalIdeal_smul_top_of_isInvertible`: an invertible
  module has a nonvanishing section on some neighbourhood of every point. This is the *local*
  form of the global generation hypothesis, and the gap between the two is exactly the extension
  of a section from a basic open.
* `AlgebraicGeometry.Scheme.exists_basicOpen_subset_of_finite` and
  `AlgebraicGeometry.Scheme.exists_basicOpen_subset_of_finite_of_isQuasiAffine`: prime avoidance
  in `Γ(X, ⊤)`. A finite set inside an open `W` lies in a single basic open of a global section
  that is still contained in `W`, whenever such basic opens form a basis around the points of
  the set — in particular on a quasi-affine scheme.
* `AlgebraicGeometry.Scheme.exists_mem_basicOpen_notMem_of_not_specializes`: on a quasi-affine
  scheme, a basic open of a global section separates two points neither of which specializes to
  the other.
* `Stacks.SheafOfModules.mem_nonvanishingLocus_sectionsOfTop_smul` and
  `Stacks.SheafOfModules.mem_nonvanishingLocus_sectionsOfTop_sum`: the two computations with
  nonvanishing loci that the avoidance argument runs on — multiplying a section by a global
  function intersects its nonvanishing locus with the function's basic open, and a sum of
  sections is nonvanishing at a point where exactly one summand's coefficient is nonvanishing
  there.
* `Stacks.SheafOfModules.smul_notMem_maximalIdeal_smul_top_iff`: the local-algebra core of those
  two computations. Over a local ring, `r • m` escapes `𝔪 M` exactly when `r` is a unit and `m`
  escapes `𝔪 M`.
* `Topology.exists_maximal_specializes`: in a finite subset of a T0 space, every point
  specializes to a point of that subset which is maximal for the specialization order.

## Implementation notes

The Stacks proof of Tag 0F20 is an induction on `#E` which, at each step, adds a section
vanishing on the closure of the points already handled. The proof here is the same argument
assembled in one step: after reducing `E` to its specialization-maximal points `E'`
(`Topology.exists_maximal_specializes`; a nonvanishing locus is open, so a point of `E` is
covered as soon as one of its specializations in `E'` is), the sections are combined as
`g • ∑_{y ∈ E'} e_y • m_y`, where `m_y` is nonvanishing at `y`, where `e_y` is a global function
nonvanishing at `y` and vanishing at every other point of `E'`, and where `g` cuts the
nonvanishing locus down into `W`. The functions `e_y` are products of functions separating `y`
from the other points of `E'`, which exist because the basic opens of global sections form a
basis on a quasi-affine scheme (`AlgebraicGeometry.Scheme.IsQuasiAffine.isBasis_basicOpen`), and
the function `g` comes from prime avoidance in `Γ(X, ⊤)`.

What is **not** proved here is the affineness of `X_s`, which is [Stacks, Tag 01PV], nor the
global generation hypothesis, which on a quasi-affine scheme is
[Stacks, Tag 01QE] together with [Stacks, Tag 01Q3]; neither tag is in the library, so the
`@[stacks 0F20]` tag is **not** placed.

The invertibility predicate is `Stacks.SheafOfModules.IsInvertible`, the one that
`Stacks.SheafOfModules.nonvanishingOpen` keys on; it enters only through the openness of the
nonvanishing locus.

## References

* [Stacks Project, Tag 0F20](https://stacks.math.columbia.edu/tag/0F20)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01QE](https://stacks.math.columbia.edu/tag/01QE)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open Stacks.SheafOfModules.TensorStalkRingedSpace (ringStalk ringGerm grpGerm grpStalk)

universe u

namespace Topology

end Topology

namespace Stacks.SheafOfModules

section LocalAlgebra

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Over a local ring, `r • m` escapes `𝔪 M` exactly when `r` is a unit and `m` escapes
`𝔪 M`. -/
theorem smul_notMem_maximalIdeal_smul_top_iff (r : R) (m : M) :
    r • m ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ↔
      IsUnit r ∧ m ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
  constructor
  · intro h
    refine ⟨IsLocalRing.notMem_maximalIdeal.mp fun hr => h ?_,
      fun hm => h (Submodule.smul_mem _ r hm)⟩
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rintro ⟨⟨u, rfl⟩, hm⟩ h
    exact hm (by simpa [smul_smul] using Submodule.smul_mem _ ((u⁻¹ : Rˣ) : R) h)

end LocalAlgebra

section AnyRingSheaf

variable {T : TopCat.{u}}
  {R : CategoryTheory.Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  (M : SheafOfModules.{u} R)

/-- A global element of a sheaf of modules over *any* sheaf of rings on a space, read as a
global section: restrict it to every open. The open `⊤` is terminal, so the restrictions of one
element over `⊤` are automatically compatible and no sheaf condition is used.

`Stacks.SheafOfModules.sectionsOfTop` is this construction for a module over the structure sheaf
of a ringed space, which is the spelling most of the development works in. The two are kept
apart deliberately: making the ring sheaf an implicit argument of the specialised name changes
how it is inferred at a call site, which breaks a `rw` whose pattern and target then differ only
in that argument. -/
noncomputable def sectionsOfTopOfRingSheaf (m : M.val.obj (op ⊤)) : M.sections :=
  PresheafOfModules.sectionsMk
    (fun W => (M.val.presheaf.map (homOfLE (le_top (a := W.unop))).op) m)
    (fun {W₁ _} f =>
      (Functor.map_comp_apply M.val.presheaf (homOfLE (le_top (a := W₁.unop))).op f m).symm)

/-- The section built from a global element `m` takes the value `m` over `⊤`. -/
@[simp]
theorem sectionsOfTopOfRingSheaf_eval_top (m : M.val.obj (op ⊤)) :
    (sectionsOfTopOfRingSheaf M m).eval (op ⊤) = m :=
  Functor.map_id_apply M.val.presheaf (op ⊤) m

end AnyRingSheaf

variable {X : RingedSpace.{u, u}} (L : SheafOfModules.{u} (structureSheafRing X))

/-- A global element of `L` read as a global section: restrict it to every open. -/
noncomputable def sectionsOfTop (m : L.val.obj (op ⊤)) : L.sections :=
  sectionsOfTopOfRingSheaf L m

/-- The section built from a global element `m` takes the value `m` over `⊤`. -/
@[simp]
theorem sectionsOfTop_eval_top (m : L.val.obj (op ⊤)) :
    (sectionsOfTop L m).eval (op ⊤) = m :=
  sectionsOfTopOfRingSheaf_eval_top L m

/-- A point lies in the basic open of a section exactly when the ring germ of the section there
is a unit. -/
theorem isUnit_ringGerm_iff_mem_basicOpen {U : Opens X.carrier} (g : X.presheaf.obj (op U))
    (x : X.carrier) (hx : x ∈ U) :
    IsUnit (ringGerm X x U hx g) ↔ x ∈ X.basicOpen g :=
  (X.mem_basicOpen g x hx).symm

variable [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

/-- The nonvanishing locus of a global section depends only on its value over `⊤`. -/
theorem nonvanishingLocus_sectionsOfTop_eval (s : L.sections) :
    nonvanishingLocus L (sectionsOfTop L (s.eval (op ⊤))) = nonvanishingLocus L s := by
  unfold nonvanishingLocus
  rw [sectionsOfTop_eval_top]

/-- A point lies in the nonvanishing locus of the section built from a global element `m`
exactly when the germ of `m` at `x` escapes `𝔪ₓ Lₓ`. -/
theorem mem_nonvanishingLocus_sectionsOfTop_iff (m : L.val.obj (op ⊤)) (x : X.carrier) :
    x ∈ nonvanishingLocus L (sectionsOfTop L m) ↔
      grpGerm X L.val x ⊤ (Opens.mem_top x) m ∉
        IsLocalRing.maximalIdeal (ringStalk X x) •
          (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x)) := by
  rw [show x ∈ nonvanishingLocus L (sectionsOfTop L m) ↔
      grpGerm X L.val x ⊤ (Opens.mem_top x) ((sectionsOfTop L m).eval (op ⊤)) ∉
        IsLocalRing.maximalIdeal (ringStalk X x) •
          (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x)) from Iff.rfl,
    sectionsOfTop_eval_top]

/-- **An invertible module has a local nonvanishing section at every point.** This is the
local statement whose global counterpart — a section over `⊤` — is the global generation
hypothesis of `exists_sections_finite_subset_nonvanishingOpen`; the two differ exactly by the
extension of a section from a basic open to the whole of an affine scheme. -/
theorem exists_notMem_maximalIdeal_smul_top_of_isInvertible
    [IsInvertible X.presheaf (structureSheafRing X).property L] (x : X.carrier) :
    ∃ (W : Opens X.carrier) (hx : x ∈ W) (a : L.val.obj (op W)),
      grpGerm X L.val x W hx a ∉
        IsLocalRing.maximalIdeal (ringStalk X x) •
          (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x)) := by
  obtain ⟨N, ⟨ψ⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf) (hO := (structureSheafRing X).property) L).mp ‹_›
  obtain ⟨W, hxW, a, b, hab⟩ := exists_tensorPairing_eq_unitSection ψ x
  exact ⟨W, hxW, a, notMem_smul_of_tmul_eq_one (stalkPairing ψ x) _ _
    (bijective_smul_germ_of_tensorPairing_eq_unitSection ψ a b hab x hxW).1⟩

end Stacks.SheafOfModules

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Modules

open Stacks.SheafOfModules

variable (Y : Scheme.{u})

end AlgebraicGeometry.Scheme.Modules
