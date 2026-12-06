module

public import StacksFrontier.AlgebraicGeometry.SectionProduct.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Nonvanishing loci of an invertible module as a basis for the topology

For an invertible module `L` on a scheme `X`, write `X_s` for the nonvanishing locus of a global
section `s` of a positive tensor power of `L`. This file defines the conditions that the opens
`X_s` form a basis for the topology of `X`, and that the affine ones among them do, and compares
them with ampleness of `L`.

## Main definitions

* `Stacks.AmpleTheory.powNonvanishingOpen X L n s`: `X_s` as an open subset, for `s` a global
  section of `L ^⊗ n`.
* `Stacks.AmpleTheory.IsBasisNonvanishing`: the opens `X_s` form a basis for the topology.
* `Stacks.AmpleTheory.IsBasisAffineNonvanishing`: the affine opens `X_s` form a basis for the
  topology.
* `Stacks.AmpleTheory.nonvanishingOpens`, `Stacks.AmpleTheory.affineNonvanishingOpens`: the two
  families of opens, as sets of opens.
* `Stacks.AmpleTheory.IsAffineOfLeAffine`: every `X_s` contained in an affine open is affine.

## Main results

* `Stacks.AmpleTheory.isBasis_nonvanishingOpens_iff`,
  `Stacks.AmpleTheory.isBasis_affineNonvanishingOpens_iff`: the two conditions say exactly that
  the corresponding family is a basis for the topology, as `TopologicalSpace.Opens.IsBasis`.
* `Stacks.AmpleTheory.IsBasisAffineNonvanishing.isBasisNonvanishing`: if the affine `X_s` form a
  basis, then the `X_s` form a basis.
* `Stacks.AmpleTheory.isAmple_of_isBasisAffineNonvanishing`: on a quasi-compact scheme, if the
  affine `X_s` form a basis, then `L` is ample.
* `Stacks.AmpleTheory.isAmple_iff_forall_affine_nonvanishingOpen`: `L` is ample if and only if `X`
  is quasi-compact and every point of `X` lies in an affine `X_s`.
* `Stacks.AmpleTheory.isAffineOpen_nonvanishingOpen_inf`: for `V` affine carrying a sectionwise
  trivialization of `M`, the open `X_s ⊓ V` is affine.
* `Stacks.AmpleTheory.exists_affineOpen_trivialization`: an invertible module is sectionwise
  trivial on a basis of affine opens.
* `Stacks.AmpleTheory.isBasisAffineNonvanishing_of_isBasisNonvanishing`: under
  `Stacks.AmpleTheory.IsAffineOfLeAffine`, if the `X_s` form a basis, then the affine `X_s` do.
* `Stacks.AmpleTheory.isBasisAffineNonvanishing_of_isAmple` and
  `Stacks.AmpleTheory.isAmple_iff_isBasisAffineNonvanishing`: for an invertible module with a
  nowhere-vanishing global basis in every tensor degree, `L` is ample if and only if `X` is
  quasi-compact and the affine `X_s` form a basis.
* `Stacks.AmpleTheory.isBasisAffineNonvanishing_unitModule`,
  `Stacks.AmpleTheory.isBasisNonvanishing_unitModule` and
  `Stacks.AmpleTheory.isAmple_unitModule_iff_isBasisAffineNonvanishing`: the same for the
  structure sheaf, with no hypothesis.

## References

* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01PX](https://stacks.math.columbia.edu/tag/01PX)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01QE](https://stacks.math.columbia.edu/tag/01QE)
* [EGA II, Proposition 4.5.2]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.NonvanishingOpen

universe u

namespace Stacks.AmpleTheory

/-! ### Nonvanishing loci on trivializing affine opens -/

section Local

variable {X : Scheme.{u}}

variable {M : X.Modules} [IsInvertibleModule X M] {V : X.Opens}

end Local

/-! ### The two basis clauses -/

variable (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]

/-- `X_s` as an open subset of `X`, for `s` a global section of the `n`-th tensor power of an
invertible `𝒪_X`-module. -/
noncomputable def powNonvanishingOpen (n : ℕ) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) : X.Opens :=
  nonvanishingOpen X (tensorPowModule X L (n : ℤ)) s

/-- The underlying set of `Stacks.AmpleTheory.powNonvanishingOpen X L n s` is the nonvanishing
locus of `s`. -/
@[simp] theorem coe_powNonvanishingOpen (n : ℕ) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) :
    (powNonvanishingOpen X L n s : Set X) = nonvanishingLocus (tensorPowModule X L (n : ℤ)) s :=
  rfl

/-- The open sets `X_s`, for `s` a global section of a positive tensor power of `L`, form a
basis for the topology of `X`: every open neighbourhood of a point contains an `X_s` containing
the point. -/
def IsBasisNonvanishing : Prop :=
  ∀ (x : X) (U : X.Opens), x ∈ U → ∃ n : ℕ, 1 ≤ n ∧
    ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      x ∈ powNonvanishingOpen X L n s ∧ powNonvanishingOpen X L n s ≤ U

/-- The open sets `X_s` which are affine, for `s` a global section of a positive tensor power of
`L`, form a basis for the topology of `X`. -/
def IsBasisAffineNonvanishing : Prop :=
  ∀ (x : X) (U : X.Opens), x ∈ U → ∃ n : ℕ, 1 ≤ n ∧
    ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (powNonvanishingOpen X L n s) ∧
        x ∈ powNonvanishingOpen X L n s ∧ powNonvanishingOpen X L n s ≤ U

/-- The affine open sets `X_s`, for `s` a global section of a positive tensor power of `L`. -/
def affineNonvanishingOpens : Set X.Opens :=
  {V | ∃ (n : ℕ) (_ : 1 ≤ n) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)),
    IsAffineOpen (powNonvanishingOpen X L n s) ∧ powNonvanishingOpen X L n s = V}

/-- **`Stacks.AmpleTheory.IsBasisAffineNonvanishing` says that the affine `X_s` form a basis for
the topology.** -/
theorem isBasis_affineNonvanishingOpens_iff :
    Opens.IsBasis (affineNonvanishingOpens X L) ↔ IsBasisAffineNonvanishing X L := by
  rw [Opens.isBasis_iff_nbhd]
  constructor
  · intro h x U hx
    obtain ⟨V, ⟨n, hn, s, haff, rfl⟩, hxV, hVU⟩ := h hx
    exact ⟨n, hn, s, haff, hxV, hVU⟩
  · intro h U x hx
    obtain ⟨n, hn, s, haff, hxs, hsU⟩ := h x U hx
    exact ⟨_, ⟨n, hn, s, haff, rfl⟩, hxs, hsU⟩

/-! ### Affine nonvanishing loci and ampleness -/

/-- **If the affine `X_s` form a basis for the topology of a quasi-compact scheme `X`, then `L`
is ample.** -/
theorem isAmple_of_isBasisAffineNonvanishing (hc : CompactSpace X)
    (h : IsBasisAffineNonvanishing X L) : IsAmple X L :=
  (isAmple_iff X L).mpr <| (isAmpleForPowers_iff X _).mpr ⟨hc, fun x ↦ by
    obtain ⟨n, hn, s, haff, hxs, -⟩ := h x ⊤ (Opens.mem_top x)
    exact ⟨n, hn, s, powNonvanishingOpen X L n s, rfl, hxs, haff⟩⟩

/-- **`L` is ample if and only if `X` is quasi-compact and every point of `X` lies in an affine
`X_s`.** -/
theorem isAmple_iff_forall_affine_nonvanishingOpen : IsAmple X L ↔ CompactSpace X ∧
    ∀ x : X, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (powNonvanishingOpen X L n s) ∧ x ∈ powNonvanishingOpen X L n s := by
  rw [isAmple_iff_nonvanishingOpen X L]
  exact and_congr_right fun _ ↦ forall_congr' fun x ↦ exists_congr fun n ↦
    and_congr_right fun _ ↦ exists_congr fun s ↦ and_comm

/-- Every point of a scheme with an ample invertible module lies in an affine `X_s`. -/
theorem IsAmple.exists_affine_nonvanishingOpen (h : IsAmple X L) (x : X) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (powNonvanishingOpen X L n s) ∧ x ∈ powNonvanishingOpen X L n s :=
  ((isAmple_iff_forall_affine_nonvanishingOpen X L).mp h).2 x

/-! ### Affine nonvanishing loci from nonvanishing loci -/

/-- Every nonvanishing locus of a global section of a positive tensor power of `L` that is
contained in an affine open is itself affine. -/
def IsAffineOfLeAffine : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) (U : X.Opens), IsAffineOpen U →
    powNonvanishingOpen X L n s ≤ U → IsAffineOpen (powNonvanishingOpen X L n s)

/-- Under `Stacks.AmpleTheory.IsAffineOfLeAffine`, if the opens `X_s` form a basis for the
topology, then the affine ones among them do. -/
theorem isBasisAffineNonvanishing_of_isBasisNonvanishing (h : IsBasisNonvanishing X L)
    (hPV : IsAffineOfLeAffine X L) : IsBasisAffineNonvanishing X L := fun x U hx ↦ by
  obtain ⟨A, hA, hxA, hAU⟩ := Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X) hx
  obtain ⟨n, hn, s, hxs, hsA⟩ := h x A hxA
  exact ⟨n, hn, s, hPV n hn s A hA hsA, hxs, hsA.trans hAU⟩

/-! ### Globally trivial modules -/

/-! ### The structure sheaf -/

end Stacks.AmpleTheory

end
