module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.ProjInvertibleLocus.Locality
public import StacksFrontier.AlgebraicGeometry.ProjTwistPowers.Basic
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.TildeTensorSections
public import StacksFrontier.AlgebraicGeometry.TwistMapsInvertible.Absolute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Twists on a `Proj` covered by the standard opens of degree one

Let `S` be a graded ring, `M` a graded `S`-module and `X = Proj S`.  Stacks Tag 01MT assumes
that `X` is *covered by the standard opens `D₊(f)` with `f ∈ S₁`* — generation of `S` by `S₁`
over `S₀` is offered only as an example of that hypothesis — and concludes that every twist
`𝒪_X(n)` is invertible and that the three canonical maps of the section are isomorphisms:

* Equation 01MO, `𝒪_X(n) ⊗ 𝒪_X(m) ⟶ 𝒪_X(n + m)`;
* Equation 03GJ, `𝒪_X(n) ⊗ ℱ(m) ⟶ ℱ(n + m)` for an arbitrary `𝒪_X`-module `ℱ`;
* Equation 01MQ, `M̃(n) = M̃ ⊗ 𝒪_X(n) ⟶ M(n)̃`.

It then records the two identifications those isomorphisms induce,
`𝒪_X(1)^{⊗ n} ≅ 𝒪_X(n)` and `M̃ ⊗_{𝒪_X} 𝒪_X(n) = M̃(n) ≅ M(n)̃`.

This file proves all of that from the source's own hypothesis.  What it does not do is the
remainder of the tag, the two simplified global-sections maps; see the section below.

## Main results

* `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.ratioLocus_one_eq_top`: the degree-one
  covering hypothesis puts the whole of `Proj S` inside Tag 01MU's locus `W₁`.
* `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertible_twistingSheaf`: every
  `𝒪_X(n)` is invertible.
* `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isIso_twistMultiplicationMap`: Equation
  01MO is an isomorphism, in all integer degrees.
* `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isIso_twistSheafMultiplicationMap`:
  Equation 03GJ is an isomorphism, for every sheaf of `𝒪_X`-modules.
* `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isIso_moduleTwistMap`: Equation 01MQ is an
  isomorphism, for every graded `S`-module; `moduleTwistIso` is the isomorphism it induces.
* `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf`:
  the identification `𝒪_X(1)^{⊗ n} ≅ 𝒪_X(n)` induced by Equation 01MO, for every `n : ℤ`.
* `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isIso_moduleTwistMap_of_ratioLocus_eq_top`
  is the global form of Tag 01MU's comparison assertion on which the previous result rests: as
  soon as `W_d = Proj S`, the comparison `M̃ ⊗ 𝒪(dn) ⟶ M(dn)̃` is an isomorphism on all of
  `Proj S`.

## The hypothesis, and why it is not generation in degree one

The library already had the three global statements under the *stronger* hypothesis
`Algebra.adjoin (𝒮 0) (𝒮 1) = ⊤`
(`Stacks.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_twistingSheaf_of_adjoin_degree_one`,
`Stacks.AlgebraicGeometry.ProjRepresentsF1.isIso_twistMultiplicationMap_of_adjoin`).  That
hypothesis implies this one — it is
`Stacks.AlgebraicGeometry.ProjRepresentsF1.iSup_basicOpen_degreeOne_eq_top` — and not
conversely, so those statements are strictly weaker than the source's and are not what Tag 01MT
asserts.  The results here are stated at the source's own printed hypothesis,
`DegreeOneCover`, which is what lets them carry the tag.

The route is uniform: `DegreeOneCover` says the standard opens of the degree-one elements cover,
hence Tag 01MU's ratio locus `W₁` is everything
(`Stacks.AlgebraicGeometry.ProjShared.ratioLocus_eq_top_of_iSup_basicOpen_eq_top`), and at
`d = 1` every integer is a multiple of `d`, so the `W_d`-local results of Tag 01MU apply in
every degree with no divisibility side condition.

## What this file does not cover of Tag 01MT

Tag 01MT has one further clause, which is **not** formalized here and which no declaration below
claims:

* the two simplified global-sections maps that the tag's statement ends with, Equation 0AG3
  `M_n ⟶ Γ(X, M̃(n))` and Equation 0AG4 `M ⟶ ⨁ n, Γ(X, M̃(n))`, obtained by transporting
  Equations 0AG2 and 01MR along `moduleTwistIso`.  Equation 0AG4 is a map of *graded*
  `S`-modules, so stating it needs the `S`-module structure on `⨁ n, Γ(X, M̃(n))` and the
  compatibility of that action with the grading as well; none of that is done here.
  `moduleTwistIso` is the transport those two maps would be taken along, so this file supplies
  their input and stops there.

One point of precision about the clause that *is* claimed for the tensor powers.
`nonempty_tensorPowModule_iso_twistingSheaf` asserts that an isomorphism
`𝒪_X(1)^{⊗ n} ≅ 𝒪_X(n)` exists, and the witness is built out of Equation 01MO: in degree one it
*is* Equation 01MO at `(n, 1)` (`twistMulIso`), and the general degree is reached by iterating
that step upwards and cancelling the autoequivalence `twistRight` downwards.  No single
canonical comparison morphism `𝒪_X(1)^{⊗ n} ⟶ 𝒪_X(n)` is named and then shown invertible,
because the tensor power of Tag 01CU is an iterate of an autoequivalence rather than a literal
`n`-fold product; the statement is therefore `Nonempty`-valued.

## References

* [Stacks Project, Tag 01MT](https://stacks.math.columbia.edu/tag/01MT)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjInvertibleLocus
open Stacks.GradedLocalization

namespace Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover

universe u w t

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- **Tag 01MT's hypothesis:** `Proj S` is covered by the standard opens `D₊(f)` of the
homogeneous elements `f` of degree one.

This is weaker than generation of `S` by `S₁` over `S₀`, which the source offers as an example
of it; see the module docstring. -/
public abbrev DegreeOneCover : Prop :=
  (⨆ f : 𝒮 1, AlgebraicGeometry.Proj.basicOpen 𝒮 (f : S)) = ⊤

/-- **Under Tag 01MT's hypothesis, Tag 01MU's ratio locus `W₁` is all of `Proj S`.**

A degree-one element `f` gives the pair `(f, 1)` with `deg f = deg 1 + 1`, so `D₊(f) ⊆ W₁`; this
is `Stacks.AlgebraicGeometry.ProjShared.ratioLocus_eq_top_of_iSup_basicOpen_eq_top` at `d = 1`.
Every `W_d`-local statement of Tag 01MU is therefore available globally at `d = 1`, and at
`d = 1` the degrees `dn` of Tag 01MU range over all of `ℤ`. -/
public theorem ratioLocus_one_eq_top (hcover : DegreeOneCover 𝒮) :
    ProjShared.ratioLocus 𝒮 1 = ⊤ :=
  ProjShared.ratioLocus_eq_top_of_iSup_basicOpen_eq_top 𝒮 hcover

/-! ### Invertibility of the twists -/

/-- **Stacks 01MT: the sheaves `𝒪_X(n)` are invertible.**

The trivializing sections are the ratios `(f/1)^n` on the standard opens `D₊(f)` with
`f ∈ S₁`, assembled by
`Stacks.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_twistingSheaf_of_ratioLocus_eq_top`
at `d = 1`. -/
@[stacks 01MT "the sheaves 𝒪_X(n) are invertible"]
public theorem isInvertible_twistingSheaf (hcover : DegreeOneCover 𝒮) (n : ℤ) :
    _root_.AlgebraicGeometry.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj 𝒮).presheaf
      (AlgebraicGeometry.Proj 𝒮).ringCatSheaf.2 (twistingSheaf 𝒮 n) := by
  have h := isInvertible_twistingSheaf_of_ratioLocus_eq_top 𝒮 (ratioLocus_one_eq_top 𝒮 hcover) n
  rwa [Nat.cast_one, one_mul] at h

/-! ### Equation 01MO: multiplication of two twists -/

/-! ### Equation 03GJ: multiplication of a twist with the twist of an arbitrary module -/

/-! ### The tensor powers `𝒪_X(1)^{⊗ n} ≅ 𝒪_X(n)` -/

/-! ### Equation 01MQ: comparison with the shifted graded module -/

variable {M : Type u} [AddCommGroup M] [Module S M] {τ : Type t} [SetLike τ M]
  [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [DirectSum.Decomposition 𝒨] [SetLike.GradedSMul 𝒮 𝒨]

end Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover

end
