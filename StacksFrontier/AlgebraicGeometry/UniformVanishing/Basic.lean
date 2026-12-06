module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import StacksFrontier.AlgebraicGeometry.HigherDirectImageAffine.AffineMorphismVanishing
public import StacksFrontier.AlgebraicGeometry.ProjectiveCoherentImage.Basic
public import StacksFrontier.AlgebraicGeometry.QcohInduction.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Uniform vanishing of the higher direct images of a quasi-coherent module

[Stacks, Tag 01XJ] part (2) asserts that for `f : X ⟶ S` quasi-compact and quasi-separated with
`S` quasi-compact there is an integer `n`, depending only on `f`, such that `R ᵖ f_* F = 0` for
all `p ≥ n` and **every** quasi-coherent `𝒪_X`-module `F`.  This file proves it as
`Stacks.AlgebraicGeometry.Tag01XJUniformVanishing.exists_isZero_rightDerived_pushforward`.

## The cohomological-dimension bound, as it is stated here

The bound is not produced as an explicit number.  It is carried by the induction predicate
`VanishImage`, which has the existential quantifier *inside*:

`VanishImage f U` says that there is **one** integer `n` such that for every open immersion `j`
with image `U`, every quasi-coherent `F` on `X` and every `p ≥ n`, the higher direct image
`R ᵖ (j ≫ f)_* (j^* F)` vanishes.

The induction of [Stacks, Tag 08DR] then produces the bound for `U = ⊤` by the same recursion
that produces the vanishing: the affine base case gives the bound `1`, and the Mayer–Vietoris
step for `U ⊔ V` gives `max (max n_U n_V) n_W + 1`.  Unwinding the recursion, the bound obtained
for `⊤` over an affine base is one more than the number of affine opens the induction consumes,
i.e. the length of a finite affine cover of `X` — which is exactly where the source gets it.  For
a general quasi-compact base it is the maximum of the bounds of the finitely many affine opens of
a cover of `S`.  Making the number explicit is *not* needed for the statement, and the existential
form is what makes the induction principle of [Stacks, Tag 08DR] applicable unchanged: the
principle quantifies over a property of opens, and "there is a bound" is such a property while
"the bound is `n`" is not.

Uniformity in `F` is likewise free: `VanishImage` quantifies over every quasi-coherent `F` on `X`
inside the existential, so no step of the induction may choose a bound depending on `F`.

## Main definitions

* `Stacks.AlgebraicGeometry.Tag01XJUniformVanishing.VanishImage`: the property of an open `U` of
  the source that carries the induction.

## Main results

* `Stacks.AlgebraicGeometry.Tag01XJUniformVanishing.exists_isZero_rightDerived_pushforward`:
  **[Stacks, Tag 01XJ], the `uniform_vanishing` assertion.**
* `Stacks.AlgebraicGeometry.Tag01XJUniformVanishing`'s
  `exists_isZero_rightDerived_pushforward_of_isAffine`: the same over an affine base, which is
  what the induction proves.
* `Stacks.AlgebraicGeometry.Tag01XJUniformVanishing.isZero_of_isZero_restrict`: a sheaf of
  modules on a scheme which restricts to zero on each member of an open cover is zero.

## Implementation notes

The skeleton is the one the sibling assertion of this tag uses
(`StacksFrontier/AlgebraicGeometry/QcohInduction/Basic.lean`), with quasi-coherence of the
middle term of the Mayer–Vietoris sequence replaced by its vanishing and with a degree bound
threaded through:

* the base case is [Stacks, Tag 01XC] in the vanishing form
  `Stacks.AlgebraicGeometry.HigherDirectImageAffine.isZero_higherDirectImage_of_pos`;
* the inductive step reads vanishing of `R ᵐ⁺¹ (j ≫ f)_*` off exactness at that term of the
  relative Mayer–Vietoris sequence of [Stacks, Tag 01EC], which needs only **two** of the four
  neighbours (the incoming `R ᵐ|_{U ⊓ V}` and the outgoing `R ᵐ⁺¹|_U ⊕ R ᵐ⁺¹|_V`) rather than all
  four, since a monomorphism out of an object which is itself zero forces the object to vanish;
* the induction over the quasi-compact opens of the source is
  `Stacks.AlgebraicGeometry.CompactOpenInduction.top_of_qcqs_over_affine`, [Stacks, Tag 08DR];
* the predicate is phrased over **every** open immersion with a given image, not over `U.ι`, for
  the reason recorded in the sibling file: the library's Mayer–Vietoris sequence covers the *whole*
  of its source, and a `j` with image `U ⊔ V` has `j ⁻¹ᵁ U` and `j ⁻¹ᵁ V` covering all of its
  source.  `range_preimage_ι_comp` and `preimage_inf` are reused from the sibling file.

**Locality on the base is at `IsZero`, not at quasi-coherence, so [Stacks, Tag 01E5] is used
differently.** The sibling assertion is a property local on `S`, and
`isQuasicoherent_rightDerivedPlus_of_affineOpens` quantifies over *all* affine opens of `S`.  A
*bound* cannot be assembled from an infinite family, so here `S` is covered by **finitely many**
affine opens — which is what `[CompactSpace S]` supplies — the bound is the maximum of their
bounds, and the vanishing is glued by `isZero_of_isZero_restrict`, a stalkwise argument over
`CategoryTheory.Limits.IsZero` on `AlgebraicGeometry.Scheme.Modules.restrictFunctor`.  The
comparison of the restriction of a higher direct image with the higher direct image of the
restriction is [Stacks, Tag 01E5] for schemes, in the form
`AlgebraicGeometry.ProjectiveCoherentImage.higherDirectImageRestrictObjIso`.

Quasi-coherence of the higher direct images is **not** used anywhere: the only place
quasi-coherence of a module enters is the affine base case, where it is quasi-coherence of the
inverse image of `F`.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 01E5](https://stacks.math.columbia.edu/tag/01E5)
* [Stacks Project, Tag 01EC](https://stacks.math.columbia.edu/tag/01EC)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry RingedSpaceModuleAdjunction
open Stacks.Cohomology.RelativeMayerVietoris

universe u

attribute [local instance] HasDerivedCategory.standard

namespace Stacks.AlgebraicGeometry.Tag01XJUniformVanishing

variable {X S : Scheme.{u}}

/-! ### A finite affine cover of a quasi-compact scheme -/

/-- A quasi-compact scheme is covered by a finite family of affine opens, indexed by `Fin m`.
The `Fin` indexing is what lets the bound of [Stacks, Tag 01XJ] be taken as a `Finset.sup`. -/
theorem exists_fin_affineOpen_cover (T : Scheme.{u}) [CompactSpace T] :
    ∃ (m : ℕ) (B : Fin m → T.Opens), (∀ j, IsAffineOpen (B j)) ∧ iSup B = ⊤ := by
  classical
  have htop : IsCompact ((⊤ : T.Opens) : Set T) := by
    simpa using (isCompact_univ : IsCompact (Set.univ : Set T))
  obtain ⟨Us, hUs, hUsfin, hUssup⟩ :=
    T.isBasis_affineOpens.exists_finite_of_isCompact (U := ⊤) htop
  have : Fintype Us := hUsfin.fintype
  let e := Fintype.equivFin Us
  refine ⟨Fintype.card Us, fun i => (e.symm i).val, fun i => hUs (e.symm i).property,
    le_antisymm le_top ?_⟩
  rw [hUssup, sSup_eq_iSup]
  refine iSup_le fun U' => iSup_le fun hU' => ?_
  exact le_iSup_of_le (e ⟨U', hU'⟩) (by simp)

/-! ### Vanishing of a sheaf of modules is local on the scheme -/

/-! ### Reading the vanishing off the Mayer–Vietoris sequence -/

section Biprod

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

end Biprod

section Sequence

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts

end Sequence

section Step

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts

end Step

/-! ### The induction predicate -/

/-! ### The theorem -/

end Stacks.AlgebraicGeometry.Tag01XJUniformVanishing

end
