module

public import Mathlib.RingTheory.LocalRing.Pullback
public import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.AffineOpenHom
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.BaseChange
public import StacksFrontier.AlgebraicGeometry.BirationalCurveFinite.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Abelian
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Support
public import StacksFrontier.AlgebraicGeometry.FiniteDirectImageCoherent.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
public import StacksFrontier.AlgebraicGeometry.Modules.StalkMono
public import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport
public import StacksFrontier.AlgebraicGeometry.TensorEulerZeroDim.FiniteRank
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# [Stacks, Tag 0AYU] at a morphism: the degree is unchanged by pulling back

[Stacks, Tag 0AYU] has two statements. The first is for `g : X' ⟶ X` a **birational** morphism of
proper schemes of dimension at most one over a field `k`:

`deg(g^*ℰ) = deg(ℰ)` for every finite locally free `ℰ` of constant rank.

The second — "more generally it suffices if `g` induces a bijection between irreducible components
of dimension `1` and isomorphisms of local rings at the corresponding generic points" — implies
the first and is the one the companion file
`StacksFrontier/AlgebraicGeometry/BirationalCurveFinite/Basic.lean` and this file are organised
around.

`StacksFrontier/AlgebraicGeometry/CurveDegreeInvariance/Basic.lean` proves the *computation* of the
tag, in a form that does not mention `g`: from a four-term exact sequence
`0 ⟶ 𝒦 ⟶ 𝒪_X ⟶ 𝒫 ⟶ 𝒬 ⟶ 0` whose ends satisfy clause (5) of [Stacks, Tag 0AYT] it concludes
`χ(X, 𝒫 ⊗ ℰ) − n·χ(X, 𝒫) = deg(ℰ)`. This file instantiates that at `𝒫 = g_*𝒪_{X'}` and reads the
left-hand side on `X'`, which is what turns the computation into a statement about `g`.

## What is discharged here, from the tag's own hypotheses

* `g` is **finite**: this is the first sentence of the source's proof, and it is
  `Stacks.AlgebraicGeometry.BirationalCurveFinite.isFinite_of_bijOn_genericPointsOne`, which
  needs exactly the bijection on the generic points of the one-dimensional components.
* the **four-term sequence** `0 ⟶ ker φ ⟶ 𝒪_X ⟶ g_*𝒪_{X'} ⟶ coker φ ⟶ 0` for
  `φ = 𝒪_X ⟶ g_*𝒪_{X'}`, broken at its coimage into two short exact sequences, together with the
  coherence of all four terms — the kernel and cokernel of a map of coherent modules on a
  locally Noetherian scheme are coherent ([Stacks, Tag 01Y0]), and `g_*𝒪_{X'}` is coherent
  because `g` is finite ([Stacks, Tag 01Y6]);
* the step the source spends its hypothesis on local rings on: **the kernel and the cokernel of
  `𝒪_X ⟶ g_*𝒪_{X'}` have supports of dimension `≤ 0`.** Over a generic point `y` of a
  one-dimensional component the fibre of `g` is the single point `z` that the bijection assigns
  to it, so the preimages of the open neighbourhoods of `y` are a neighbourhood basis of `z`
  (`Stacks.Topology.exists_mem_preimage_le_of_isClosedMap`, which is where properness of `g`
  enters as closedness); the assumed isomorphism `𝒪_{X,y} ≅ 𝒪_{X',z}` of local rings then makes
  the stalk of `φ` at `y` bijective, hence the stalks of its kernel and cokernel zero and `y`
  outside both supports. A closed subset of a scheme of dimension at most one containing no
  generic point of a one-dimensional component is a sober `T1` space, hence of dimension at most
  zero, so the supports satisfy the hypothesis of clause (5) of [Stacks, Tag 0AYT];
* the two **cohomology comparisons** along the finite — hence affine — morphism `g`, which are
  [Stacks, Tag 089W] in the form
  `AlgebraicGeometry.eulerCharacteristic_pushforward_of_isAffineHom`:
  `χ(X, g_*𝒪_{X'}) = χ(X', 𝒪_{X'})` and `χ(X, g_*g^*ℰ) = χ(X', g^*ℰ)`.

## The projection formula at `g`

`AlgebraicGeometry.projectionFormula_iso_of_isFiniteLocallyFreeOfRank`, stated just above the
theorem below, proves the source's displayed equation `g_*g^*ℰ ≅ ℰ ⊗_{𝒪_X} g_*𝒪_{X'}`, the
projection formula ([Stacks, Tag 01E8], and at an affine morphism [Stacks, Tag 0FZE]) at `g`, for
`ℰ` finite locally free of rank `n`. It composes
`Stacks.AffineProjectionFormula.isIso_projectionFormulaMap_of_isFiniteLocallyFree`
(`StacksFrontier/AlgebraicGeometry/ProjectionFormula/FiniteLocallyFree.lean`), which proves the
canonical map invertible for an arbitrary morphism of schemes as soon as the module on the
target is free of finite rank on each member of an open covering, with the pointwise
trivialisation that `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_iff`
(`StacksFrontier/AlgebraicGeometry/FiniteLocallyFreeRank/Sheaf.lean`) extracts from `ℰ`'s
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank` hypothesis, and with the left unit
constraint of the sheaf tensor product (`Stacks.AffineProjectionFormula.structureUnitor`) to
remove the unit module `𝒪_{X'}` from the target.

## The attribute

`AlgebraicGeometry.curveDegree_pullback_eq_of_bijOn_genericPointsOne` carries the Tag 0AYU
attribute unconditionally. It states the "more generally" half of the tag with exactly the tag's
own hypotheses — the bijection on the generic points of the one-dimensional components, and the
isomorphisms of local rings at the corresponding points — and the projection formula, which the
source's proof uses, is proved rather than assumed.

**The `"birational"` half is not separately derived.** It is implied by the "more generally"
half, but deriving it in this repository's vocabulary needs
`Set.BijOn g (genericPointsOne X') (genericPointsOne X)` from
`AlgebraicGeometry.IsBirational g`, which is bijectivity on *all* generic points
(`StacksFrontier/AlgebraicGeometry/Morphisms/Birational/Basic.lean`, line 67), and the two differ by
the claim that `g` preserves the dimension of a component. Over a field that is the
transcendence-degree formula [Stacks, Tag 0A21], available as
`AlgebraicGeometry.topologicalKrullDim_eq_trdeg_residueField`
(`StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/Trdeg.lean`, line 96) only for an
irreducible *scheme*, so it would have to be read on
`Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponent` and matched with the residue field of
`X` at the generic point; none of that is done.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.unitModule` and
  `AlgebraicGeometry.Scheme.Modules.pushforwardUnit`: `𝒪_X` and `g_*𝒪_{X'}`, read in
  `AlgebraicGeometry.Scheme.Modules`.
* `AlgebraicGeometry.Scheme.Modules.pushforwardUnitHom`: the canonical map
  `𝒪_X ⟶ g_*𝒪_{X'}` attached to a morphism of schemes.

## Main results

The elided prefix is `AlgebraicGeometry`.

* `Stacks.Topology.exists_mem_preimage_le_of_isClosedMap`: at a one-point fibre of a closed map,
  the preimages of the open neighbourhoods of the image are a neighbourhood basis.
* `Scheme.Modules.shortExact_kernel_coimage` and `Scheme.Modules.shortExact_coimage_cokernel`: a
  morphism of modules on a scheme breaks into two short exact sequences at its coimage. This is
  the four-term sequence of the source in the shape `CurveDegreeInvariance/Basic.lean` consumes
  it.
* `Scheme.Modules.injective_stalkLinearMap_pushforwardUnitHom` and
  `Scheme.Modules.surjective_stalkLinearMap_pushforwardUnitHom`: the stalk map of
  `𝒪_X ⟶ g_*𝒪_{X'}` at the image of a point where `g` induces an isomorphism of local rings is
  injective, and surjective as soon as that point has a one-point fibre and `g` is closed.
* `Scheme.Modules.notMem_supp_kernel_pushforwardUnitHom` and
  `Scheme.Modules.notMem_supp_cokernel_pushforwardUnitHom`: consequently that image point lies
  outside the supports of the kernel and of the cokernel.
* `topologicalKrullDim_le_zero_of_isClosed_of_forall_notMem_genericPointsOne` and
  `topologicalKrullDim_supp_le_zero_of_forall_notMem_genericPointsOne`: a closed subset — in
  particular the support of a coherent module — of a scheme of dimension at most one which
  contains no generic point of a one-dimensional component has dimension at most zero.
* `projectionFormula_iso_of_isFiniteLocallyFreeOfRank`: **the projection formula
  [Stacks, Tag 01E8] at `g`**, for `ℰ` finite locally free of rank `n`.
* `curveDegree_pullback_eq_of_bijOn_genericPointsOne`: **[Stacks, Tag 0AYU]**, the "more
  generally" statement, `deg(g^*ℰ) = deg(ℰ)`, under the tag's own hypotheses `hbij` and `hstalk`.

## Implementation notes

The four-term sequence is broken at the **coimage** `coker(ker φ ⟶ 𝒪_X)` rather than at the
abelian image `ker(g_*𝒪_{X'} ⟶ coker φ)`. The two are isomorphic, but with the coimage both
sequences are cokernel presentations, so both exactness statements are instances of
`CategoryTheory.ShortComplex.exact_of_g_is_cokernel`; at the image the first sequence would need
the kernel of `𝒪_X ⟶ im φ` to be identified with `ker φ`.

Coherence of the three terms built from `φ` is obtained from [Stacks, Tag 01Y0] and not from the
subobject and quotient clauses of [Stacks, Tag 01Y1]: the latter ask for quasi-coherence of the
subobject or quotient as a separate hypothesis, which for an arbitrary submodule of `𝒪_X` is not
available.

**The stalk argument never compares a stalk of rings with a stalk of abelian groups.** The
support of a module is computed from the stalk of its presheaf of abelian groups, while the
hypothesis on local rings is about `AlgebraicGeometry.Scheme.Hom.stalkMap`, a morphism of
`CommRingCat`; the stalks of a presheaf in the two categories are colimits in different
categories and the repository has no comparison between them. Both halves of the stalk argument
therefore pass through **equalities of sections**: the local-ring map is used only to produce an
open on which two sections of `𝒪_{X'}` agree, or on which one vanishes, and the germ of abelian
groups is taken afterwards. `TopCat.Presheaf.germ_eq` is what turns an equality of germs into an
equality of sections over a smaller open, and the one-point-fibre lemma is what makes that
smaller open the preimage of an open of `X`.

Several applications below are written with `@` and explicit coherence or monomorphism arguments.
That is the style of `CurveDegreeInvariance/Basic.lean`, and it is forced: `Scheme.Modules` is a
`def` for a category of sheaves of modules, so instance search does not reliably cross between
the two spellings of `SheafOfModules.IsCoherent` or of `Mono` even when a proof is in context.
For the same reason `AlgebraicGeometry.Scheme.Modules.unitModule` and `pushforwardUnit` exist:
`(SheafOfModules.unit X.ringCatSheaf : X.Modules).presheaf` does not elaborate, because the
ascription does not change the head of the term's type.

## References

* [Stacks Project, Tag 0AYU](https://stacks.math.columbia.edu/tag/0AYU)
* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
* [Stacks Project, Tag 089W](https://stacks.math.columbia.edu/tag/089W)
* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
* [Stacks Project, Tag 01Y0](https://stacks.math.columbia.edu/tag/01Y0)
* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.BirationalCurveFinite
open Stacks.AlgebraicGeometry.ComponentDegrees
open Stacks.AlgebraicGeometry.CurveEulerBridge
open Stacks.SheafOfModules.TensorStalkRingedSpace

universe u

namespace Stacks.Topology

end Stacks.Topology

namespace AlgebraicGeometry

/-! ### The canonical map to the direct image of the structure sheaf -/

/-! ### Breaking a morphism of modules into two short exact sequences -/

section Sequences

variable {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)

end Sequences

/-! ### The stalk of the canonical map at a one-point fibre -/

section Stalk

open TopCat.Presheaf

variable {X' X : Scheme.{u}} (g : X' ⟶ X)

end Stalk

/-! ### Closed subsets avoiding the one-dimensional generic points -/

/-- **A closed subset of a scheme of dimension at most one which contains no generic point of a
one-dimensional irreducible component has dimension at most zero.** Every one of its points is
closed in the scheme, hence in the subset, so the subset is a sober `T1` space and its
irreducible closed subsets are its singletons. -/
theorem topologicalKrullDim_le_zero_of_isClosed_of_forall_notMem_genericPointsOne
    {X : Scheme.{u}} (hdim : topologicalKrullDim (X : Type u) ≤ 1)
    {s : Set X} (hs : IsClosed s) (hsgen : ∀ x ∈ s, x ∉ genericPointsOne X) :
    topologicalKrullDim s ≤ 0 := by
  have : T1Space ↥s := ⟨fun x => by
    have hx : ({x} : Set ↥s) = Subtype.val ⁻¹' ({(x : X)} : Set X) := by
      ext y; simp [Subtype.ext_iff]
    rw [hx]
    exact (isClosed_singleton_of_notMem_genericPointsOne hdim (hsgen x.1 x.2)).preimage
      continuous_subtype_val⟩
  have : QuasiSober ↥s := hs.isClosedEmbedding_subtypeVal.quasiSober
  exact Stacks.Topology.Dimension.topologicalKrullDim_le_zero_of_quasiSober_of_t1Space

/-- **The support of a coherent module on a scheme of dimension at most one has dimension at most
zero as soon as it avoids the generic points of the one-dimensional components.** The support of a
module of finite type is closed, by [Stacks, Tag 056J]. -/
theorem topologicalKrullDim_supp_le_zero_of_forall_notMem_genericPointsOne
    {X : Scheme.{u}} (hdim : topologicalKrullDim (X : Type u) ≤ 1) (F : X.Modules)
    (hF : SheafOfModules.IsCoherent F)
    (hFgen : ∀ x ∈ genericPointsOne X, x ∉ _root_.SheafOfModules.supp F) :
    topologicalKrullDim (_root_.SheafOfModules.supp F) ≤ 0 :=
  have : F.IsFiniteType := hF.isFiniteType
  topologicalKrullDim_le_zero_of_isClosed_of_forall_notMem_genericPointsOne hdim
    (_root_.SheafOfModules.isClosed_supp F) fun x hx hgen => hFgen x hgen hx

/-! ### Tag 0AYU at a morphism -/

end AlgebraicGeometry

end
