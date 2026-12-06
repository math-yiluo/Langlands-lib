module

public import StacksFrontier.Topology.Sheaves.ClosedImmersion.Pushforward
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Stacks 00AG — pushforward along a closed embedding (sheaves of abelian groups)

Let `i : Z ⟶ X` be a closed embedding of topological spaces. Stacks 00AG states that the
pushforward `i_* : Ab(Z) → Ab(X)` on sheaves of abelian groups is fully faithful, with essential
image the sheaves whose stalks vanish at every point outside the range of `i`.

The declarations here, proved by specialising the general statements of
`StacksFrontier.Topology.Sheaves.ClosedImmersion.Pushforward` (which hold for an arbitrary value
category), are the ingredients of the tag:

* `closedInclusion_pushforward_faithful` and `closedInclusion_pushforward_full`: `i_*` is fully
  faithful, by `ClosedImmersionSheaves.sheafPushforwardFullyFaithful`. Inducingness of `i`
  suffices: every open `V ⊆ Z` is the preimage of an open of `X`, so a morphism of sheaves on
  `Z` is determined by — and reconstructible from — the components of its pushforward.
* `closedInclusion_pushforward_essImage_stalk_isZero`: a sheaf in the essential image has
  vanishing stalks off the range of `i`. It rests on
  `closedInclusion_pushforward_stalk_isZero_of_not_mem_range`, the vanishing of `(i_* 𝒜)_x` for
  `x` outside the range of `i`, which is
  `ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange` — the stalk there is a terminal
  object — combined with the fact that a terminal object of `AddCommGrpCat` is a zero object.

The converse inclusion of the essential image, which uses the pullback `i^{-1}` and
sheafification, is
`Stacks.ClosedImmersion.essImage_closedInclusionPushforward_iff_forall_stalk_isZero` in
`StacksFrontier.Topology.Sheaves.ClosedImmersion.AbelianExact`, and the complete statement of
Stacks 00AG — fully faithful, with essential image exactly the sheaves whose stalks vanish off
the image of `i` — is
`Stacks.ClosedImmersion.closedInclusionPushforward_full_faithful_and_essImage_iff` there.
-/

@[expose] public section

open TopologicalSpace CategoryTheory TopCat Opposite Limits

universe u

/-- The pushforward functor on sheaves of abelian groups along a (closed) inclusion
`i : Z ⟶ X` of topological spaces. -/
def closedInclusionPushforward (Z X : TopCat.{u}) (i : Z ⟶ X) :
    TopCat.Sheaf AddCommGrpCat.{u} Z ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  TopCat.Sheaf.pushforward AddCommGrpCat i

/-! ### Full faithfulness via the inducing-map functor

For an inducing map `i : Z ⟶ X`, `Topology.IsInducing.functor` provides a right adjoint to
`Opens.map i` whose counit is invertible, so every open `V` of `Z` is the preimage of an open of
`X`; that is what makes `i_*` fully faithful. -/

/-! ### Pushforward stalks vanish off the range -/

/-- For a sheaf `𝒜` on `Z` and a point `x : X` outside the image of the closed embedding `i`,
the stalk of the pushforward `i_* 𝒜` at `x` is a zero object in `AddCommGrpCat`: it is a terminal
object, and a terminal object of `AddCommGrpCat` is isomorphic to `0`. -/
lemma closedInclusion_pushforward_stalk_isZero_of_not_mem_range
    (Z X : TopCat.{u}) (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom)
    (𝒜 : TopCat.Sheaf AddCommGrpCat.{u} Z) (x : X)
    (hx : x ∉ Set.range i.hom) :
    IsZero (Presheaf.stalk ((closedInclusionPushforward Z X i).obj 𝒜).1 x) :=
  IsZero.of_iso (isZero_zero AddCommGrpCat.{u})
    ((ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange i 𝒜.property hi x
      hx).uniqueUpToIso HasZeroObject.zeroIsTerminal)

/-! ### Essential image: forward direction (members have vanishing stalks off range) -/
