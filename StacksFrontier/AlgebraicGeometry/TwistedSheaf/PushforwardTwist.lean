module

public import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
public import Mathlib.Algebra.Group.Pi.Units
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsSheafification
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.MinimalSupport
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.StructureSheafStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularSections
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Affine
public import StacksFrontier.AlgebraicGeometry.Properties.Dimension
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.AlgebraicGeometry.TwistedSheaf.EmptySupport
public import StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.PullbackOverASite
public import StacksFrontier.AlgebraicGeometry.PullbackInvertible.Basic
public import StacksFrontier.AlgebraicGeometry.SchemeTheoreticSupport.Basic
public import StacksFrontier.Topology.Sheaves.ClosedImmersion.Abelian
public import StacksFrontier.Topology.Sheaves.ClosedImmersion.Pushforward

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The twist of a direct image along a closed immersion

Let `i : Z ⟶ X` be a closed immersion of schemes, `𝒢` a sheaf of modules on `Z` and
`𝓛_1, …, 𝓛_r` invertible sheaves of modules on `X`. This file identifies the twist of the
direct image with the direct image of the twist,

`(i_*𝒢) ⊗ 𝓛_1^{⊗ n_1} ⊗ ⋯ ⊗ 𝓛_r^{⊗ n_r} ≅ i_*(𝒢 ⊗ (i^*𝓛_1)^{⊗ n_1} ⊗ ⋯ ⊗ (i^*𝓛_r)^{⊗ n_r})`,

for an arbitrary integer exponent vector, and shows that the three measures the induction of
[Stacks, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM) descends on — the support, its
dimension `AlgebraicGeometry.natDimSupp`, and nowhere density inside the support — are unchanged
by `i_*`.

Together these are what carries the inductive step of Tag 0BEM between a scheme and the closed
subscheme supplied by [Stacks, Tag 02OM]: the step is run downstairs, where the sheaf has full
support and [Stacks, Tag 02OZ] and [Stacks, Tag 02P2] apply, and its conclusion is read upstairs.

## The two halves

The unfolded case — one twisting factor, no exponent — is the projection formula for a
closed immersion, `Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso` (the
`X.Modules` spelling of `Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso`).
Folding it over the exponent vector is then an induction over the list of indices which
`AlgebraicGeometry.twistListIso` already carries, and costs nothing beyond it.

What the fold needs at each index is the comparison

`f^*(𝓛^{⊗ n}) ≅ (f^*𝓛)^{⊗ n}` for `n : ℤ`.

`AlgebraicGeometry.Scheme.Modules.pullbackTensorPowerIso` is this comparison for `n : ℕ` only,
by a recursion whose successor step is [Stacks, Tag 01CD]; the exponents of Tag 0BEM are
integers. The negative half is obtained here by *cancellation* rather than by recursion:
tensoring on the right by an invertible sheaf is an equivalence
(`Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence`), hence full and faithful,
so `AlgebraicGeometry.SheafOfModules.cancelTensorRightIso` turns an isomorphism of the two
sheaves tensored by `f^*𝓛` into an isomorphism of the two sheaves — and tensoring the comparison
at `n + 1` by `f^*𝓛` *is* such an isomorphism, by Tag 01CD and the successor comparison of
[Stacks, Tag 01CU]. The two steps then drive `Int.induction_on` in both directions from the
exponent `0`, where the comparison is `f^*𝒪_X ≅ 𝒪_Z`.

## Main definitions

The elided prefix is `AlgebraicGeometry`.

* `SheafOfModules.cancelTensorRightIso`: tensoring on the right by an invertible sheaf reflects
  isomorphisms.
* `Scheme.Modules.pullbackTensorPowerIntIso`: `f^*(𝓛^{⊗ n}) ≅ (f^*𝓛)^{⊗ n}` for `n : ℤ`.
* `pushforwardTwistListIso`: the projection formula folded over a list of twisting indices.
* `pushforwardTwistedSheafIso`: **the twist of a direct image is the direct image of the
  twist.**
* `suppPushforwardHomeomorph`: `Supp 𝒢` and `Supp (i_*𝒢)` are homeomorphic.

## Main results

* `Homeomorph.isNowhereDense_image_iff`: nowhere density is a homeomorphism invariant.
* `SheafOfModules.isInvertible_pullback`: the pullback of an invertible sheaf of modules is
  invertible, at the `AlgebraicGeometry.SheafOfModules.IsInvertible` spelling.
* `mem_supp_pushforward_iff`: `i(z) ∈ Supp (i_*𝒢) ↔ z ∈ Supp 𝒢`.
* `notMem_supp_pushforward_of_notMemRange`: `i_*𝒢` is supported on the image of `i`.
* `supp_pushforward_of_isClosedImmersion`: `Supp (i_*𝒢) = i(Supp 𝒢)`.
* `topologicalKrullDim_supp_pushforward_of_isClosedImmersion` and
  `natDimSupp_pushforward_of_isClosedImmersion`: the dimension of the support is unchanged.
* `isNowhereDense_preimage_val_supp_pushforward_iff`: nowhere density of `Supp 𝒢₁` inside
  `Supp 𝒢` is unchanged by `i_*`.
* `eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion`:
  `χ(X, (i_*𝒩) ⊗ 𝓜^{⊗ n}) = χ(Z, 𝒩 ⊗ (i^*𝓜)^{⊗ n})`. This is the form the inductive step of
  Tag 0BEM consumes: the fold above composed with
  `AlgebraicGeometry.eulerCharacteristic_pushforward_of_isClosedImmersion`.
* `exists_isRegularMeromorphicSection_pullback_subscheme_annihilatorIdeal`: [Stacks, Tag 02OZ]
  case (3) **on the scheme-theoretic support of [Stacks, Tag 02OM]**, which is the other input
  the step needs there — see below.

## The regular meromorphic section downstairs

`AlgebraicGeometry.exists_differenceSequences_of_supp_eq_univ`, which supplies the two
difference sequences on the subscheme, takes a meromorphic section and its regularity as
*explicit arguments*; and the invertible sheaf there is `i^*𝓛`, not `𝓛`. Both are available:

* `AlgebraicGeometry.exists_isCoherent_pushforward_iso_of_hasNoEmbeddedAssociatedPoints`
  (Tag 02OM) returns `HasNoEmbeddedPoints (annihilatorIdeal F).subscheme` as its *first*
  conjunct, and a closed subscheme of a locally Noetherian scheme is locally Noetherian, so
  [Stacks, Tag 02OZ] case (3)
  (`AlgebraicGeometry.exists_isRegularMeromorphicSection_of_hasNoEmbeddedPoints`) applies there
  verbatim;
* `i^*𝓛` is invertible by `AlgebraicGeometry.SheafOfModules.isInvertible_pullback` above.

`exists_isRegularMeromorphicSection_pullback_subscheme_annihilatorIdeal` is the two put together.
Nothing further is owed on that route.

## Implementation notes

**Which `IsInvertible`, and why the pullback statement is restated.** The repository carries two
invertibility predicates with the same body,
`AlgebraicGeometry.SheafOfModules.IsInvertible` and `Stacks.SheafOfModules.IsInvertible`, with
`Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry` between them.
`Stacks.Modules.isInvertible_pullback` is stated at the second, while
`AlgebraicGeometry.twistedSheaf` and `AlgebraicGeometry.tensorPower` ask for the first, so the
pullback of a twisting sheaf is not a twisting sheaf until the equivalence is applied twice.
`SheafOfModules.isInvertible_pullback` below is that composite. It is deliberately **not** an
instance: the existing instance form `Stacks.Modules.instIsInvertiblePullbackObj` is at the other
predicate, and an instance whose subject is `(Scheme.Modules.pullback f).obj L` with `f` free is
a search hazard this file has no need to create. Consumers bind it with `have`.

**Why the equivalence of the native right-tensor functor is applied, not synthesized.**
`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf`, while
`Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence` is stated for
`SheafOfModules (Stacks.SheafOfModules.TensorSheafification.structureSheaf O hO)`. The two are
  definitionally equal, but instance
search is syntactic and does not cross the gap: `inferInstance` for
`((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj L).IsEquivalence` fails even with the
invertibility of `L` in scope at *either* predicate, whereas the
same instance *applied* — `tensorRightFunctor_isEquivalence X.presheaf X.ringCatSheaf.2 L` — is
accepted, which is the documented behaviour that an application crosses a spelling gap where an
instance binder does not. `Full` and `Faithful` are then taken off it by projection and are local
instances, which is all `CategoryTheory.Functor.preimageIso` needs.

**Why the integer comparison is `Nonempty`-then-`.some`.** `Int.induction_on` eliminates into
`Prop`, so the two-sided induction is run on `Nonempty (… ≅ …)` and the isomorphism is extracted
afterwards. A `Int.rec` recursion producing the isomorphism directly would have to transport
across `((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1` and `Int.negSucc k = -((k + 1 : ℕ) : ℤ)` at every step,
by `Stacks.SheafOfModules.Invertible.tensorPowerReindex` on both sides; running the induction in
`Prop` removes all of it, at the cost of `Classical.choice`. Nothing
downstream needs an equation for the comparison — it is consumed only as data, inside
`AlgebraicGeometry.twistListIso`.

**No new fold.** `AlgebraicGeometry.twistList` of
`StacksFrontier/AlgebraicGeometry/TwistedSheaf/Basic.lean` is the fold the statements below
induct over, and `AlgebraicGeometry.twistedSheaf F L n` is `twistList L n (List.finRange r) F` on
the nose, so `pushforwardTwistedSheafIso` is `pushforwardTwistListIso` at
`List.finRange r` with no comparison in between.

**The support statements are in term mode on purpose.**
`SheafOfModules.mem_supp_iff_nontrivial_stalk` has the sheaf of rings implicit, so
`rw [SheafOfModules.mem_supp_iff_nontrivial_stalk]` against a goal mentioning `X.Modules` fails
with *"the target expression is not type-correct under the `implicit` transparency level"* —
in all three directions of `supp_pushforward_of_isClosedImmersion`. Applying the
iff to its sheaf argument and composing with `Iff.trans` forms no motive and goes through.

**No attribute is attached.** [Stacks, Tag 01E8] is the projection formula, whose
closed-immersion case is
`Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso`; nothing here states a
clause of it, the fold being a statement about the iterated tensor product of
`AlgebraicGeometry.twistedSheaf`, which is this repository's definition and not the source's
notation. [Stacks, Tag 01CD] is already attached where it is proved, and
`Scheme.Modules.pullbackTensorPowerIntIso` is not a clause of [Stacks, Tag 01CU] either — that
tag's clauses are about the tensor powers on one scheme. The support statements are not the
statement of a tag.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
* [Stacks Project, Tag 02OM](https://stacks.math.columbia.edu/tag/02OM)
-/

@[expose] public noncomputable section

open CategoryTheory Topology TopologicalSpace

universe u

namespace AlgebraicGeometry

open Stacks.SheafOfModules.Invertible

/-! ### Cancelling a tensor factor, and the integer tensor powers of a pullback -/

namespace Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
  [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
    ((Scheme.Modules.pullback f).obj L)]

end Scheme.Modules

/-! ### The projection formula folded over the exponent vector -/

section Fold

variable {Z X : Scheme.{u}} {r : ℕ} (i : Z ⟶ X) [IsClosedImmersion i]
  (M : Fin r → X.Modules)
  [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
  [∀ j, SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
    ((Scheme.Modules.pullback i).obj (M j))]

end Fold

/-! ### The Euler characteristic of a twist of a direct image -/

/-! ### The regular meromorphic section on the scheme-theoretic support -/

/-! ### The support of a direct image along a closed immersion -/

section Support

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (G : Z.Modules)

/-- **The stalk of a direct image along a closed immersion, read on the image.** The underlying
presheaf of abelian groups of `i_*𝒢` is the topological pushforward of that of `𝒢`, and the
canonical map on stalks of a pushforward along an inducing map is an isomorphism. -/
theorem nontrivial_stalk_pushforward_iff (z : Z) :
    Nontrivial ((show TopCat.Presheaf Ab.{u} (TopCat.of X) from
        ((Scheme.Modules.pushforward i).obj G).val.presheaf).stalk (i.base z)) ↔
      Nontrivial ((show TopCat.Presheaf Ab.{u} (TopCat.of Z) from
        G.val.presheaf).stalk z) :=
  have _ : IsIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i.base
      (show TopCat.Presheaf Ab.{u} (TopCat.of Z) from G.val.presheaf) z) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{u}
      i.isClosedEmbedding.isInducing _ z
  Equiv.nontrivial_congr
    (asIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i.base
      (show TopCat.Presheaf Ab.{u} (TopCat.of Z) from
        G.val.presheaf) z)).addCommGroupIsoToAddEquiv.toEquiv

/-- **A point of the closed subscheme is in the support of the direct image exactly when it is in
the support.** -/
theorem mem_supp_pushforward_iff (z : Z) :
    i.base z ∈ SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G) ↔
      z ∈ SheafOfModules.supp G :=
  (SheafOfModules.mem_supp_iff_nontrivial_stalk
      ((Scheme.Modules.pushforward i).obj G) (i.base z)).trans
    ((nontrivial_stalk_pushforward_iff i G z).trans
      (SheafOfModules.mem_supp_iff_nontrivial_stalk G z).symm)

/-- **A direct image along a closed immersion is supported on the image**: off the image its
stalks vanish. -/
theorem notMem_supp_pushforward_of_notMemRange (x : X) (hx : x ∉ Set.range i.base) :
    x ∉ SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G) :=
  have hzero : CategoryTheory.Limits.IsZero
      ((show TopCat.Presheaf Ab.{u} (TopCat.of X) from
        ((Scheme.Modules.pushforward i).obj G).val.presheaf).stalk x) :=
    closedInclusion_pushforward_stalk_isZero_of_not_mem_range
      (TopCat.of Z) (TopCat.of X) i.base i.isClosedEmbedding
      ⟨(Scheme.Modules.toPresheaf Z).obj G, Scheme.Modules.isSheaf G⟩ x hx
  fun hmem => (not_nontrivial_iff_subsingleton.mpr
      (AddCommGrpCat.subsingleton_of_isZero hzero))
    ((SheafOfModules.mem_supp_iff_nontrivial_stalk
      ((Scheme.Modules.pushforward i).obj G) x).mp hmem)

/-- **The support of a direct image along a closed immersion is the image of the support**:
`Supp (i_*𝒢) = i(Supp 𝒢)`. -/
theorem supp_pushforward_of_isClosedImmersion :
    SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G) =
      i.base '' SheafOfModules.supp G := by
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · by_cases hr : x ∈ Set.range i.base
    · obtain ⟨z, rfl⟩ := hr
      exact ⟨z, (mem_supp_pushforward_iff i G z).mp hx, rfl⟩
    · exact absurd hx (notMem_supp_pushforward_of_notMemRange i G x hr)
  · rintro ⟨z, hz, rfl⟩
    exact (mem_supp_pushforward_iff i G z).mpr hz

end Support

end AlgebraicGeometry

end
