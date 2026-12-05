# The tactic `congr_memo`

Module `Langlands.Tactic.CongrMemo`. It defines one tactic, its reporting variant
`congr_memo?`, and their helper functions, in the namespace `Langlands.Tactic.CongrMemo`. It
proves no mathematics. It imports `Lean.Elab.Tactic.ElabTerm` and `Lean.Meta.CongrTheorems` from
Lean itself and nothing else.

## What the tactic does

`congr_memo h` closes the main goal `G` with a term `h : H` when `H` and `G` lie in a common sort
`Sort u`, have the same application structure down to some leaves, and at each pair of leaves
where they differ

- both leaves are proofs, or
- both leaves are closed terms that are definitionally equal (checked by `isDefEq` when the
  tactic runs).

The goal may be a proposition (`u = 0`) or a type of data, such as a type defined to be
another type: the final cast is built from the level `u` of the goal's sort (see below). If
the sorts of `H` and `G` differ, the tactic fails.

The tactic descends into a pair of applications `f a₁ … aₙ` and `f b₁ … bₙ` of a common head `f`
when Lean builds an `hcongr` theorem of `f` with `n` arguments (`Lean.Meta.mkHCongrWithArity`).
This needs the type of `f` to show `n` arguments without reducing the earlier ones. It fails, for
example, when the result type of `f` is a family `F n` defined by cases on an earlier argument
`n`, which is a function type only for some values of `n`. Such a pair of applications is not
traversed: it is compared as a whole, as a leaf, and must then be definitionally equal.

Differences under binders are refused: a differing pair of subterms with loose bound variables
is an error. So is a differing pair that is neither a pair of proofs, nor a pair of applications
of a common head with an `hcongr` theorem at their arity, nor definitionally equal.

The tactic exists for the cases where `exact h` is correct but its check is too expensive. The
kernel decides `H ≡ G` by a recursive comparison that, for an application whose head is a
projection of a structure (`CategoryStruct.comp`, `Functor.obj`, `Functor.map`, `NatTrans.app`),
may reduce both sides before it compares the arguments. When the structure arguments are large
concrete terms (derived functors of sheaf categories and their comparison isomorphisms), this
reduction can exceed every heartbeat limit, although `H` and `G` differ only at a few small
places: proofs elaborated in different ways, or the same scheme written once as
`Spec (.of (endRing k))` and once through an abbreviation. The proof term of `congr_memo`
makes the kernel compare only these places.

`congr_memo` differs from `exact_mod_proofs` (module `Langlands.Tactic.ExactModProofs`) in two
ways. It also accepts differing leaves that are definitionally equal terms rather than proofs,
and it builds a congruence proof rather than an auxiliary motive.

## The proof term

`heqProof a b` returns a proof of `a ≍ b`, or nothing when `a` and `b` are syntactically equal.
When they differ:

- if `a` and `b` are proofs, the proof is `proof_irrel_heq a b`;
- if `a` and `b` are applications `f a₁ … aₙ` and `f b₁ … bₙ` of the same head `f` and
  `Lean.Meta.mkHCongrWithArity f n` builds the `hcongr` theorem of `f` with `n` arguments, the
  proof is this theorem applied to the pairs `aᵢ, bᵢ` and to the proofs of `aᵢ ≍ bᵢ` (or
  `aᵢ = bᵢ`, through `eq_of_heq`, where the theorem asks for an equality), with `HEq.refl` and
  `Eq.refl` for equal arguments;
- otherwise, including when the `hcongr` theorem cannot be built, `isDefEq a b` must succeed, and
  the proof is `HEq.refl a`.

The result of `heqProof` is memoized for each distinct pair of subterms that it compares, so each
such pair is processed once, and the `hcongr` theorems, or the failure to build one, are cached
by head function and arity. The cost of the traversal therefore depends on the number of distinct
pairs of subterms that the common application structure of `H` and `G` aligns, and on the cost of
the definitional equality checks at the leaves. The number of aligned pairs can exceed the number
of distinct subterms of `H` and `G`: when a subterm occurring many times on one side is aligned
with many different subterms on the other side, each of these pairs is processed separately.

`congrMemo` strips metadata from `H` and `G`, computes `p : H ≍ G`, and closes the goal with
`Eq.mp (eq_of_heq p) h`. For `H G : Sort u`, `eq_of_heq` is instantiated at level `u + 1`, since
it equates the elements `H` and `G` of `Sort u`, and `Eq.mp` at level `u`, since it casts the
inhabitant `h` of `H`. If `H` and `G` are syntactically equal it closes the goal with `h`.

The kernel checks the `hcongr` theorems, which are ordinary theorems, and the leaves. At a leaf
`HEq.refl a : a ≍ b` it checks `a ≡ b` for the two leaves alone, outside the projections under
which they occur in `H` and `G`.

`congr_memo? h` does the same and logs the number of congruence steps, of proof leaves and of
definitional leaves, with the first eight pairs of definitional leaves.

## Use

The tactic closes goals whose statements are given in the Library's form by terms built by
generic lemmas, for example in `Langlands.Correspondence.Laumon.LocalFourierStalkComparison` and
`Langlands.Correspondence.Laumon.LocalFourierConcentrationOfComparison`.
