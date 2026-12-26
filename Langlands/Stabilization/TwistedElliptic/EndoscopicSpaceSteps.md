# Group-theoretic inputs for the quasi-split realization of the endoscopic group

The module `Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceSteps` states three general
facts about quasi-split reductive groups and the implication
`EndoscopicSpaceReductionStatement` saying that together they give
`EndoscopicSpaceStatement`, the realization of the endoscopic group of a twisted endoscopic
datum by a quasi-split group in Labesse, *Stable twisted trace formula: elliptic terms*,
J. Inst. Math. Jussieu 3 (2004), §IV.3 (pp. 516–518). The file states these propositions and
proves none of them.

Labesse §IV.3 uses the root system of §II.4 (pp. 493–495, especially the definitions
preceding Lemma II.4.2 and Definition II.4.3). The quasi-split endoscopic group `H` has
the coinvariant torus $T_H$ as a maximal torus. Write $r:T_{\rm sc}\to T$ for the map
from the covering torus and $q:T\to T_H$ for the conorm. For a root $\alpha$ with
lifted coroot $\alpha^\vee$, `OrbitRoot.endoPair` is
$$
  (d N\alpha,\ q\circ r\circ\alpha^\vee),
  \qquad d=2\text{ in type 2 and }d=1\text{ otherwise}.
$$
Here $N\alpha$ pulls back along $q$ to the sum over the root orbit. The second
coordinate projects a single coroot. The coroot orbit norm $N\alpha^\vee$ in the
fixed torus enters the selection test for `endoPairs κ`, which requires
$\kappa(N\alpha^\vee)=-1$ in type 3 and $+1$ otherwise.

The three propositions below isolate existence, the description of the centre by
root kernels, and comparison on the centre in the form needed by
`EndoscopicSpaceStatement`. This decomposition is derived from Labesse's argument.

## Notation

All groups are group schemes over `Spec F` for a field `F : Type u`; `F̄` is
`AlgebraicClosure F`.

* `GeometricRoot.value χ y` (defined here) is the value in `F̄ˣ` of a character
  `χ : Ch S` of the base change `S_F̄` at a geometric point `y : Adelic.Points S F̄`. The point is
  transported to an `F̄`-point of `S_F̄` by the inverse of
  `Lie.affineBaseChangeEquiv F F̄ S.toGrp F̄` and the character is evaluated there by
  `Lie.characterValue`.
* `GeometricRoot.pairs hG i` (module `EndoscopicRoots`) is the set of root–coroot pairs in
  `Ch S × Adelic.X S` of the absolute root datum of the connected reductive group `G` with
  respect to the maximal torus `i : S → G`. `GeometricRoot.Reduced R` says that `R` is the set of
  root–coroot pairs of a finite reduced root datum whose pairing is the canonical pairing of
  the character and cocharacter lattices of `S_F̄`; `GeometricRoot.Stable R` says that `R` is
  stable under the Galois action on both lattices.
* `IsCentralPoint z` (module `InnerForm`) says that the geometric point `z` lies in the centre
  of the group, and `onPoints f` is the map of geometric points induced by a morphism `f`.

## The three statements

### `TorusRealizationStatement`

For a number field `F`, a torus `S` over `F` and a set `R` of pairs which is the set of
root–coroot pairs of a reduced root datum on the geometric lattices of `S`
(`GeometricRoot.Reduced R`) and is Galois-stable (`GeometricRoot.Stable R`), there are a
quasi-split group `H` over `F` and an `F`-morphism `i : S → H` which is an embedding as a maximal
torus (`IsMaximalTorus i`) with `GeometricRoot.pairs _ i = R`.

Let `H` be the quasi-split group whose based root datum is `R` with a chosen basis and
whose Galois action is the action of the Galois group on `R` followed by the projection
`Aut(R) → Aut(R, basis)`. The Galois action on the lattices of `S` differs from the action
attached to a maximally split maximal torus of `H` by a cocycle in the Weyl group. An
`F̄`-embedding of `S` as a maximal torus with the given roots therefore has all its Galois
conjugates conjugate to it under `H(F̄)`, and Kottwitz, *Rational conjugacy classes in reductive
groups*, Duke Math. J. 49 (1982), Lemma 2.1 and Corollary 2.2 (pp. 787–788), gives a conjugate
embedding defined over `F`.

### `CentralRootKernelStatement`

For any field `F`, a connected reductive group `G` over `F`, a maximal torus `i : S → G` and a
geometric point `y` of `S`, the point `i(y)` is central exactly when every root `α` (the first
members of the pairs in `GeometricRoot.pairs hG i`) satisfies `GeometricRoot.value α y = 1`.

Source. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43 (2014),
Theorem 3.3.4 (p. 98) and its proof: for a split maximal torus `T` of a reductive group, the
centre is the common kernel in `T` of the roots. Over `F̄` the torus `S` splits, and its base
change is still a maximal torus by Milne, *Algebraic Groups* (2017), Theorem 17.82, so the
statement is Conrad's theorem for `G_F̄` read on geometric points. The module
`Langlands.GroupScheme.Reductive.SplitRootKernelCenterStatement` states the split case over a
base field.

### `CommonTorusComparisonStatement`

For a field `F` of characteristic zero, two quasi-split groups `H` and `K` over `F` with
maximal tori `i : S → H` and `j : S → K` through the same torus `S` and with the same
root–coroot pairs have an `F`-isomorphism `e : H ≅ K` with `e(i(y)) = j(y)` for every geometric
point `y` of `S` for which `i(y)` is central.

By the isomorphism theorem (Conrad 2014, Theorem 1.3.15, p. 30), the identification
of root data given by the two embeddings lifts to an `F̄`-isomorphism
`e₀ : H_F̄ ≅ K_F̄` with `e₀ ∘ i = j` on `S_F̄`, unique up to torus conjugation.
For each Galois element `σ`, the conjugate `σ(e₀)` induces the same identification.
Thus `e₀⁻¹ ∘ σ(e₀)` is inner and `K` is an inner form of `H`.

Both groups are quasi-split. By Conrad 2014, Propositions 7.2.11 and 7.2.12
(pp. 258–259), there is an `F`-isomorphism `f : H ≅ K` and the projection
`Aut(H) → Out(H)` admits an `F`-section. Indeed, the quasi-split inner form with
this section is unique up to isomorphism over a field. The outer class of
`f⁻¹ ∘ e₀` is Galois-invariant, so the section lifts it to an `F`-automorphism
`a` of `H`. Then `e = f ∘ a` differs from `e₀` by an inner automorphism, which
fixes the centre pointwise. This gives `e(i(y)) = j(y)` whenever `i(y)` is central.

## The reduction

`EndoscopicSpaceReductionStatement` is the implication

`TorusRealizationStatement → CentralRootKernelStatement → CommonTorusComparisonStatement →
EndoscopicSpaceStatement`,

all at the same universe `u`. Following Labesse §§II.4 and IV.3, apply
`TorusRealizationStatement` to the torus of coinvariants with the selected pairs
`endoPairs κ`, reduced and Galois-stable by the system properties. For a point
$x$ of $T$ central in the original group, all its twisted translates are central.
By `CentralRootKernelStatement` the root $\alpha$ takes value $1$ on each of
them. Thus $N\alpha(q(x))$ is a product of ones, and taking its $d$-th power
preserves this value even in type 2. Applying `CentralRootKernelStatement` to
the realized group gives centrality of the image of $q(x)$. Finally,
`CommonTorusComparisonStatement` compares two realizations on these points
because their root–coroot pairs agree.
