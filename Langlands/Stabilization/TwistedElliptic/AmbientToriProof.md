# Conjugacy and fixed transporters of admissible tori

`Langlands.Stabilization.TwistedElliptic.ambientTori` proves
`AmbientToriStatement` from `AdmissibleTripleInputs`. Write $\theta$ for the
twist of the quasi-split chart and identify each of $T,S$ with its image on
geometric points. The hypotheses `T.Geometric` and `S.Geometric` give
injective inclusions, compatibility with $\theta$, and exactness for the
maps to coinvariants.

The motivating choice in Labesse, *Stable twisted trace formula: elliptic
terms* (2004), Proposition IV.3.4, p. 519, simultaneously conjugates a twisted
point and a torus. Lemmas II.1.1–2, p. 483, compare fixed tori and Weyl groups,
and §II.1, pp. 483–484, describes the stable centralizer. The two assertions
here isolate geometric facts used for this comparison. The proof uses
conjugacy of tori in preserved Borel pairs and the pinned representatives of
Weyl elements. All maps on quotient tori below are multiplicative equivalences
of groups of geometric points.

## Correcting the conjugator

Suppose $q\in T$, $r\in S$ and $y^{-1}q\theta(y)=r$.
`EndoscopicTorus.exists_preserved_pair` puts $T$ in a Borel pair preserved by
$\operatorname{Int}(q)\theta$. The identity
$y^{-1}q=r\theta(y^{-1})$ shows that conjugation by $y^{-1}$ intertwines
this action with $\operatorname{Int}(r)\theta$. In `transport_pair` the
inclusions of the Borel and torus are postcomposed with this inner
isomorphism, so their ranges remain invariant for the new action.

There is also a pair containing $S$ preserved by $\operatorname{Int}(r)\theta$.
In `align`, `conjugate_tori` from `PreservedTori` gives a point $d$ of the
neutral component of the full fixed group carrying the first torus to the
second. The inclusion of these points in the stable centralizer follows from
`stableCentralizer`. Passing from the base-changed group to coefficient
coordinates via `geomEquiv` gives
$$
d\in I_r,\qquad d y^{-1} T y d^{-1}=S.
$$
Consequently `align_conjugate` takes $g=d^{-1}$. Since $g$ fixes $r$ under
twisted conjugation, $x=(yg)^{-1}$ satisfies both $xTx^{-1}=S$ and
$xq=r\theta(x)$.

Let $b=xax^{-1}$ for $a\in T$. Applying $\theta$ gives
$\theta(x)\theta(a)=\theta(b)\theta(x)$. Commutativity in $T$ and $S$ now gives
$$
x\theta(a)q=xq\theta(a)=r\theta(x)\theta(a)
 =r\theta(b)\theta(x)=\theta(b)xq .
$$
Cancelling $q$ proves intertwining. Thus the equivalence $e:T\to S$ induced by
conjugation identifies the two conorm kernels. Indeed, `conorm_one_iff`
describes their elements as $t\theta(t)^{-1}$. In `descend`,
`QuotientGroup.congr` and the two instances of `conormEquiv` give the map
$w$ on coinvariants. The formulas for $e$ and its inverse verify both
directions of `T.Carries S x w`.

## Making a transporter fixed

Now suppose `T.Carries S x w`. Its two directions give $xTx^{-1}=S$.
Comparing the intertwining formula with the twist of the conjugation formula
shows that $x^{-1}\theta(x)$ centralizes $\theta(T)=T$ (`discrepancy`).

Let $H$ be the torus of a pinning preserved by the chart twist. Its negative
Borel and $H$ form a preserved pair at $1$. Applying `align` twice at $1$
gives $d,e\in I_1$, hence $\theta$-fixed, with $dHd^{-1}=T$ and $eHe^{-1}=S$.
Then $n=e^{-1}xd$ normalizes $H$, and
$$
n^{-1}\theta(n)=d^{-1}x^{-1}\theta(x)d
$$
centralizes $H$.

In `fixed_representative`, `normalizerPointsInfiniteField` turns these
pointwise tests into membership in the normalizer and centralizer of the
split torus. Its centralizer is $H$. Choose the pinned representative $m$
of the Weyl permutation of $n$. Faithfulness of the root action gives
$t=n^{-1}m\in H$. Since $\theta$ preserves $H$,
$$
m^{-1}\theta(m)=t^{-1}\bigl(n^{-1}\theta(n)\bigr)\theta(t)\in H .
$$
Thus $m$ and $\theta(m)$ have the same Weyl permutation. The formulas in
`PinnedFixedBruhat` for the action on a product of simple representatives
identify the latter permutation with the conjugate of the former by the
permutation of roots induced by $\theta$. The equivariance theorem
`SplitPinning.Iso.pinnedWeylRepresentative_map` therefore gives
$\theta(m)=m$.

Finally `correct` puts $s=xdt d^{-1}x^{-1}\in S$. The identity
$sx=e(nt)d^{-1}=emd^{-1}$ proves that $sx$ is fixed. Expressing $s$ as
`S.incl b` yields the required point of the target torus.
