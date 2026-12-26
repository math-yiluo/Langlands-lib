# Proof of global vanishing for the diagonal torus of GL₂ and GL₁(D)

`Langlands.Stabilization.Vanishing.quaternionVanishing` proves `QuaternionVanishingStatement`
and `Langlands.Stabilization.Vanishing.quaternionSupport` proves `QuaternionSupportStatement`,
both of [QuaternionVanishing](QuaternionVanishing.md). The first applies `globalVanishing`
([GlobalVanishingProof](GlobalVanishingProof.md)) once its two hypotheses are established:
the diagonal torus does not come from $G$, and $G$ is not quasi-split. The second applies
to this example the support of the coefficients of the splitting formula (9.2) in J. Arthur,
*A stable trace formula I. General expansions*, §9, p. 116: a coefficient vanishes unless
the natural map $\mathfrak a_R^{L_1}\oplus\cdots\oplus\mathfrak a_R^{L_n}\to\mathfrak a_R^G$
is an isomorphism. The example itself is not in Arthur's text.

## GL₁(D) is not quasi-split

Let $D$ be a noncommutative algebra of finite dimension over a field $K$ of characteristic
zero, central over $K$, in which every nonzero element is a unit.

`not_isSolvable_units_tensor`: the group $(\bar K\otimes_K D)^\times$ is not solvable.
`Automorphic.DivisionHeckeClass.isSimpleRing_of_forall_ne_zero_isUnit` shows that $D$ is a simple ring (a nonzero two-sided ideal contains
a unit), so the Library's `CentralSimple.finiteGaloisSplittingChart` gives a finite Galois
extension $L/K$ and an isomorphism $L\otimes_K D\cong M_n(L)$ with
$n=$ `CentralSimple.reducedDegree K D`. There are two distinct indices in `Fin n`: otherwise
$M_n(L)$ would be commutative (`matrix_mul_comm_of_subsingleton`), whereas $L\otimes_K D$
has two noncommuting units by `exists_units_ne_of_noncomm`
([DivisionLeviProof](DivisionLeviProof.md)). A $K$-embedding $L\to\bar K$
(`IsAlgClosed.lift`) induces an injective map $L\otimes_K D\to\bar K\otimes_K D$, since $D$
is flat over $K$. Composed with the inverse of the matrix chart it embeds
$\mathrm{GL}_n(L)$ into $(\bar K\otimes_K D)^\times$, so solvability of the latter would make
$\mathrm{GL}_n(L)$ solvable, contradicting
`GeneralLinear.OppositeRootNonsolvable.not_isSolvable` for the infinite field $L$ and the
two root groups at a pair of distinct indices.

`not_isQuasiSplit_of_iso_units`: a group scheme $G$ over $K$ isomorphic to
$\mathrm{GL}_1(D)$ is not quasi-split. Every cocharacter of $G$ is central: its composite
with the isomorphism is central by `FiniteAlgebraUnits.isCentral_of_isSplitTorus`, and
centrality passes back along the isomorphism; hence its centralizer is all of $G$
(`Dynamic.centralizer_eq_top_of_isCentral`). The Library's
`IsQuasiSplit.isSolvableGroupScheme_of_central_cocharacters`, with the parabolic and
cocharacter comparison `parabolicDynamic`, then makes a quasi-split $G$ solvable, and
`AutomorphismStableBorel.isSolvable_points_of_isSolvableGroupScheme` makes its group of
points over `algebraicClosurePoint K` solvable. `barSpecIso` identifies this test scheme
with `barSpec K`, the spectrum of $\bar K$ as a $K$-algebra; through
`pointsMulEquivOfIso`, `isoPointsEquiv` and `FiniteAlgebraUnits.affinePointsEquiv` the
group of points is isomorphic to $(\bar K\otimes_K D)^\times$, which is not solvable.

## The example

`quaternionVanishing`: the central algebra $D$ of dimension four is noncommutative by
`exists_mul_ne_of_central` ([QuaternionLeviProof](QuaternionLeviProof.md)). A component of
$G$ witnessing quasi-splitness would be isomorphic to $\mathrm{GL}_1(D)$, which is excluded
by `not_isQuasiSplit_of_iso_units`; this is the hypothesis `inner`. The hypothesis `missing`
is the second assertion of `quaternionLevi`. The conclusion is `globalVanishing` with these
two hypotheses.

## The support argument

`eq_of_splittingDiagonal_surjective`: if the diagonal map
$E/U\to\prod_i E/W_i$ (`splittingDiagonal`) is surjective and $E/U$ is a line, then at most
one $W_i$ is a proper subspace. If $W_i$ and $W_j$ were proper with $i\ne j$, choose nonzero
$a\in E/W_i$ and $c\in E/W_j$ and preimages $u$, $w$ of the tuples supported at $i$ and at
$j$ with these entries. Then $u\ne0$, so $w=t\,u$ for a real $t$ by
`finrank_eq_one_iff_of_nonzero'`, and the $j$-entry gives $c=t\cdot0=0$.

`leviIndices_iso_comp` and `hasTransport_iso_comp_iff`: precomposing the Levi
$m\colon L\to G_i$ with an isomorphism $L'\cong L$ changes neither the set
`MultipleGroup.leviIndices` nor `HasTransport`, because the points of $L'$ and of $L$
through $m$ have the same images.

`quaternionSupport`: by `globalSplitting` ([GlobalSplittingProof](GlobalSplittingProof.md)),
applied with the missing Levi of `quaternionLevi`, every tuple with nonzero coefficient is
active, so its diagonal map is surjective. Since $E/U$ is a line, at most one place of $V$
has $W\ne E$ by `eq_of_splittingDiagonal_surjective`; of the two distinct ramified places,
which lie in $V$, one is therefore a place $j$ with $W_j=E$, where by hypothesis the
inclusion `sub` of the diagonal torus $R$ into the intermediate Levi is an isomorphism. For
every parameter $x$, the field `localization` of the restrictions identifies the local Levi
$m$ at $j$ of the fibre of $x$ with the base change of the intermediate Levi, hence with the
base change $R_{F_j}$ of the split torus, a commutative group scheme over $F_j$. The local
assertion of `quaternionLevi` at the place $j$, where $F_j\otimes_F D$ is a division
algebra, shows that the composite $R_{F_j}\cong m\to G^*_{F_j}$ has no transport, so by
`hasTransport_iso_comp_iff` neither has the inclusion of $m$. Thus the fibre of $x$ does not
correspond, and `PlacedTuple.Restrictions.of_missing`
([RelevantTuplesProof](RelevantTuplesProof.md)) gives that the term at $x$ vanishes for
every distribution. Every summand of the stable induction is the sum over the tuples of
the coefficient times the term (`globalSplitting`), and each product vanishes, either by a
zero coefficient or by a zero term.
