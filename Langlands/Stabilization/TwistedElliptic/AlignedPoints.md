# Comparing points of two central enlargements

Let $P,Q$ be `AdelicPair` structures on the same torus resolution. We use
only the central product data from `AdelicCosets` to compare their ambient
points. The construction is internal to these definitions. It expresses
agreement modulo the auxiliary tori by testing against points of the original
group $G$.

For $x\in H_P(U)$ and $g\in G(U)$, the predicate `P.HasPart x g` means
$xj_P(g)^{-1}\in z_P(Z_P(U))$. We say $x$ and $y\in H_Q(U)$ are `Aligned`
if, on every test $V\to U$, exactly the same $g\in G(V)$ satisfy this
condition for the two pulled back points. `local_part` gives such a $g$ for
$x$ after an fppf cover, by `AdelicPair.local_product` in `AdelicFactors`.

## Local calculation

Once $g$ works for $x$, another $g'$ works if and only if
$gg'^{-1}\in (Z(G)\cap I)(U)$. This follows by cancelling $xj_P(g)^{-1}$
inside the subgroup and using `P.overlap`. The criterion is the same for
$Q$. Consequently any common $g$ proves alignment on all tests. Both
`HasPart` and `Aligned` pull back and descend along flat surjective maps
locally of finite presentation. For `HasPart` this is fppf locality of the
range of a monomorphism. For `Aligned`, pull the cover back to the test on
which a proposed $g$ is defined and descend the other `HasPart` assertion.

Products and inverses preserve `HasPart` by centrality. Hence they preserve
alignment by choosing common group points locally and descending. These laws
also show that, given $y$ aligned with $x$, another point $y'$ is aligned
with $x$ precisely when $y'y^{-1}$ lies in the image of $Z_Q$. Indeed,
apply the product law to compare $y'y^{-1}$ with the identity, or multiply
such a comparison by the given one.

## A coset over geometric adeles

For a geometric adelic point $x$ of $H_P$, the points of $H_Q$ aligned
with $x$ form `comparisonCoset`, a `GeomAdelicCoset` of $z_Q$. For a local
section, choose $g$ as in `local_part` and use $j_Q(g)$. Since $Z_Q$ is a
torus, it is connected reductive. Under `GeomAdelicTorsorStatement` from
`GeomAdelicTorsor`, this coset has a geometric adelic representative, giving
`exists_aligned`. This last step only uses the torsor statement for the
closed embedding of the second auxiliary torus.
