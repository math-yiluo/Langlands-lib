# Realizing the barred twisted parameter centralizer

`TwistedBarred.ofBarred` constructs the matrix realization used in the
connected twisted case of Arthur, *The Endoscopic Classification of
Representations*, §4.2, pp. 183–184. The block construction is an internal
way to realize the quotient in `TwistedSigma`. Write $H$ for the ordinary
parameter centralizer, $E$ for `twistedExtension` and $Z$ for `fixedG L`.
Assume $H$ is connected and algebraic, the square of the twist is in the
dual group and the twisted parameter centralizer is nonempty. The input
`Barred H Z` gives a regular surjective matrix realization of $H/Z$ with
reductive target. The output gives one for $E/Z$, with the image of $H$
equal to the identity component.

## The extension and its kernel

Choose $g$ in the twisted parameter centralizer. Its elements lie in $Hg$,
by dividing each by $g$ on the right. The lift action shows that $g$
normalizes $H$. Since $g$ belongs to the twisting coset, its square lies
in the dual group by the square assumption and normalization. It also
centralizes the parameter, so $g^2\in H$. Induction over the generators,
products and inverses gives $E=H\cup Hg$.

Every element of $E$ lifts to the normalizer of the matrix L-group.
Conjugation therefore preserves the intersection of the dual group with
the centralizer of the L-group, which is $Z$. This proves normality and
allows the action of $g$ on $Z$ to be nontrivial.

## The quotient representation

Write $f$ for the ordinary projection followed by inclusion into a general
linear group. Its kernel in the ambient matrix group is $Z$. If $g\in H$
then $E=H$ and $f$ itself suffices. Otherwise use `TwoCosets.induce` on $f$.
By normality and `induce_kernel` its ambient kernel is again $Z$.
`induce_regular` supplies polynomial matrix entries on all of $E$.
`ordinary_connected` and `ordinary_reductive` show the image $J$ of $H$
is connected and reductive. `range_pair` gives the full image $K$ as the
union of $J$ with one translate.

Such a union is algebraic. If a point satisfies the equations of the union
and lies outside $J$, choose a polynomial vanishing on $J$ and nonzero at
that point. Multiply it by each translated equation of $J$. These products
vanish on the union, so the point satisfies all the translated equations.
Also, algebraic subgroups are closed in the complex topology by continuity
of polynomial evaluation. Thus the cosets are closed. If distinct they
separate the group, and connectedness of $J$ gives $K^0=J$ in either case.
A connected normal algebraic unipotent subgroup of $K$ lies in $J$ and is
normal there. Reductivity of $J$ makes it trivial. This proves reductivity
of $K$.

Finally restrict the codomain to the image. Surjectivity is automatic,
the kernel is unchanged, and $K^0=J$ gives `component_image` inside $K$.
