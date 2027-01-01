# Comparing the localization kernels

For a connected reductive group $B$ with simply connected derived subgroup $D$
and torus quotient $H$, `card_sha` identifies the natural-number cardinalities
of `ShaOne B` and `ShaOne H` by proving the projection bijective. Surjectivity
comes from `CocenterShaLift`. The following argument proves injectivity.

Write $\partial x(\sigma)=x(\sigma x)^{-1}$ for a geometric adelic point.
Represent two classes by cocycles $z,t$ whose diagonals are $\partial x,\partial y$.
One may make $z$ central. Indeed, `ShaOne.exists_locallyTrivial_cocycle` realizes
it as a locally trivial descent cocycle. Its projection to the adjoint quotient
is trivial by the number field Hasse principle, applied after passing to a finite
Galois representative. A geometric lift of the trivialization changes $z$ to
a central cocycle. By lifting the cohomology relation in $H$ and including this
change of representative, we can arrange that $t$ and $z$ agree in $H$.

Now $w=yx^{-1}$ has diagonal boundary $\Delta(tz^{-1})$ by centrality, and
its projection is fixed. This projection descends to an adelic point. By the
factorization in `CocenterPoints`, we may remove a diagonal geometric factor on
the left of $w$ and an extended adelic factor on the right so that what remains
lies in $D$. Its boundary is still diagonal, also when viewed in $D$ by
`RationalGeometric.diagonal_of_map`. The simply connected factorization then
gives $w=\Delta(a)\operatorname{ext}(g)$ for a geometric point $a$ and an
adelic point $g$ of $B$. Comparing boundaries yields
$t(\sigma)=a z(\sigma)(\sigma a)^{-1}$. Undoing the two changes of representative
proves equality of the original classes.
