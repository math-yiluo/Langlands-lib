# A finite central extension splitting the R-group multiplier

The theorem `Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup.cover`
proves `RGroup.CoverStatement`, which is stated in
`Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupCover`. Arthur,
*On elliptic tempered characters*, Acta Math. 171 (1993), p. 87, fixes a
finite central extension $1\to Z\to\tilde R\to R\to 1$ over which the
multiplier $\eta$ splits and cites [16, Theorem 53.7] there for its
existence. The construction below proves that existence directly. The
twist $x\mapsto\xi(x)^{-1}U(p(x))$ and its central character
$\chi^{-1}$ are those of Arthur's (2.2).

## Cutting the cocycle extension down to a finite group

Write $n=|R|$ and $B(g)=\prod_{j\in R}\eta(g,j)$ (the private function
`row`). The cocycle identity `Langlands.CentralTwoCocycle.identity`,
$\eta(gh,j)\eta(g,h)=\eta(h,j)\eta(g,hj)$, gives
\[
 B(gh)\eta(g,h)^n=B(g)B(h).
\]
Indeed, multiply the identities for $g,h,j$ over $j$ and reindex
$\prod_j\eta(g,hj)$ by left translation by $h$. The full extension
`η.Extension` of `Langlands.GroupTheory.CocycleExtension` has product
$(a,g)(b,h)=(ab\,\eta(g,h),gh)$ for the trivial action, so
\[
   (a,g)\longmapsto a^nB(g)
\]
is a homomorphism `η.Extension →* ℂˣ`. Its kernel is the group $E$, and
$p:E\to R$ is the restriction of the second projection. For each $g$,
choose an $n$th root $a$ of $B(g)^{-1}$, which exists because $\mathbf C$
is algebraically closed. This root is nonzero and $(a,g)\in E$, proving
that $p$ is surjective. The kernel of $p$ consists of included coefficients
(`Langlands.NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection`),
which are
central in the full extension by `Langlands.CentralTwoCocycle.inl_mem_center`
and hence central in $E$. Since $B(1)=1$, the first coordinate maps the
kernel of $p$ injectively into the finite group of $n$th roots of unity.
The group $E$ is therefore finite, its kernel and the range of $p$ being
finite. The first coordinate $\xi(a,g)=a$ satisfies $\xi(1)=1$ and
$\xi(xy)=\xi(x)\xi(y)\eta(p(x),p(y))$ by the definition of the product.
The group $E$ lies in the universe of $R$.

## The norm of a splitting function

For any finite splitting group $E$ with $|\eta|=1$ everywhere, the map
$x\mapsto|\xi(x)|$ is a monoid homomorphism from $E$ to the multiplicative
real numbers, by the product rule for $\xi$. Raising a value to the order
of $E$ gives the value at $x^{|E|}=1$, which is one, so the nonnegative
value itself is one.

## Lifting and descending operators

`Splitting.lift` sends a projective action $U$ to
$\rho(x)=\xi(x)^{-1}U(p(x))$. In the product law, the two factors
$\eta(p(x),p(y))$ from $\xi$ and from $U$ cancel. On the kernel,
$U(1)=1$ gives $\rho(z)=\chi(z)^{-1}$. This is the condition
`Langlands.Classification.HasScalarCharacter` with `s.character⁻¹` that defines
`Linearized V s`. The formula clause of `CoverStatement` holds by
definition. Surjectivity of $p$ and invertibility of the scalar
$\xi(x)$ prove injectivity of the lift. The same two facts give
`Splitting.commute_lift`, by scaling the commutation identity in each
direction.

To recover $U$ from an ordinary action $\rho$ with this central character,
observe that $\xi(x)\rho(x)$ depends only on $p(x)$. If $p(x)=p(y)$, then
$x=zy$ with $z$ in the kernel of $p$, and replacing $y$ by $zy$ multiplies
$\xi$ by $\chi(z)$ and $\rho$ by $\chi(z)^{-1}$ (the private lemma
`same_fiber`). Define $U(g)=\xi(t(g))\rho(t(g))$ for a set-theoretic section
$t$ of $p$. Then $U(p(x))=\xi(x)\rho(x)$ for every $x$, so the choice of
section is immaterial. Evaluating at the identity and at products of lifts
gives both projective action identities, and lifting $U$ gives back $\rho$.
This proves `Splitting.lift_bijective`, and `RGroup.cover` takes the
equivalence `Equiv.ofBijective` of the lift.
