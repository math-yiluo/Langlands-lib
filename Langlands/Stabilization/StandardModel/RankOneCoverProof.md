# Constructing the rank-one coordinates

`rankOneCover` proves `RankOneCoverStatement`. The exceptional factors
are those of Arthur, *The Endoscopic Classification of Representations*,
§4.5, pp. 207–209, (4.5.11)–(4.5.13), and §5.2, pp. 267–268, and
Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, arXiv:1206.0882v5, §5.7, pp. 134–135,
(5.7.12)–(5.7.15), and §6.2, pp. 162–163. The proof below constructs
coordinates in any given barred realization by polynomial operations.

## The composite representation

Write $\pi$ for `quotient`, the given cover followed by projection into
the barred matrix group. Its range follows from `Barred.component_image`,
and projecting the commuting representatives gives the required
representatives downstairs. Every matrix representation of
$\mathrm{SL}_2(\mathbf C)$ has trivial determinant by perfectness
(`Matrix.SL2.commutator_eq_top`). Thus its inverse entries are polynomials
in its entries by the adjugate formula. This also allows the inverse
variables in the regularity condition on `Barred.proj` to be eliminated.

Let $U(t)$ be the upper unipotent line and $\delta_s$ the diagonal with
first entry $s$. Conjugating by $\delta_2$ replaces $t$ by $4t$. If the
image of $U(1)$ in the unbarred group were central, $U(3)$ would be in
the cover kernel, contradicting centrality of this kernel by the same
conjugation calculation. Hence $\pi(U(1))\ne1$ because the quotient
kernel is central. At least one entry of $\pi(U(t))$ therefore has
nonzero first derivative at zero. Indeed, if all vanished, the product
law for $U$ would give zero derivative at every point for every entry,
forcing all these polynomials to be constant.

## Quadratic readouts

For a matrix $x$ with rows $(a,b),(c,d)$, write
$$
 xU(t)x^{-1}=1+tN(x),\qquad
 N(x)=\begin{pmatrix}-ac&a^2\\-c^2&ac\end{pmatrix}.
$$
Fix one of the nonzero derivatives just found, say in the entry given by
the polynomial $p$. Put $F(x)$ for `Tangent.slope (N x) p`, the
derivative at $t=0$ of $p(1+tN(x))$. By comparing degree-one
coefficients in the conjugation identity after applying $\pi$, `speed_read`
expresses $F$ as a polynomial in the entries of $\pi(x)$. Such functions
are closed under both left and right translations. The three weights of
$N(x)$ give
$$
 4F(\delta_2 x)+F(\delta_{1/2}x)-5F(x)=\tfrac{45}{4}a^2F(1).
$$
The proof verifies this first for the entries of $N$ and then for all
polynomials by the product rule. Since $F(1)\ne0$, this recovers $a^2$.
Translations and polarization give the other squares and the pairwise
products in a row or column. Another translation gives $ad+bc$, and
$ad-bc=1$ separates the two remaining products.

## The central sign

Polynomial induction shows that $p(x)+p(-x)$ and each entry of $x$
times $p(x)-p(-x)$ can be formed from the quadratic monomials and
constants using addition and multiplication.

If $\pi(-I)\ne1$, apply this to the entries of $\pi$ and right multiply
by $\pi(x)^{-1}$. For each entry $u$ of $x$ this recovers the matrix
$u(1-\pi(-I))$. One fixed nonzero entry of the constant matrix yields
$u$ itself. The four linear coordinates reconstruct every entry directly.

If $\pi(-I)=1$, all the matrix entries are even. Use the same polynomial
induction with the property of being polynomial in $a^2,d^2,ab,ac$ after
multiplication by a power of $a^2$. Every product $uv$ of two entries has
this property because $a^2uv=(au)(av)$ and
$a^2ad=a^2+(ab)(ac)$. Taking the maximum over the finite matrix indices
gives a common power. All cleared identities hold also at $a=0$.
Finally `Barred.kernel` translates the test on $\pi(-I)$ into membership
of the original central sign in the subgroup being divided out.
