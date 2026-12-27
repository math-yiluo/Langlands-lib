# The compact continued operator in a wall coordinate

Fix a connected reductive group over a nonarchimedean local field, a
cocharacter with parameter Levi $H$, a split component of $H$, a compact
open subgroup $K$ of the ambient group of points and a dynamic rank-one
wall from gallery vertex $x$ to $y$. Write $L$ for the wall Levi. The
represented inner parabolic on the source side is denoted by $Q$.

`WallCompactStatement` gives a `TransverseAxis` for $H\to L$, with
valuation kernel generator $k$. The following conclusion uses
`Wall.Cover`. This means there is a compact subgroup $D$ of $L(F)$
mapping into $K$ such that $L(F)=Q(F)D$. Also assume the two upper
parabolics at $x,y$ give Iwasawa decompositions with $K$.

Let $A$ be any smooth complex representation of the literal Levi and $p$
any `ContinuedPair` for the ordered pair $x,y$ with this coefficient.
Fix a unitary unramified character $z$ of $H(F)$. For an imaginary
parameter $w$ denote by $Z(w)$ the unramified character underlying the
unitary twist of $z$ by $w$ at time one. Require $Z(w)$ to be in the
regular region of $p$ and require forward `representedIsPQRegular` for
the pullback of the twisted coefficient along the Levi homeomorphism.
For any two parameters $w,w'$ meeting both conditions,
$$
\Im w(k)=\Im w'(k)\quad\Longrightarrow\quad
p_{\mathrm{cont}}(Z(w))=p_{\mathrm{cont}}(Z(w')).
$$
The equality is one of linear maps from the compact picture at $x$ to
that at $y$. It uses the actual measures of the continued family.

The statement is derived from covariance under unramified characters of
$L(F)$, the induction in stages formula and the fixed gallery scale of
`continuedPairGalleryScale`. It concerns the unnormalized operator on
the indicated common regular set. It does not assert existence of the
compact subgroup with these decompositions or of continuation data.
