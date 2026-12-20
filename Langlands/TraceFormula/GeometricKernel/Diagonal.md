# Descent of the modified geometric diagonal

`DiagonalDescentStatement` gives a criterion for the signed diagonal of
Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 9513–9519 and §9.1, lines 9567–9586.

For $G$ affine connected reductive locally of finite type over a number
field $F$ in `Type`, let $A=G(\mathbb A_F)$, $\Gamma$ be the rational image,
$Z$ the positive split centre and $H=Z\Gamma$. Consider finitely many
subgroups $P_i\le\Gamma$, exponents $d_i\in\mathbb N$, cutoffs $c_i$ and
kernels $K_i$, and set

$$
k(x)=\sum_i(-1)^{d_i}\sum_{r\in P_i\backslash\Gamma}
 c_i(rx)K_i(rx,rx).
$$

Assume each $c_i$ is measurable and bounded on compact sets, and that
$K_i$ is jointly continuous. The cutoff and the diagonal of the kernel
are both left invariant under $P_i$ and $Z$. On each compact subset of
$A$, assume only finitely many rational cosets can have nonzero translated
cutoff. The intended inputs include kernels restricted to one class, as
well as full kernels.

The inner sum has the stated value for every choice of representatives.
The conclusion `ArthurTruncation.IsLocallyBoundedInvariant H k` means that
$k$ is measurable, bounded on compacta and left invariant under $H$.
The function $q\mapsto k(q.\mathrm{out})$ on `RestrictionSplitCentre.CanonicalQuotient`
is measurable and pulls back everywhere to $k$.

The criterion follows formally from the coset sum. The $P_i$ invariance
ensures a well-defined summand, and right translation permutes the cosets.
Central elements commute with each representative. Local finiteness reduces
bounds on compact sets to finite sums and gives pointwise summability, so
countability of the rational cosets allows measurable summation. Measurability
on the quotient can be checked after pullback. Global integrability requires
further estimates on the signed sum.
