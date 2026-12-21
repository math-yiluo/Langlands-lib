# Rational classes inside a stable elliptic class

Labesse (2004), V.1.2 and V.2.1, pp. 523–525, uses two sets of
representatives for the elliptic rational points of a twisted space.
In the chart $p\theta$ the subtype `EllipticPoint` imposes the split-centre
condition on the stable centralizer of a quasi-semisimple point.
`IsGamma` requires one representative per $G(F)$-conjugacy class, using
`rationalTwist`. `IsSigma` requires one per stable conjugacy class, using
the stable transporter condition of III.1.1.

For $p$ in the second set, `RationalKernel` is the pointed kernel
$$
D(I_p,G;F)=\ker[H^1(F,I_p)\longrightarrow H^1(F,G)]
$$
of continuous nonabelian cohomology. `GroupedClasses` is the disjoint union
of these kernels over the chosen stable representatives. `HasInvariant`
relates an element $x\in G(\bar F)$ to a kernel element by requiring an actual
continuous cocycle in the class with image $x\sigma(x)^{-1}$ for every
$\sigma$. The relation `Represents` also requires
$x^{-1}p\theta(x)=q$. Right multiplication of the transporter by a rational
element leaves the cocycle unchanged, which explains why this condition
uses the specified representative $q$ itself.

`EllipticClassesStatement` states that stable conjugacy preserves ellipticity,
that both sets of representatives exist, and that for any such choices
`Represents` is the graph of a map from `GroupedClasses` to the rational
representatives. Its fibre over $q$ is in bijection with
$$
\ker[H^1(F,I_q)\longrightarrow H^1(F,G_q)],
$$
where $G_q$ is the full twisted centralizer. This is the kernel `IndexKernel`
of III.1.3. The distinction between the two targets $G$ and $G_q$ accounts
for the multiplicity $j(q)$ in the first regrouping on p. 525. Indeed,
after fixing one transporter from $p$ to $q$, the others differ on the right
by elements of the geometric full centralizer at $q$. Passing to cocycle
classes then uses the stable centralizer at $q$ and rational full centralizer
at $q$. The statement packages that counting step separately from any
assertions about orbital integrals or convergence.
