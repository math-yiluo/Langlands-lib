# Fixed Siegel data and finite sums of geometric kernels

`Adelic.fixedConvergence` proves
[`Adelic.FixedConvergenceStatement`](FixedConvergence.md).
Fix the height, cutoff and Siegel data.
The same threshold and finite set of coarse classes work for every allowed
character and every test supported in the given compact set $\Omega$.

## Descent and integrability

Write $A=G(\mathbb A_F)$, $\Gamma=G(F)$, $Z=\mathfrak A_G$ and
$X=Z\Gamma\backslash A$. For a twisted standard parabolic write $P$ for its
rational subgroup. Use either $s=A$ or $s=\mathfrak o$ a coarse class.
Applying [`centralAverageStatement`](CentralProof.md) to the continuous
test produces a `KernelTest` with trivial central character.
[`kernelStructure`](StructureProof.md) supplies the unipotent group,
the normalizers of the radical and its lattice, and the inclusions and
invariances needed for [`parabolicDescent`](DescentProof.md).

For a coarse class there are two membership equivalences. By
[`classStability`](ClassStabilityProof.md) with [`jordan`](JordanProof.md),
multiplying $d\in P$ on
the right by $\theta(u)$ for a rational radical element $u$ preserves
membership. This gives descent in the radical variable. By the conjugacy
assertion of `jordan`, $t^{-1}d\theta(t)$ belongs to the class
exactly when $d$ does, for $t\in P\subseteq\Gamma$. This permits simultaneous
translation of the two arguments by $t$. The full set satisfies both
conditions trivially. The parabolic descent result gives summability of
the rational series, integrability on the radical quotient, continuity
of the kernel and its central and simultaneous parabolic invariances.

For the cutoff, `TwistedParabolic.cutoffStatement` evaluated at $t$ and
$1$ gives the same value because these rational elements define the same
coset. [`cutoffBounds`](CutoffBoundsProof.md) gives measurability, the bound by one,
central invariance and local finiteness on compact sets. Consequently
[`diagonalDescent`](DiagonalProof.md) gives summability on the chosen coset
representatives, invariance of the signed diagonal under $Z\Gamma$,
measurability on $X$ and the pullback identity at every point.

Apply [`boundedness`](BoundednessProof.md) with `cutoffBounds`,
[`expansion`](ExpansionProof.md), [`orbitPairing`](OrbitPairingProof.md),
[`siegelSupport`](SiegelSupportProof.md),
[`kernelGrowthStatement`](KernelGrowthProof.md),
[`radicalDecay`](RadicalDecayProof.md) and
[`relativeDecay`](RelativeDecayProof.md).
Its threshold $c$ is chosen before the character, test, class restriction
and truncation parameter. For $p$ satisfying the simple-root inequalities,
the invariances just proved give a global bound for each signed diagonal.
Evaluating at representatives bounds the quotient function. It is integrable
by `Integrable.of_bound` and `RestrictionSplitCentre.canonicalMeasure_isFiniteMeasure`.
This use of finite volume occurs after taking the signed sum.

## Finite exchanges

The proof propagates a relation $v=\sum_{j\in U}a_j v_j$ on rational
summands through the kernel construction. At each series, `hasSum_sum`
applied to the scaled summable families on the right gives the sum of
the family on the left. At each integral, `integral_finsetSum` applies
because the scaled functions on the right are integrable. Concretely,
`parabolic_combination` first treats the rational sum at a representative
of the radical quotient and then its integral. `modified_combination`
multiplies by the cutoff, passes the finite sum through the series over
rational cosets, multiplies by the sign and commutes two finite sums.
Evaluation at the chosen representative gives the relation on $X$.
The rational series remains inside the radical integral throughout.

For linearity, `centralAverageStatement` gives integrability over $Z$
separately for $f$ and $g$ at every argument. Thus the average of $af+g$
is $a f^1+g^1$. The common character factor and indicator preserve this
identity. Use the finite exchange with coefficients $a,1$, and integrate
the two resulting quotient functions using the integrability just proved
for each. This proves integrated linearity without any additional
regularity hypothesis on the combination.

## Class support and absolute convergence

[`classFiniteness`](ClassFinitenessProof.md) with `jordan`, `classStability`
and `siegelSupport` gives a finite set $S$ for $\Omega$. At a
rational term put $v=x^{-1}d\theta(nx)$. If $\omega(x)f^1(v)\ne 0$,
`centralAverageStatement` gives $v=zy$ with $z\in Z$ and $y\in\Omega$.
Then $z^{-1}v\in\Omega$, so every class containing $d$ lies in $S$.
The class is unique by `jordan` since $d\in P\subseteq\Gamma$.
Hence the term restricted to any class outside $S$ is zero, and summing
the restrictions over $S$ gives the unrestricted term, including when
that term is zero.

Use the empty finite sum to propagate vanishing, and the finite sum over
$S$ with all coefficients one to obtain the pointwise class identity.
`class_sums` integrates this finite identity on $X$. Outside $S$ the
integrals and the integrals of norms vanish. Finite support therefore
gives both `HasSum` assertions and summability of the integrals of norms,
with no countability hypothesis on the class index.

The formulas for the central average, parabolic kernel, signed diagonal and
coarse classes are those of Labesse–Waldspurger, *La formule des traces
tordue*, `1204.2888.tex`, lines 9217–9220, 9444–9456, 9513–9519 and
9567–9586. See [the statement page](FixedConvergence.md) for the source
identifiers and Theorem 9.1.2, lines 9864–9921. The argument here uses a
global pointwise bound on the signed diagonal and finite quotient volume
for the analytic step of that theorem.
