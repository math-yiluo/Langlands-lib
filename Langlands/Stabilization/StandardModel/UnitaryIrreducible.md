# Irreducibility for a pair of independent unitary factors

`UnitaryIrreducibleStatement` gives the induction argument for the irreducibility assertion in Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §5.8, p. 141, the paragraph on symplectic type before Lemma 5.8.1. The matrix action and induced representation are on p. 140, (5.8.3), the action preceding (5.8.4), and (5.8.4). This is a derived sufficient criterion for the case of two distinct conjugate self-dual factors. It applies irrespective of the two parities. Opposite parities are relevant to the alternating form, which is a separate calculation.

Let $H$ have index two in $\Gamma$, fix $t\notin H$ and take two `UnitaryPairs.Block` data $a,b$ on nonempty finite coordinate sets $I,J$. Write $g_a,u_a$ for the two matrix coordinates of $a$, and similarly for $b$. The assumptions are as follows.

* Each block is `Paired`. For $a$ this means that there exists an invertible $P$ with $g_a(h)^t P u_a(h)=P$ for all $h\in H$. This is the first inside identity from `UnitaryDuality.Dual` in the self-dual case. Here $t$ as a matrix superscript denotes transpose.
* The map $h\mapsto(g_a(h),g_b(h))$ from $H$ onto $\mathrm{GL}_I(\mathbb C)\times\mathrm{GL}_J(\mathbb C)$ is surjective. This makes explicit the independent variation needed at distinct factors of the parameter group. Verifying the hypothesis in a given fibre product is separate from the criterion.

For each $\delta^2=1$ the only subspaces of the two opposite rectangular blocks invariant under `UnitaryPairs.act` are zero and the whole space. Moreover, for any representation $\rho$ of $H$ on $I\times J$ matrices satisfying
\[
 \rho(h)X=g_a(h) X g_b(tht^{-1})^t,
\]
`Representation.coind H.subtype ρ` is irreducible in the sense of `Representation.IsIrreducible`. As in `UnitaryPairsStatement`, this is the function model of finite-index induction. The repeated factor splitting (5.8.6) does not satisfy the stated surjectivity hypothesis.
