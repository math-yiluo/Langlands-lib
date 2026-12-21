# The whole torus as central subgroup

This is the full-center case of the local convention of Arthur,
*A stable trace formula I*, §1, pp. 13–14 of the retained PDF. Let $G$
be a commutative group with a real reductive realization. Take $Z=G$ and
a circle-valued character $\zeta$. The quotient map is the unique map to
$\mathrm{GL}_0(\mathbb R)$ with the real reductive structure `glReal 0`.
`quotient_properties` checks continuity, openness, surjectivity and kernel.
Use the resulting constant quotient weights for `ArchTorus.schwartz`.

Every equivariant test satisfies
$$
 f(x)=\zeta(x)^{-1} f(1).
$$
The condition of compact support modulo $Z$ is automatic. The two-sided
translates are scalar multiples of $f$, so smoothness and equivariance
characterize membership in the Hecke space. For the Schwartz space,
`IsEquivariant.mixed` in `ArchCentral` gives the same character law for
each mixed derivative. Its norm is therefore constant. As both weights
are constant, the weighted supremum reduces to one finite value. This
proves `mem_schwartz` and hence equality of the two carriers.

Evaluation at the identity is linear and injective into $\mathbb C$ on
the Hecke space, making it finite-dimensional. Both topologies are
Hausdorff by continuity of evaluations. Thus the identity on functions is
a continuous linear equivalence `heckeEquiv` with continuous inverse,
and `dense` follows by surjectivity. The argument applies even without
a smoothness assumption on the character. It gives dimension at most one
and does not assert nonvanishing for arbitrary characters.
