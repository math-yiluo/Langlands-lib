# Tate cocycles of a pair at a finite splitting level

Let \(f:S\to T\) be a map of tori, let \(E/F\) be a common finite
Galois splitting field, and write \(G=\operatorname{Gal}(E/F)\).
Let \(a\) be a two-cocycle with values in the idèle classes of \(E\).
For \(s\in X_*(S)^G\) and \(x\in X_*(T)\) satisfying
\(f_*s=Nx=\sum_{t\in G}tx\), `AtLevel.total` constructs a cycle in
the shifted complex `TorusClass.pair f`. Before inflation and
evaluation its first two coordinates are

\[
  A(g,h)=a(g,h)\otimes s,\qquad
  B(g)=\sum_{t\in G} a(g,t)\otimes (gt)x .
\]

This extends the degree minus one cochain formula in
`Langlands.Cohomology.Tate.NormZeroCocycle` to the shifted pairs of
the adelic-class calculation in Labesse, *Stable twisted trace
formula, elliptic terms*, IV.1, p. 511. With an arithmetic fundamental
cocycle and \(s=0\), the second coordinate uses the formula of
`GlobalTateNakayama` for the torus isomorphism of Kottwitz, *Stable
trace formula, elliptic singular terms* (1986), (2.1.1), pp. 373–374.
The construction here works for any \(a\) and stays at one finite
level. It does not assert independence of the level or of \(a\).

## Proof

The lemma `tate_boundary` calculates \(gB(h)+B(g)-B(gh)\) for an
arbitrary tensor representation. Reindex the sum for \(B(g)\) by
left multiplication by \(h\). The cocycle identity in the first
tensor factor leaves \(a(g,h)\) in every summand, so the result is
\(a(g,h)\otimes Nx\).

The cochains `two` and `one` are obtained by restriction of Galois
automorphisms to \(E\) followed by `evalTensor`. The restriction is
locally constant. Equivariance of evaluation transports the cocycle
identity for \(A\) and the boundary identity for \(B\) to the adelic
quotient. By naturality of evaluation and \(Nx=f_*s\), the latter
boundary equals the image of the first coordinate under \(f\).

Finally `total_norm` takes \(s=Nu\) and \(x=f_*u\). The one-cochain
formed from \(u\) on the source torus, together with the neutral
element on the target, has precisely this total boundary. Thus
the norm relation gives the trivial class.
