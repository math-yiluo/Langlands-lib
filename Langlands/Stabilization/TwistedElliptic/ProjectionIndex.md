# Invariants, coinvariants and the moving determinant

`Langlands.Stabilization.TwistedElliptic.invariantProjection` is the map
\[
 b:X^\theta\longrightarrow X_\theta
\]
obtained by restricting the coinvariant projection to the fixed lattice.
The target uses the action of all integral powers of the twist. This is
the invariant-to-coinvariant map in the comparison following (6.4.14)
in Kottwitz and Shelstad, *Foundations of twisted endoscopy*, Astérisque
255 (1999), pp. 100–101.

Let \(X\) be a finite free abelian group with automorphism \(\theta\).
Put \(d=\theta-1\), and suppose \(d^2 x=0\) implies \(d x=0\).
`invariantProjection_index` proves injectivity of \(b\) and the identity
\[
 [X_\theta:b(X^\theta)] =
 \left|\det(1-\theta\mid X_{\mathbb Q}/X_{\mathbb Q}^\theta)\right|
\]
after casting both sides to the reals. In particular the index counts
torsion in the coinvariants. `j_eq_projection_index` applies this to
`Coefficient.GlobalData` with its split lattice, its induced twist and
its semisimplicity assumption. The determinant there is `Coefficient.j`.
The result concerns that lattice. Applying it to a different character
model requires an identification of the actions.

## Proof

Write \(K=\ker d\), \(R=dX\), and let \(S\) be the saturation of \(R\).
`Coefficient.twistPowers_ker` identifies the kernel of the projection
with \(R\). By `Coefficient.movingLattice_disjoint_ker`, \(S\cap K=0\),
so \(b\) is injective. The index of its image is \([X:K+R]\).

The intermediate subgroup \(S+K\) gives
\[
 [X:K+R]=[S:R][X:S+K].
\]
Indeed, \(S\cap(K+R)=R\). On the other hand, the map \(d\) gives
\([R:dS]=[X:S+K]\), hence the same product is \([S:dS]\).
This calculation works even when \(S+K\) is a proper subgroup of \(X\).

On \(S\) the difference is injective. Apply `Submodule.natAbs_det_equiv`
to its isomorphism onto its image. Base change of the determinant and
`Coefficient.quotientDeterminant` identify the resulting absolute value
with the quotient determinant above, including the sign change from
\(\theta-1\) to \(1-\theta\).
