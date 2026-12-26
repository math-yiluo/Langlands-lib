# Fixed characters and the central quotient

Let \(Z\) denote the ambient dual centre and \(Z_1\) its intersection
with the endoscopic dual group. Use \(M\) for `A.G.M` and \(N\) for
`RelativeCentre.characters A`. Thus \(N\) consists of those characters
in \(M\) trivial on \(Z_1\). The map `RelativeCentre.quotientEquiv`
realizes the group \((Z/Z_1)^\Gamma\) occurring in Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, §6.4, pp. 99–100. More precisely,
under `IsReductiveModel` for the ambient group and `HasDiagonalCartan`
for the endoscopic dual, it identifies `centralQuotient D` with
\[
   \operatorname{Hom}(N,\mathbb C^\times)^\Gamma
\]
as an abstract group. Its value on a lift is restriction of the
evaluation character to \(N\).

## Detecting the intersection

`annihilator` proves that \(z\in Z\) belongs to \(Z_1\) if and only if
it is trivial on \(N\). To see the reverse implication, first note
that \(N\) contains every difference \(\operatorname{pull}(m)-m\).
Thus \(z\) is fixed by conjugation by \(s\), so it suffices to work
in the fixed characters for `twistPowers A.pull`.

The subgroup corresponding to \(Z_1\) in those fixed characters
contains their identity component. Indeed, evaluation in the matrix
group is continuous and takes values in the centralizer of \(s\).
The identity component of that centralizer is the endoscopic dual
by `EndoscopicDatum.dual_eq`.

For any finitely generated module, `detect` shows that a subgroup of
fixed characters containing the identity component is cut out by
evaluations on the module. It uses `componentDuality` to pass to the
dual of the finite torsion subgroup of coinvariants. There finite
abelian duality identifies a subgroup with its double annihilator.
Every torsion coinvariant can be represented in the original module.
Applying this criterion gives the required detection of \(Z_1\).

## Fixed classes and lifts

Divisibility of \(\mathbb C^\times\) extends every character of \(N\)
to \(M\). Two extensions agree on \(N\) precisely when their ratio
belongs to \(Z_1\). By `automorphismIndices` a central matrix is a
central lift precisely when all its commutators with elements of the
endoscopic group belong to the endoscopic dual. This translates into
Galois invariance of the restriction, since `lift_action` realizes
every Galois operator on \(M\). The resulting map `onLifts` is
surjective with kernel `centralMap D`'s kernel. Passing to this
quotient gives the asserted isomorphism.
