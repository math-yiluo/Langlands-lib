# Fixed classes of the moving torus

Take equivariant maps of integral representations
\(M\xrightarrow{v}N\xrightarrow{p}A\) and a linear map \(r:S\to M\).
Suppose \(N\) is free, \(p\) is surjective,
\(\ker p=\operatorname{im}(vr)\), and precomposition with \(v\)
is injective on complex logarithms.

`fromFixed` embeds the fixed dual of \(A\) into `PeriodSpace.Space v`
by pulling back a complex character along \(p\) and then applying
`move`. `mem_fromFixed_range` characterizes the image by three tests.
The class must belong to the moving torus, be fixed under the group,
and have exponential trivial on \(r(S)\).

## Proof and application

Equivariance makes precomposition on logarithms preserve the partial
periods, so `pull` acts on classes. The formula `pull_move` follows
by lifting a character to a logarithm. Since `move` is injective, a
point of the moving torus is fixed exactly when its character of
\(N\) is invariant.

The exponential of the class is the character pulled back along \(v\).
Triviality on \(r(S)\) therefore allows the character of \(N\) to
descend through \(p\). Surjectivity of \(p\) makes the descended
character invariant and gives uniqueness. Conversely each invariant
character of \(A\) has all three properties after pullback.

In the relative lattice presentation of `PairTateAligned`, \(r\) is
induced by the simply connected cover, \(v\) by the quotient torus,
and \(p\) is the relative projection. The third test is then the
annihilator condition used to detect centrality.
