# Unitary normalization of compact standard intertwining integrals on lines

`StandardLineStatement` specializes the analytic criterion in
`PolarOperators` to a pair of standard operators in the compact
induction pictures of `Langlands.Plancherel`. The motivation is the
unitary normalization and adjunction in Arthur, *Intertwining operators
and residues I. Weighted characters* (1989), §2, Theorem 2.1,
pp. 28–29, and the use of opposite factors in *Canonical normalization
of weighted characters and a transfer conjecture* (1998), §2, pp. 5–8.

## Hypotheses

Over a nonarchimedean local field take an affine group scheme locally
of finite type. A `StandardPair` includes connected reductivity and
three cocharacters with the same centralizer. The first fixes the
common Levi. The other two specify parabolics with trivially
intersecting radicals and reciprocal modulus characters. Assume
squared modulus compatibility in each direction, a compact open
subgroup giving both Iwasawa decompositions, and preservation of
membership in this subgroup by both Levi projections.

The inducing smooth complex representation is irreducible and
admissible with an invariant positive form. Each compact standard
integral has a rational continuation and a nonempty open set inside
its full domain of convergence. On a nonempty common regular open set
the two round trips act by the same scalar. In each compact picture
fix a vector and a linear functional taking value one on it.
The rational composite scalar \(S\) computed with the first vector
and functional is nonzero, and \(S^{-1}\) is regular at the unitary
parameters in the sense of `RationalFunctionUnitaryRegular`. These
are the hypotheses used in `DynamicCommonLeviPairPoleData`.

## Conclusion

`StandardPair.Normalizable` gives a single fraction \(n/d=S^{-1}\)
in the rational function field with \(d\) nonvanishing on the unitary
torus, and a dense subset \(B\) of that torus. Consider any map
\(\tau\) from the complex plane to the unramified characters whose
evaluations at group elements are entire. Suppose \(\tau(it)\) is
unitary with unitary lift \(\rho(t)\) and meets \(B\) for some real
\(t\). Then \(D=\rho^{-1}(B)\) is dense in the real line, and both
operators are regular at \(\tau(it)\) for \(t\in D\).

Write \(J,J'\) for `forward` and `reverse`, the continued operators
transported to the normed compact pictures. With
\(\mu=(n/d)\circ\tau\), `HasPolarOperators` gives opposite factors
\(r,s\) meromorphic along the imaginary axis with the punctured
conjugacy relation of `IsOppositePair`. Wherever \(\mu(it)\ne0\)
they are real analytic and nonzero on the axis near that point,
with \(\mu=(rs)^{-1}\) there. On \(D\), the operators
\(r(it)^{-1}J\) and \(s(it)^{-1}J'\) are the two directions of a
linear isometric equivalence. The equivalences extend over all real
\(t\) with each vector image real analytic in both directions.
The factors and equivalences may depend on the line.
