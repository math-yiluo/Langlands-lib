# Local Hecke operators and character intertwiners

Let \(\rho\) be a complex representation of a topological group and let
\(A\) be a linear equivalence with \(\rho(g)A=\chi(g)A\rho(g)\) for a
character \(\chi\) with open kernel.
`CharacterIntertwinerSmoothFiniteRankStatement` asserts that
\(z\mapsto AzA^{-1}\) and \(z\mapsto zA^{-1}\) each preserve smooth finite
rank. The proof intersects a witnessing compact open subgroup with
\(\ker\chi\). On that intersection \(A\) and its inverse commute with the
action, so the conditions on the range and on right invariance follow.

Suppose the occurrences of \(\rho\) in \(\pi\) separate bounded
operators, and write \(Y(z)\) for the operator associated to a Hecke
endomorphism \(z\). Let \(I\) satisfy the same covariance as \(A\), with
respect to \(\pi\) restricted to the local group. If \(z\) and
\(AzA^{-1}\) are Hecke endomorphisms, `localOperator_characterTwist`
proves \(IY(z)=Y(AzA^{-1})I\). For any occurrence \(j\), the map
\(IjA^{-1}\) is an occurrence because the scalar factors cancel. The
characterization of \(Y\) on occurrences and separation yield the
operator equality.

These are the local covariance and smoothness steps for applying trace
factorization to the determinant weight in Henniart–Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)*,
§8.10.
