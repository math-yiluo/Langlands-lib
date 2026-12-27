# A nilpotent logarithm in a closed subgroup

Let \(F\) be a nonarchimedean local field of characteristic zero and
\(j:J\to G\) a closed inclusion of affine group schemes over \(F\), with
\(G\) locally of finite type. Suppose \(z\in J(F)\) and for every matrix
representation \(\rho\) of \(G\) the matrix \(\rho(j(z))-1\) is nilpotent.

`RaoLogarithmStatement` asserts that some \(X\in\operatorname{Lie}(J)(F)\)
satisfies, for every matrix representation \(\sigma\) of \(J\),

\[
  d\sigma(X)\ \text{is nilpotent},\qquad
  \sum_{m\geq 0}\frac{d\sigma(X)^m}{m!}=\sigma(z).
\]

The series assertion uses `IsLieExponential` and includes convergence.
No additional bound on residue characteristic occurs.

This is an internal lemma for the decomposition into semisimple and
unipotent factors in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.2, pp. 185–186. For `EquisingularJRaoStatement`
the subgroup is the neutral centralizer of the semisimple part, while
`IsUnipotentRational` tests the other factor in the ambient group.
In a closed matrix embedding the point preserves the flag of images of
powers of its difference from the identity and acts trivially on the
successive quotients. Intersecting with the corresponding unitriangular
group permits the use of the exponential theorem for unipotent groups.
