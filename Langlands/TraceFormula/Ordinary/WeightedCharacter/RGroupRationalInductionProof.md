# Proof for normalized induction of square-integrable standard Levi data

`RGroup.rationalInduction` applies `exists_constantTermPremises_of_joint` to
`jointSpecialCompactBasisExistence` before choosing any Levi or representation.
This provides one compact open $K$ with minimal Iwasawa decomposition, a
simultaneous standard basis and, for every standard Levi $M$, the Cartan covering
and the Iwasawa decomposition in $M(F)$ for $K\cap M(F)$.

For the chosen parabolic, the Levi projection is continuous and the left quotient
of $G(F)$ by the parabolic is compact. Irreducibility gives a nonzero inducing
space, so surjectivity of evaluation on normalized induction gives a nonzero
induced space. Admissibility follows by `normalizedInductionFunctor_obj_isAdmissible`.
Compact open subgroups are cofinal in the Levi, so the left Haar square-integrability
theorem provides an invariant positive definite form on the inducing space.
The ambient group is unimodular and the modular character of the parabolic is
the modulus on its unipotent radical. Thus the compact quotient unitarity
theorem applies to the normalized induction.

The intersection $K\cap M(F)$ is open and compact. The standard Levi coefficient
estimate for this intersection gives the bound by `rationalLeviXi`. For each
induced coefficient take the pure tensor of its vector and smooth functional.
By `range_rationalInducedCoefficientMap` its image under `normalizedCoefficientMap`
is the image of some $\Phi$ under `rationalInducedCoefficientMap`. The norm
bound on that image yields the desired estimate with `rationalXi` on $G(F)$.
