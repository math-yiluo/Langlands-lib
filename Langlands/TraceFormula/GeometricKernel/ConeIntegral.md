# Finite integration of the affine flag expansion

For a fixed regular point, truncation parameter \(p\) and outer argument
\(x\), write \(U_{I,q}\) for `parameterCone` in the real centralizer
space \(E\). Given a set \(K\subset E\), lists of flags \(J_I\), a measure
\(\mu\) and a function \(f:E\to\mathbb C\), `coneIntegral` is
\[
 \sum_I (-1)^{\#I^c}\sum_{q\in J_I}
       \int_{K\cap U_{I,q}} f(v)\,d\mu(v).
\]
Here the complement is in the set of simple root orbits. For compact
\(K\) and a compact set of outer arguments, `exists_coneLists` supplies
finite lists containing every flag that contributes anywhere in these
ranges. The lists work for every torus section by independence of the
regions.

Suppose \(K\) is compact and contains the support of the signed density,
and take lists covering the contributing flags on \(K\) at \(x\).
`integral_parameterDensity_eq_coneIntegral` computes the integral of that
density for any Borel measure finite on compact sets. Take
\(f(v)=\omega(\sigma(v))\) for the section \(\sigma\) and continuous
circle character \(\omega\). Restrict the full integral to \(K\) before
applying `parameterDensity_finite`. Continuity of \(f\) on \(K\) and
openness of the regions make every restricted indicator term integrable.
Linearity of integration and the indicator formula give the result.

`FlagMeasures.heightWeight_eq_coneIntegral` applies this calculation to
the additive Haar measure transported from the height quotient when
\(\omega\) kills the height kernel. Otherwise the height weight is zero.
When \(\omega\) is trivial on the entire norm-one centralizer,
`FlagMeasures.heightWeight_eq_coneVolumes` replaces each integral with
the measure of \(K\cap U_{I,q}\). These identities follow from the
logarithmic change of variables and local finiteness. The individual
unrestricted cone integrals need not converge.
