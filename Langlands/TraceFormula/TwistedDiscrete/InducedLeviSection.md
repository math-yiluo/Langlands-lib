# Normalized Levi sections and the compact-picture pairing

Fix an `InducingParabolic` with Levi inclusion $j$ into the ambient group and inclusion $l$ into the parabolic. For a square-integrable inducing form $\phi$, `leviSection` assigns to $k\in K$ the vector of $L^2([M])$ represented by

$$
m\longmapsto e_{-\rho_P}(l(m))\,\phi(j(m)k).
$$

Here $[M]$ is the canonical quotient by the positive split component and the rational points. The factor $e_{-\rho_P}$ is `parameterPower` at the negative half modulus. `memLp_normalizedLeviValue_slice` supplies square integrability at every $k$. `continuous_leviSection` applies `normalizedLeviSliceBasis` to write each class as a finite sum of fixed classes with continuous coefficients.

The pairing in `exists_leviSection_pairing` also permits independently translated forms. Suppose $x,y$ are represented in the weighted induced space by $\phi(\cdot a)$ and $\psi(\cdot b)$. For every $k$, let $u(k)$ and $v(k)$ be canonical quotient classes given by the displayed expression at $ka$ and $kb$ respectively, using $\phi$ and $\psi$. Then

$$
\langle x,y\rangle = C \int_K \langle u(k), v(k)\rangle\,dk
$$

for a single $C>0$ depending only on the induction data, with probability Haar measure on $K$. The inner products are conjugate linear in the first variable. The existence of the indicated representatives at translated arguments is a hypothesis of this formula. The translates themselves need no compact finiteness.

This comparison follows from `inner_eq_inducedInnerProduct` and `exists_inducedInnerProduct_eq_mul_normOneInducedInnerProduct`. Translation preserves rational Levi invariance and split equivariance. The measure-preserving homeomorphism from the norm-one quotient to the canonical quotient transports the inner product of the slices. In `normalizedLevi_ae_normOne`, invariance removes the choice of coset representative and the normalizing factor is one on the norm-one subgroup. The comparison uses the entire canonical Levi quotient space and makes no assertion of discrete spectral support.
