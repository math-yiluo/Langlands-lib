# Relative Fourier–Heisenberg–Weil action

Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.8, p. 93, Definition A.8.4 and Corollary A.8.5, describe a representation of the relative extension acting together with the Heisenberg group. This construction treats a finite symplectic space over a finite field of odd characteristic, with nontrivial additive character \(\psi\) and a Lagrangian \(L\). It uses the relative extension constructed from `MaslovIdentities`, the sign, repeated-argument and four-term identities of Proposition A.2.5. These identities are an explicit parameter here.

Let \(\chi:QW(k)\to A\) and \(\rho:A\to\mathbb{T}\) be homomorphisms with \(A\) commutative and \(\rho\chi=\widetilde\gamma_\psi\). For example take \(\chi\) to be the identity on the multiplicatively written Witt group. `relativeWeil` assigns \(\rho(a)R_g\) to \((a,g)\) in the extension with coefficients changed by \(\chi\). In its multiplication proof the factor \(\rho\chi(\tau(L,gL,ghL))\) from `relative_mul_left` agrees with the multiplier from `rotation_mul`. The coefficient subgroup acts by \(\rho\) by `relativeWeil_central`.

For a group mapping to the symplectic group by \(p\), `Jacobi p` uses Mathlib's semidirect product in the order \(H(V)\rtimes G\). The pair \((y,x)\) represents the product of the normal factor with the acting factor. `withHeis` maps it to \(\operatorname{Heis}(y)R(x)\) for any covariant representation \(R\). The proof of multiplicativity commutes \(R(x)\) past a Heisenberg operator using covariance.

`relativeFourierWeil` applies this construction. `relativeFourierWeil_ordered` evaluates the product in the order of Definition A.8.4,
\[
 \operatorname{inr}(a,g)\operatorname{inl}(y)\longmapsto
 \rho(a)R_g\operatorname{Heis}(y).
\]
Thus the operator differs from the specified projective representative by the explicit circle scalar, and restriction to the Heisenberg group gives precisely `heis`. Unitarity follows by cancelling the common scalar against its conjugate and applying unitarity of the two factors for the counting pairing. The representation takes values in linear endomorphisms, whose inverses are the images of group inverses.
