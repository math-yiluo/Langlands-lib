# Symplectic transport in the finite induced model

Fintzen–Kaletha, *Appendix A*, arXiv:2611.31396v1, p. 92, define \(A_g\) and \(R_g\) between Theorems A.8.2 and A.8.3. This module gives their finite versions using counting measure on every quotient. We work over a field of characteristic different from two. For the projective law the field and vector space are finite, the form \(\eta\) is alternating, the inducing subspace \(L\) equals its orthogonal, and \(\psi\) is nontrivial. Nondegeneracy of the ambient form need not be assumed separately here.

`transport ψ g L` is the linear equivalence \(A_g f(z)=f(g^{-1}z)\) from the model at \(L\) to the model at \(gL\). The inverse uses \(g\) in the argument. Invariance of the form gives the two equivariance conditions and `transport_heis` for the action \((v,t)\mapsto (gv,t)\). Reindexing the ambient sum and using \(|gL|=|L|\) gives `transport_unitary` for the quotient pairing.

`transport_fourier` moves \(A_g\) past \(F_{M,L}\), changing the latter to \(F_{gM,gL}\). The restriction of \(g\) reindexes the entire sum over \(M\). It also identifies the two intersections in the weights because it is injective.

`rotation` is \(R_g=F_{L,gL}A_g\). `rotationEquiv` packages its invertibility. The operator at the identity is the identity, and `rotation_heis` and `rotation_unitary` follow from the corresponding properties of the two factors. To prove `rotation_mul`, move transport across the inner Fourier map. The two transports compose by precomposition, and `fourier_comp` evaluates the two remaining Fourier maps. This yields
\[
 R_g R_h=\widetilde\gamma_\psi(\tau(L,gL,ghL))R_{gh},
\]
with the same order of the three subspaces as in the relative Maslov cocycle.
