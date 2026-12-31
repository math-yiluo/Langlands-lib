# Finite Fourier intertwiners with counting measures

This is the finite model of Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.8, pp. 90–92, especially (A.8.1) and the intertwining assertion of Theorem A.8.2. Let $V$ be a finite symplectic space over a finite field $k$ of odd characteristic, $\eta$ its pairing, $\psi:k\to\mathbb C^\times$ a nontrivial additive character and $L,M$ Lagrangians. Lean uses a common universe for $k,V$. The sum needs only `Finite V` and invertible two. The proofs of intertwining and normalization work for an alternating pairing and arbitrary character, with self-orthogonality required of the target. No transversality is assumed.

Use `lagrangianEquivariantSubmodule` of `Langlands.Theta.Heisenberg.Intertwiner`, writing $f(z)$ for the value at the lift of $z$ with zero central coordinate. Thus $f(a+z)=\psi(\eta(z,a)/2)f(z)$ for $a\in L$. The representation `heis` restricts `regular` to this subspace. It sends $(v,t)$ to

$$ f(z)\longmapsto \psi(t)\psi(\eta(z,v)/2) f(z+v). $$

In particular the centre acts by $\psi$. The unnormalized operator `raw` sums `lagrangianIntegrand` over the whole target. Translation of the index by a vector of $M$ and the vanishing of $\eta$ on $M$ show that the output satisfies the target equivariance. Expanding bilinearly shows that `raw` commutes with right translation.

Take counting measures on the ambient space, the intersection and the two model quotients. The resulting measures on the two Lagrangian quotients are counting measures. For a perfect finite pairing the measure dual to counting gives mass $1/|M/(M\cap L)|$ to each point, giving the following specialization of (A.8.1). With $I=M\cap L$, `fourier` is defined by the left hand side and `fourier_quotient` proves the equality

$$ \frac{\sum_{b\in M}\psi(\eta(b,z)/2) f(b+z)}{\sqrt{|M||I|}}
 =\frac{\sum_{\bar b\in M/I}\psi(\eta(b,z)/2) f(b+z)}{\sqrt{|M/I|}}. $$

The quotient summand is `lagrangianIntegrandQ`. Splitting $M$ as a set into the quotient times the intersection shows that each summand occurs $|I|$ times. Positive real square roots fix the normalization. For $M=L$ equivariance cancels the phase and the normalized sum is the identity. The module proves the intertwining law with this normalization. Inversion for distinct subspaces, unitarity and triple composition are separate assertions.
