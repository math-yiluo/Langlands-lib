# The cyclic sum in finite Fourier composition

Theorem A.8.3 of Fintzen–Kaletha, arXiv:2611.31396v1, p. 92, identifies the scalar of a triple of Fourier intertwiners with the renormalized Weil index of the Maslov class. Here `tripleSum` and `fourier_triple` compute the scalar directly as a finite quadratic sum, before the comparison with the index on the radical quotient.

Let $V$ be finite with alternating pairing $\eta$ over a field with $2$ invertible, and take a nontrivial complex additive character $\psi$. Let $L,M,N$ be self-orthogonal in the sense $L=L^\perp$ and likewise for the other two subspaces. Use the counting measures of `FourierWeil.Finite`. With $w(A,B)=(|A||A\cap B|)^{-1/2}$ the scalar of $F_{L,M}F_{M,N}F_{N,L}$ on the model for $L$ is

$$ w(L,M)w(M,N)w(N,L)\sum_{(a,m,n)\in L\times M\times N}\psi\left(\frac{\eta(a,m)+\eta(m,n)+\eta(n,a)}{2}\right). $$

This is the cyclic quadratic form of Definition A.2.2 on p. 75, divided by two as in Definition A.7.4 on p. 90. All terms are included even when the form is singular.

Write $S_a$ for the operator `shift` obtained by left multiplication in the function argument. Then $S_a S_b=\psi(\eta(b,a)/2)S_{a+b}$. For $a\in L$ we have $S_a f=f$, so $S_a S_x f=\psi(\eta(x,a))S_x f$. In the sum over $a\in L$ the resulting character sum vanishes unless $x\in L$ by `mem_charOrthogonal_submodule`. In that case $S_x f=f$. Thus the sum equals $\sum_a\psi(\eta(x,a)) f$ in either case.

Summing first in $L$ after combining $S_m S_n$ gives the scalar before weights as

$$ \sum_{m,n}\psi(\eta(n,m)/2)\sum_a\psi(\eta(m+n,a)). $$

The bijection $(a,m,n)\mapsto(-2a,m,-n)$ in the full cyclic sum gives exactly this expression. This establishes the phase and the order of the vertices using only finite sums. No Maslov cocycle identity is assumed.
