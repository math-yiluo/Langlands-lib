# Inversion and unitarity of finite Fourier operators

This is the finite counting measure case of Fintzen–Kaletha, arXiv:2611.31396v1, pp. 91–92, formula (A.8.1) and Theorem A.8.2. Let $k$ be a finite field with $2$ invertible, $V$ a finite $k$-space, $\eta$ an alternating form and $\psi:k\to\mathbb C^\times$ a nontrivial additive character. Take $L=L^\perp$ and $M=M^\perp$. No complementarity assumption is needed. All sums act on the entire finite induced model.

`fourierEquiv` packages the operator $F_{M,L}$ of `Langlands.Theta.FourierWeil.Finite` as a linear equivalence, with inverse $F_{L,M}$. Its forward map intertwines the Heisenberg actions by `fourier_heis`. For inversion only the finiteness of $V$ is required. The dimension identity for orthogonal spaces and $V^\perp\subset L$ give $2\dim L=\dim V+\dim V^\perp$, so $|L|=|M|$. Write $R_L$ for the unnormalized sum `raw`. For an $L$-equivariant function $f$ one has

$$ R_L R_M f=|L|\,|L\cap M| f. $$

Indeed, expand $R_M$ as the sum of shifts indexed by $m\in M$. By `raw_shift` the outer sum involves the character $a\mapsto\psi(\eta(m,a))$ on $L$. Outside $L$ this character is nontrivial by self-orthogonality and the character annihilator identity. The corresponding terms vanish. For $m\in L\cap M$ the shift fixes $f$, leaving $R_L f=|L|f$. The two equal positive weights cancel the resulting factor.

The pairing `modelPair` uses the convention of p. 91, linear in the first argument. For every choice $r$ of quotient representatives, `modelPair_quotient` gives

$$ \langle f,g\rangle_L=|L|^{-1}\sum_{z\in V}f(z)\overline{g(z)}=\sum_{q\in V/L}f(r(q))\overline{g(r(q))}. $$

The character factors cancel within each coset. The same cancellation and translation of $V$ give `heis_unitary`. The sum of squared norms proves strict positivity of the real part on nonzero diagonal entries.

In the ambient counting pairing the shift by $a$ is adjoint to the shift by $-a$ by translation and alternation. Negating the index in the sum makes $R_M$ self-adjoint. For $f$ in the $L$ model and $g$ in the $M$ model this gives $\langle R_M f,g\rangle=|M|\langle f,g\rangle=\langle f,R_L g\rangle$ in the ambient pairing. Equal cardinalities and equal real weights then give `fourier_adjoint` on the quotient models. Combining it with inversion proves `fourier_unitary`, the equality of the pairings before and after applying the operator.
