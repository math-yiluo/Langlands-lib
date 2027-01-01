# Finite quadratic sums as a character of the Witt group

Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.7, pp. 88–90, describes the Weil character, uses the finite Gauss sum formula in the proof of Lemma A.7.2(2), and defines the renormalized index in Definition A.7.4. This module constructs the finite character with values in the unit circle. It keeps the absolute phase, including that of a line. It does not establish the sharper root-of-unity bound.

Let $k$ be a finite field of odd characteristic with a nontrivial additive character $\psi:k\to\mathbb C^\times$. For a quadratic form $q$ on a finite-dimensional $k$-space $V$ write $S_\psi(q)=\sum_{x\in V}\psi(q(x))$ (`total`). For a generator $P=(V,q)$ of `Witt.QW`, `gamma_ofSpace_coe` gives

$$\gamma_\psi([P]) = S_\psi(q)/\sqrt{|V|}.$$

In particular the positive square root is taken on the space of the nonsingular representative. The construction on generators and the homomorphism `gamma` use only finiteness of the field and nonsingularity of polar pairings. Invertibility of two enters at radical descent and the half argument.

To verify the formula has modulus one, translate one summation variable in $S_\psi(q)\overline{S_\psi(q)}$ to obtain

$$\sum_x \psi(q(x))\sum_y \psi(b_q(x,y)),\qquad b_q(x,y)=q(x+y)-q(x)-q(y).$$

For $x\ne 0$ the character in $y$ is nontrivial by nonsingularity and the character annihilator of the whole space, so the sum reduces to $|V|$. The normalized sum `onSpace` is invariant under isometry by reindexing. It is multiplicative for orthogonal sums by factoring the double sum and its modulus. For the plane $xy$ the sum over $y$ vanishes unless $x=0$, leaving the positive number $|k|$ before normalization. These three relations give the character via `QW.lift`. The input of the homomorphism uses `Multiplicative` for the additive Witt group.

For a possibly singular form, `total_reduce` counts the fibers over $V/\operatorname{rad}(q)$. The factor $|\operatorname{rad}(q)|$ is positive, so `gamma_classOf` identifies the value on the radical quotient with $S_\psi(q)/|S_\psi(q)|$. Replacing $\psi(t)$ by $\psi(t/2)$ preserves nontriviality. This defines `gammaTilde` on the whole Witt group and gives `gammaTilde_classOf` by termwise equality of the full sums for $q$ with the new character and $q/2$ with the original one.
