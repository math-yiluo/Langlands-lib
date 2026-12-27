# Selection for unitary exponential eigenvalues

`WeylExponentialSelectionStatement` is an internal specialization of `WeylSelectionStatement` and `WeylKernelProjectionStatement`. Its purpose is to treat eigenvalues arising by twisting a central character in real coordinates. It makes no identification of the underlying operators with representation theoretic data.

On an open neighborhood of zero in a finite dimensional real normed space, let $T(t)$ be a smooth family of endomorphisms of a finite dimensional complex normed space $X$. Consider a finite family of continuous rows $F_i(t):X\to Y_i$ with finite dimensional complex targets satisfying
$$
F_i(t)T(t)=\mu_i(t)F_i(t),\qquad \mu_i(t)=a_i\exp(\mathrm i b_i(t)),\qquad |a_i|=1.
$$
Each real linear form $b_i$ is exposed in the family, meaning that it is strictly larger than every other form at some vector depending on $i$. Where the $\mu_i(t)$ are pairwise distinct, assume each row is surjective and every eigenvector of $T(t)$ in the common kernel has eigenvalue of modulus at most a uniform $\rho<1$.

Given vectors $x_i\in X$, suppose every pair of rows at zero with $x_i\ne x_j$ maps $X$ onto $Y_i\times Y_j$. Then there exists one vector $y$ with $F_i(0)y=F_i(0)x_i$ for all $i$. The exponential law supplies local divisibility by the eigenvalue differences. Exposure rules out three forms agreeing identically on a hyperplane, while the decay bound supplies the required projection.
