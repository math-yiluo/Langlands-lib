# The unitary dual Lie algebra in tensor coordinates

Mok, *Endoscopic classification of representations of quasi-split unitary groups*, p. 6, (1.0.2) and (2.1.1), writes the pinned action on the dual group $\mathrm{GL}_n(\mathbb C)$ as
$$\theta(g)=\Phi_n(g^{-1})^t\Phi_n^{-1}.$$
Here $\Phi_n$ is the signed antidiagonal. Set $J=\Phi_n^{-1}$ and $s=-(-1)^{n-1}$ for $n>0$. Lean uses natural subtraction and includes the vacuous zero-dimensional case. The Library's `UnitaryExtension.theta` gives this involution. `UnitaryAdjoint.rho` uses `Doubling.graph` to realize the dual group by $\rho(g)=\operatorname{diag}(g,\theta(g))$ on the sum of two copies of the defining space. The matrix `Doubling.swap` interchanges those copies.

`UnitaryAdjointStatement` identifies the complex curve tangents at the identity of the image of $\rho$. Each such tangent has a unique parameter $Z\in M_n(\mathbb C)$ and every $Z$ occurs, by the formula
$$T(Z)=\operatorname{diag}(ZJ,\ s Z^t J).$$
Conjugation by $\rho(g)$ takes $T(Z)$ to $T(g Z \theta(g)^t)$, and conjugation by the interchange takes $T(Z)$ to $T(s Z^t)$.

These formulas give the tensor action and signed interchange used before decomposing the adjoint representation along a parameter in Mok, Lemma 5.8.1, pp. 141–142, (5.8.9). The coordinate assertion is derived from the pinned action. It does not assert the irreducible decomposition in that lemma.
