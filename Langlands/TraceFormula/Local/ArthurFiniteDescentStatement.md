# Finite reduction in the outer variable of twisted descent

`ArthurFiniteDescentStatement` concerns the perturbation sum of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2(2), pp. 185–186. It derives a finite reduction from
Arthur, *The local behaviour of weighted orbital integrals*, §6, pp.
250–252, especially the compactness argument after (6.4). It includes
the character in the twisted formula.

Take `ArthurData` with `HasAdjointWeights` over a nonarchimedean local
field \(F\) of characteristic zero (`F : Type`), with the affine and
local finite type assumptions of `ArthurIntegralStatement`. Fix a Levi
point \(p=us\) with Jordan data, a centralizer model, and correction data
whose coroot projections are scalar multiples of the corresponding
root projections in \(a\).
Use \(i\) for the group embedding and \(j\) for the twisted embedding.
Put \(u_0=i(u)\), \(b=i(X.\mathrm{cen}(t))\), and write
\[
 Z=i(M_p(F)),\qquad H=i(M_s(F)),\qquad K=G_{j(s)}(F)
\]
for the images of the algebraic neutral centralizers. Given Haar measure
on \(G(F)\) and orbit measure data on \(Z\backslash G(F)\), there are
inclusions \(Z\le H\le K\), two-sided Haar measures on \(H,K\), and
compatible quotient measures on
\[
 Z\backslash H,\qquad H\backslash K,\qquad K\backslash G(F).
\]
The subgroup identifications preserve the specified Haar measures of
\(Z,H\). Borel sections exist for the two inner projections.

The filter approaching one off the root walls is nontrivial. There is
a list of nonzero restricted roots \(\alpha_k\) of length equal to the
ambient minus Levi dimension of the fixed subspaces of the twisted
adjoint differentials at \(j(s),s\). There is a function \(q\) with
\(q(\xi)\xi\) equal to the sum of projected Arthur vectors
\(\rho^{\rm Art}(\beta,u)\check\beta\) for indivisible correction roots
projecting to \(\xi\). Use the factors
\[
 d(t)=\left|\prod_k (1-\chi_{\alpha_k}(t))\right|_F^{1/2},\qquad
 c_L(t)=\sum_{\substack{B\subseteq S_L\\|B|=\dim a-\dim L}}
 \operatorname{vol}_{\rm Gram}(B)
 \prod_{\xi\in B}\frac{q(\xi)}2\log|\chi_\xi(t)-\chi_\xi(t)^{-1}|_F.
\]
Here \(S_L\) is the set of distinct nonzero projections to \(a\) of
roots perpendicular to \(L\), and the absolute value is residue-normalized.

Fix a continuous complex character \(\omega\) and a Schwartz–Bruhat
test \(f\). There exist a finite list of \(y_j\in G(F)\) and positive real
numbers \(m_j\) with the following properties for all sufficiently small
perturbations off the root walls and all Borel sections on the two
inner quotients. Write \(h,x\) for their representatives in \(H,K\),
respectively. Put
\[
 W(x,y)=\omega(xy)\sum_L c_L(t) X.\mathrm{weight}(L,xy).
\]
If \(Z\le\ker\omega\), set
\[
 V(h,x,y)=\omega(h)f\bigl(y^{-1}
   (x^{-1}b h^{-1}u_0h x\,j(s))\theta(y)\bigr).
\]
Otherwise put \(V=0\). Each \(V(h,x,y_j)\) is integrable in the first
variable for every \(x\), and \(W(x,y_j)V(h,x,y_j)\) is integrable on the
product of the two inner quotients. The perturbation sum equals
\[
 d(t)D^{\tilde G}(j(s))^{1/2}
 \sum_j m_j \int_{H\backslash K}
 W(x,y_j)\left(\int_{Z\backslash H} V(h,x,y_j)\,dh\right)dx .
\]

The list and coefficients are independent of the perturbation and the
inner sections. This removes the outer integration from the limit
problem. It leaves the dependence on the perturbation inside the two
remaining integrals, in the weights and in the discriminant.
