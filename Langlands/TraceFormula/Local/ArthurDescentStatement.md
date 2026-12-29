# The three integrations in twisted Arthur descent

`ArthurDescentStatement` decomposes the perturbation sum of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2(2), pp. 185–186. The order of integration is that of
Arthur, *The local behaviour of weighted orbital integrals*, §6, p. 250,
after (6.1). Arthur uses the trivial character there. The character
factors below follow from multiplicativity in the twisted formula.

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
\(Z,H\). Borel sections exist for all three projections.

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

Eventually on that filter the following holds for every choice of Borel
sections, continuous complex character \(\omega\) and Schwartz–Bruhat
test \(f\). Denote the representatives of the three variables by
\(h,x,y\) in the displayed order. Put
\[
 W(x,y)=\omega(xy)\sum_L c_L(t) X.\mathrm{weight}(L,xy).
\]
If \(Z\le\ker\omega\), set
\[
 V(h,x,y)=\omega(h)f\bigl(y^{-1}
   (x^{-1}b h^{-1}u_0h x\,j(s))\theta(y)\bigr).
\]
Otherwise put \(V=0\). Then \(WV\) is integrable on the product, and
the sum equals
\[
 d(t)D^{\tilde G}(j(s))^{1/2}
 \int_{K\backslash G(F)}\int_{H\backslash K}
 W(x,y)\left(\int_{Z\backslash H} V(h,x,y)\,dh\right)dx\,dy .
\]

The measure identity in `ArthurTowerStatement` pulls the integral in
`ArthurIntegralStatement` back to the product. `ArthurCentralizersStatement`
removes \(h\) from each weight and factors the twisted conjugation.
Fubini and extraction of the constant \(W(x,y)\) give the displayed
formula. The integrability assertion concerns the product \(WV\).
The formula alone does not imply convergence as \(t\) approaches one.
