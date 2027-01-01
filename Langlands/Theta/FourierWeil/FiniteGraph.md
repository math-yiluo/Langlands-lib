# Fourier equivalence of the graph models

This is a direct proof of the finite change of polarization in Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.8, Lemma A.8.6(2), p. 93. As in `FiniteRepresentation`, `MaslovIdentities` from Proposition A.2.5 is a parameter. The graph and relative extensions have coefficients in any commutative group \(A\) equipped with \(\chi:QW(k)\to A\) and \(\rho:A\to\mathbb T\) satisfying \(\rho\chi=\widetilde\gamma_\psi\).

The first three lemmas concern arbitrary finite-dimensional symplectic spaces over a field of characteristic different from two. Write \(c_{LM}(g)=\tau(L,M,gM,gL)\) for `comparisonIndex` and \(b_L\) for `graphComparison` as in Lemma A.8.6(1). The identity
\[
 c_{LM}(g)+c_{MN}(g)=c_{LN}(g)
\]
follows by changing the diagonal of the three quadrilaterals \((L,M,N,gN)\), \((L,M,gN,gM)\) and \((L,gN,gM,gL)\). The remaining triangles \((L,M,N)\) and \((gN,gM,gL)\) cancel by transport, cyclic symmetry and transposition. Apply this to \(L\oplus L,M\oplus M,\Gamma_1\) and the action on the second summand of the doubled space. The first summand contributes only triangles with repetitions. Thus \(b_L=c_{LM}+b_M\), giving
\[
 b_L(g)+\tau(M,L,gL)=b_M(g)+\tau(M,gM,gL).
\]

Over a finite field take the full finite induced model, counting measure and a nontrivial character. `jacobiGraphToRelative` changes the extension coordinates by \(b_L\) and fixes the normal Heisenberg group. Pullback gives `graphFourierWeil`. The module proves unitarity, restriction to the Heisenberg group and scalar action of \(A\) by \(\rho\).

To see independence of \(L\), move transport across the Fourier map in \(R_g^M F_{M,L}\). Both this product and \(F_{M,L}R_g^L\) reduce to \(F_{M,gL} A_g\) times a phase by `fourier_comp`. The displayed triangle identity equates the phases after the graph corrections. Heisenberg equivariance then gives `fourier_graphFourierWeil`. `graphFourierWeilEquiv` packages this intertwiner and its Fourier inverse as an equivalence of representations. This argument includes the plane over \(\mathbf F_3\) and requires no uniqueness of the coordinate change.
