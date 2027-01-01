# Graph coordinates for a genuine finite Weil representation

This comparison follows from the pushout in Fintzen–Kaletha, arXiv:2611.31396v1, Lemma A.8.6(2) and Definition A.8.7, pp. 93–94. It makes the intermediate coefficients explicit for comparing the representations. Work over a finite field with two invertible, a nontrivial additive character \(\psi\) and a finite symplectic space. The input `MaslovIdentities` is the assertion of Proposition A.2.5.

`WeilFactor hψ` bundles a factorization \(QW(k)\xrightarrow{\chi} A\xrightarrow{\theta}\mu_8\) of \(\widetilde\gamma_\psi\) through an abelian group. `WeilFactor.full` supplies the identity factorization on the Witt group. The construction works with any specified quotient factorization as well. `Cover`, `center`, `proj`, `jacobiRep` and `weil` abbreviate the quotient group, the central inclusion, the projection, the semidirect product representation and its restriction from `FinitePushout`.

The inverse of `mapEquivPushout` identifies the pushout with the extension for the composite cocycle. Since \(\theta\chi=\widetilde\gamma_\psi\), the identity on coordinate pairs gives an isomorphism onto the extension for the eighth-root character of the graph cocycle. Their composite `coords` takes the central inclusion to \(z\mapsto(z,1)\) and the projection to the second coordinate. For a pair \((z,g)\), `weil_apply` gives the operator
\[
 z\,\widetilde\gamma_\psi(b_L(g))\,R_g.
\]
`jacobiRep_apply` also includes the Heisenberg action on the left of \(R_g\). Both formulas follow by evaluating `graphFourierWeil_apply`. Finally `change` passes between any two choices of intermediate coefficients using the same coordinates. This preserves the center and projection, and `weil_change` identifies the two actions by the formula above.
