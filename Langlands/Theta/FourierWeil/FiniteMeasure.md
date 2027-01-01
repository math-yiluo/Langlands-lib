# Haar normalization on a finite space

Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.8, pp. 91–92, formula (A.8.1), Lemma A.8.1 and Theorems A.8.2–3 give the normalization and measure laws. This module treats the discrete finite case, using the model and sign of `Langlands.Theta.FourierWeil.Finite`. The field has characteristic different from two and the form is alternating. For unitarity and composition the field is finite and the additive character is nontrivial.

`invariant_eq_count` identifies any finite invariant measure on a finite discrete group with counting measure scaled by its mass at zero. `finite_dual_mass` evaluates the Library's `pairingDualMeasure` for a perfect bicharacter of finite discrete groups. For point mass \(d\) on the first group and \(n\) elements of the second, Fourier inversion of the indicator of zero at zero gives \(d n d^*=1\). Here the indicator is Schwartz–Bruhat because the topology is discrete and the space is finite. The lemma takes perfectness of the bicharacter as a hypothesis.

Write \(a,b\) for the point masses on \(V/L,V/M\), \(v,y\) for the masses on \(V,L\cap M\), and \(c,d\) for those on the two Lagrangian quotients by the intersection. With \(n=|M/(L\cap M)|\) the two decompositions give \(yca=v=ydb\). `density_cancel` squares the positive quantities to prove
\[
 d\sqrt{(1/(nd))/c}=\sqrt{a/b}/\sqrt n.
\]
`measuredFourier_integral` identifies the integral with this numerical density and mass \(d\) with `measuredFourier`, defined as the counting operator times \(\sqrt{a/b}\). The expression depends only on \(a,b\), and `measuredFourier_rescale` proves the scaling law. `measuredPair_integral` computes the pairing by integration over any section. `fourier_integrable` covers every vector of the finite model for any finite measure on the integration quotient.

`fourier_intertwiner` compares the counting version directly with `HeisenbergGroup.lagrangianIntertwiner`. The integrand uses the positive half of the alternating form on the integration variable and the argument in that order. `transport_leftActionMap` and `rotation_inducedOperator` give the corresponding comparison with `Theta.leftActionMap` and `Theta.inducedOperator` at counting measure, with the same reciprocal square root of the quotient cardinality. These identifications follow from the quotient sum formula and integration against counting measure.

The scalar in `measuredFourier` commutes with the Heisenberg operators, cancels against the reverse normalization, and contributes \(a/b\) to the pairing at the target. This proves intertwining, inversion and unitarity. For composition the two square roots combine to give exactly the normalization between the outer models, leaving the same Maslov character as in the counting case.
