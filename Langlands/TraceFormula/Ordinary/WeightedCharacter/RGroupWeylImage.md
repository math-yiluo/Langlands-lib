# Realizing stabilizer sums on normalized induction

`RGroup.WeylImageStatement` is an internal consequence of the packet Fourier formula
`RGroup.WeylPacketStatement` and smooth interpolation in `RGroup.WeylIsolationStatement`.
It uses the same semistandard data over a nonarchimedean local field as the packet formula.
The source compact subgroup and measures, modular normalization, comparison data,
Schwartz membership of packets, square integrability of the weight and tempered coefficient
bounds on the normalized inductions are hypotheses.

Fix a component $t$ and a representative $A$ of its unitary orbit. Write $E=I_P^G(A)$
for normalized induction and $e$ for `rationalSemistandardFourierTensorEquiv`, the
identification of the product-induced coefficient space with $E\otimes\widetilde E$.
For a coefficient vector $z$, let $S(z)$ be `stabilizerSum`, using a lift of each Weyl class.
This sums the comparison maps followed by inducing transport for those lifts fixing the
class of $A$. All other terms are zero.

The statement gives two realizations, allowing different Schwartz functions in the two formulas.

* The semistandard Fourier family of some $f$ takes value $S(z)$ at $(t,A)$.
* The Schwartz action of some $g$ on $E$ equals the endomorphism of $e(S(z))$ under
  `coefficientTensorToEnd`. The Fourier convention in `rationalSemistandardFourier_operator`
  gives $g(x)=d(A) f(x^{-1})$, where $d(A)$ is the inducing formal degree.

Only the value at the specified representative is prescribed. This result does not
identify individual comparison maps with conjugations by self-intertwiners of $E$.
