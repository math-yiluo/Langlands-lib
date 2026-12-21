# The first stabilization of the twisted elliptic trace

`PrestabilizationStatement` is Labesse (2004), Theorem V.2.1,
pp. 524–525. In the chart of a quasi-semisimple rational origin with
the split regularity of §V.1 it asks for
\[
 T_e(f,\omega)=\tau(L)
 \sum_{p\in\Sigma^L_e}\frac{1}{\widetilde\iota_G(p)}
   \sum_{\substack{\kappa\in\mathfrak K(I_p,G;F)\\[\kappa]=\omega}}
     O_p^\kappa(f^0).
\]
The left side is `EllipticMeasures.ellipticTrace`, the expansion of
Proposition V.1.2 over rational classes. The character is circle-valued
and trivial on rational points. This formulation uses that expansion
directly. The interpretation by a kernel on the quotient by the full
positive split centre would also require triviality on that centre.

`StableMeasures` assigns a torus resolution and a normalized homogeneous
measure to every elliptic point. `characterSum` uses the corresponding
global character fibre and the average over the fixed positive split
centre. `characterBlock` divides this sum by the stable component index.
The statement requires existence of the stable measure data, positivity
of the coefficient, summability of each inner series and summability of
the resulting stable summands.

`ambientTau` is the covolume specified by the ambient Tamagawa measure.
`twistedTau` is \(J(L)\tau(G)/d(L)\), where `index` uses the degree-one
cokernel at one elliptic point. If there are no elliptic points it uses
one, which leaves the empty sum unchanged.

## Reduction to the single-class formula

`prestabilization_of_poisson` proves a conditional reduction to six
statements. Its hypotheses are explicit, and the target above has none
of them as additional assumptions.

1. `HomogeneousMeasureStatement` gives the homogeneous measures. Their
   normalization supplies resolutions by choice in `exists_of_measures`.
2. `EllipticIndexStatement` identifies each degree-one order with
   `index` and makes it positive by finiteness and nonemptiness.
   `ambient_covolume` and `ambient_pos` read off the ambient measure
   normalization, so `twistedTau_pos` follows from positivity of the
   Jacobian.
3. `EllipticClassesStatement` gives the map from the kernels to the
   chosen rational classes. `RationalBlocksStatement` regroups the
   rational expansion along this map, including the stable denominator.
4. `block_eq` applies `OrbitalPoissonStatement` to each class. The
   rational reciprocity and uniqueness in `OrbitalSignStatement`
   remove the signs by `signedTerm_eq`. Each rational block is then
   \(\tau(G)/d(L)\) times its character block.
5. The inner summability comes from the same Poisson identity.
   Cancellation of the nonzero common scalar proves outer summability.
   Taking the scalar out of the sum and multiplying by the Jacobian
   gives the displayed coefficient.
