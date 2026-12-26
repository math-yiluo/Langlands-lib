# The finer decomposition at a pair of labels

`FinerStatement` is the inference of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.8.2, pp. 1243–1244, from the trace identity of X.8.1. The statement uses `E.TraceIdentity P`, one of the conclusions of `SpectralStabilizationStatement`, and the spectral inputs `E.Inputs N` for the existence of matching tests. Here \(V\) denotes the finite places in the level. `places V` adds all the infinite places.

Fix the infinitesimal character \(\nu\), the outside character \(c^V\), and a sharp character \(\xi\) extending \(\omega\) and unramified off the level. On tests with the outside unit, `PairTransfer.translate` evaluates the discrete model at parameter zero on a conjugated test and multiplies the value by \(\xi(x)\). The element \(x\) of the displayed sharp group acts by its extension by the identity. At a large level the statement asserts that this product depends only on the class in `HV`. On the kernel, the unmultiplied trace transforms by \(\xi(x)^{-1}\). This gives invariance for the integral diagonal and the inverse \(\omega\) action for images of \(G\), by the restrictions in `SharpQuotientStatement` and `SharpGlobalStatement`.

With \(P=G_\sharp(F_V)\), \(I=\operatorname{im}G(F_V)\) and \(B=G_\sharp(F)K_\sharp^V\), the formula printed on p. 1244 reads \(H=P/I(B\cap I)=P/I\). The further quotient `HV` is \(P/I(B\cap P)\), which can have smaller order, as explained in `SharpQuotient`. The theorem supplies lifts for both quotients and matching tests. For any such choices `printed` gives the formula with the printed \(H\), and `projected` gives the same formula with `HV` in its place.
\[
 \frac{1}{|H|}\sum_{h\in H}\xi(s(h))
     \operatorname{tr}\pi_{\mathrm{disc},\nu}(c^V)(s(h)f)
 = \sum_{j\in E(V),\ \omega_{\sharp,j}=\xi} i(\tilde G,j)
     \sum_{(\nu',c'{}^V)\mapsto(\nu,c^V)}
       \operatorname{tr}\pi^{j}_{\nu',\mathrm{st}}(c'{}^V)(g_j).
\]
`stableValue` groups the traces of the stable source parts by the two transfer relations of `DiscreteSource.MapsTo`. `selected` tests equality of homomorphisms on the entire adelic sharp group. Each mean uses its own group order, even for nontrivial \(\omega\).

`PairTransfer` specifies analytic inputs to this inference. Conjugation must be represented on tests with the outside unit and agree on invariant classes with the given adelic action. The action by each displayed element must be continuous and the classes of these tests lie in the closure of the span of pure tensors. Each grouped stable trace must be represented by a continuous linear form agreeing on matching tests, with the local transfer factorization `EndoscopicCharacter.FactorsThrough` and the associated global sharp character from the sharp transfer data. The character law for the translated stable trace and the projection formula are conclusions of the calculation. The module does not construct these analytic realizations.
