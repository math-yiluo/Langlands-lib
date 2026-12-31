# Changing conventions on a fixed family

Labesse (2004), Proposition V.1.2, pp. 523–524, includes a factor $J(L)$ in the rational expansion. The coefficient in V.4, pp. 528–529, is

$$a(E)=\frac{J(L)\tau(G)}{\lambda(E)c(L,H)d(L)\tau(H)}.$$

Compare Kottwitz–Shelstad (1999), Lemma 6.4.B and §7.4, pp. 114–115, and Mœglin–Waldspurger (2016), vol. 2, VI.5.1 p. 693 and VI.6.2 p. 706. `WeightedFamily` isolates the conversion of these coefficients from the question of which stable terms account for the rational trace.

At each index the family gives an elliptic endoscopy, its measures, a matrix datum on the common twisted L-group and a global model. The group is required to be a reductive model. `ComparisonWitness` in `IndexComparison` records the arithmetic and geometric data used at each index. In particular it requires the restriction diagram. It can be constructed using `MatrixPairing.comparisonWitness` in `MatrixComparison`. The constructor `NormMark.weightedFamily` uses a single auxiliary rational resolution and compatible marked embeddings. The arithmetic tests at each level give transport of automorphisms. `connectedWitness` uses the restriction indices of `FamilyDiagram`, the localization orders in `ArithmeticExpansion` and the connected reductive comparison in `ConnectedExpansion`.

`coefficients` applies the Tamagawa, split measure and elliptic index theorems to give

$$J(L)=j(\tilde G)>0,\qquad a(E)=\iota_{\rm KS}=J(L)i(\tilde G,G').$$

It also gives the normalized equality and the criterion $J(L)=1$ for equality of the two raw coefficients. For any fixed values $s_i$ the Labesse and KS terms coincide, and each Labesse term is $J(L)$ times its MW counterpart. `hasSum_iff` scales the convergent series in both directions. `summable_iff` compares convergence even when the total has not been identified. `moving_haar_iff` uses the actual Haar ratio on the moving quotient from `MovingHaar.ratio_eq`, which is $J(L)^{-1}$. The split-central ratio $c(L,H)$ remains in the original coefficient.

For a rationally trivial character, a test and a rational representative system, `trace_iff` obtains rational summability from `rationalExpansion`. It then gives an equivalence between the raw sum at the trace and the two normalized sums, with the MW sum evaluated at the rational series without its Jacobian. All three sums use the same $s_i$. The equivalence requires neither a universal stabilization formula nor special prenorm existence. In particular the earlier `of_matching` implications requiring `EllipticStabilizationStatement` give no application in universe zero by `ellipticStabilizationCounterexample`.

An index can occur over a repeated endoscopy. An application to a full expansion must still justify coverage and multiplicities, the construction and convergence of each stable value, and the equality of the raw sum with the trace. The conversion proves none of these by itself.
