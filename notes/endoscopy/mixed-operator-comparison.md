# The mixed GL comparison at the selected occurrence

The sign in the same-type case of AGIKMS, Lemma 7.6.2, compares **two different positive factors**. At the identity the positive factor contains the whole hatted family. At the flip it omits one occurrence of the inducing GL block. Keeping this occurrence distinct from the mixed block determines the direction of the gamma quotient.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Theorem 1.9.1 (p. 28), Lemma 4.4.4 (pp. 89–91), Proposition 4.5.2 and Corollary 4.5.3 (pp. 94–97), and §7.6 (pp. 132–137). The Lean names below are in `Langlands.Endoscopy.CoTempered` unless indicated otherwise.

## Which parameters are in range?

Write $x$ for the smaller unhatted key and $y$ for its hatted dual. In `MixedKeys.Pair` the fields `group` and `smaller` give

$$
\deg y=\deg x<\deg(\text{original ambient key}).
$$

Hypothesis 4.4.2 in the paper requires the two character relations for the fixed parameter and its dual, and for all parameters on proper Levis. In the degree induction, `LocalSystem.PacketInput` in `Langlands.Endoscopy.Classification` supplies relations for tempered parameters at the original group and for **all** parameters at strictly smaller standard degree. In particular every key of degree at most $\deg x$ uses the second clause. The proof of `mixedSource` combines it with local independence to obtain `StarMixedFacts` on that interval, giving pairedness, independence, ECR2 and the distributional intertwining relation `ALIR`. The ECR1 and matching-test hypotheses for the GL scalar identification are explicit in `MixedSplitInput.FactorInput`.

For the hatted parameter $\widehat\psi'$ of §7.6, `MixedSplit.Family` uses a family $X$ indexed by `Fin (m + 1)`. The block $A=X_{k.\mathrm{castSucc}}$ has shape $\rho_1\boxtimes S_{d-1}\boxtimes S_2$ with $d=2x_{\rm exp}+1\ge 2$. Here $x_{\rm exp}$ is the exponent in §7.6. The last block $L$ is $\phi_{\rm GL}$. All blocks have the same parity $\varepsilon$ for the given conjugation and all except $A$ are tempered. The application `mixedMarkedSplit` takes common parity on the original blocks and the GL block, uses the hatted family and shape statements, and obtains positive dimensions. Thus both $X$ and $X_+=(X_{j.\mathrm{castSucc}})_{j:\mathrm{Fin}\,m}$ have the required shape and parity. The second still contains $A$, even if it contains no other block. The separate auxiliary row for the swapped base of $A$ uses parity $-\varepsilon$ by `shapeParity`.

## Where Theorem 1.9.1 enters

For either family let $H$ denote the Arthur row for the swapped blocks other than $A$ when there are any, $D$ the row for `diagonalA A`, $Q$ the row for `swapRep A`, and $B$ the row for the swapped base of $A$. The middle factor is

$$
\widehat I_0=B|\det|^{-1/2}\times B|\det|^{1/2}.
$$

With a nonempty complementary family the extension has middle $H\times\widehat I_0$ and submodule identified with $H\times D$. `mixedOperatorsAssembly` passes the same nonsplit extension from `MixedSignedStatement` to `MixedNormalizedStatement`, including the equation identifying the injection with `pairMap` applied to the map $D\to\widehat I_0$ after the submodule identification. `MixedMiddleStructureStatement` supplies the extension of $Q$ by $D$ on $\widehat I_0$ with that map. Exactness then identifies the large quotient with $H\times Q$ via `MixedOperators.exists_equiv_pairModel`. For a singleton the assembly uses `MixedNormalizedSingleStatement` directly on $\widehat I_0$.

The assembly takes the pinned twist `glTwist σ N hσ`, with $\sigma$ a continuous involution over the base field, trivial exactly when the quadratic lift is absent. The signed action induces $r$ times Arthur's action on the submodule and $\beta$ times Arthur's action on the quotient. Here $r$ is `MixedCross.sign` of the family, and $\beta$ comes from `MixedOperators.TerminalSign` for the source row and its swap. The normalized middle action induces Arthur's action on the quotient. `MixedOperators.assemble` puts these data on the same injection and projection.

In `MixedOperators.normalized_of_middle` the two applications of `MixedPairArthurStatement` concern $H\times Q$ and $H\times D$. Both have positive block degrees, Arthur actions on the two blocks intertwining the pinned twist, and an equivalence with an irreducible Arthur row. This is the two-block use of Theorem 1.9.1 at exponents $(0,0)$. The reducible middle term needs its own holomorphy input. `mixedNormalizedReduction` supplies naturality by `mixedPairNaturality` and retains as hypotheses the two-block identity, middle holomorphy and structure, renormalization and the singleton case.

The invariant Whittaker character `ψW` has a self-dual measure `ν` chosen in `MixedOperators.mixedNormalized_of_inputs`. The gamma factors use the given self-dual pair `ψ, μ`. `MixedPairRenormalizationStatement` relates these conventions. Write $a$ and $b$ for `MixedSign.normalizer` at `swapRep A` and `diagonalA A`, respectively. Both are **inverse** products. On a punctured neighborhood the naturality equation is $a(z)M(z)jv=b(z)jS(z)v$. Thus `mixedTransition` gives the extension value of $b/a$ as $r/\beta$ for nonzero quotient scalar $\beta$ and submodule scalar $r$. Its gamma numerator uses the swapped mixed block. The final `MixedCross.ratio` after comparing the two families has the diagonal block in the numerator.

## From GL scalars to a packet coefficient

There are two uses of matching tests.

1. For each positive factor, `MixedFactorSign.beta_eq_of_terminal` transports the terminal sign to the cut distribution. `SignedIdentity` on principal matching tests, the factor comparison and ECR1 at the target key identify the two scalars after cancellation on a matching pair with nonzero connected value. `FactorInput.ofOrdinary` obtains a terminal scalar from ordinary duality and still requires these transfer data.
2. For `T : MixedPairing.Comparison J y x`, `T.commute` supplies decompositions on the supported component into tests matching pure tensors. `mixedPairing` uses both factor comparisons, ECR2 and independence at $x$, with pairedness at both keys, to read off a coefficient at a multiplicity-one source label and its dual.

Choose $s=T.\mathrm{move}^{-1}(\mathrm{flipAll})$ as in `mixedMarkedSplit`. Write $\beta_X,\beta_+$ for the two terminal scalars and $r_L$ for `MixedCross.sign` on the singleton $L$. With negative factor scalars $1$ at zero and $r_L$ at $s$, `MixedSplitInput.beta_quotient` and the coefficient identity give

$$
\frac{\langle T.\mathrm{move}(s),\pi'\rangle_x}
     {\langle s,\widehat\pi'\rangle_y}
=\frac{T.\mathrm{beta}(0)}{T.\mathrm{beta}(s)}
=\frac{\beta_X}{\beta_+\,r_L}.
$$

`MixedSplitInput.normalizations` supplies the two operator inputs from `MixedOperatorsGLStatement` and the factor data. In `mixedSplit`, the head comparison provides the multiplicity-one occurrence at $y$. The inverse-duality hypothesis identifies its partner at $x$ with `N.matchOcc j`. Applying the mixed sign statement there and rewriting by the rank and head identities gives the extension value at the selected summand in `MixedSplitStatement`. This application is conditional on the operator, transfer and packet comparisons described above.
