# Weyl sums for packets of individual smooth sections

`WeylPacketStatement` expresses [Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d’après Harish-Chandra*](https://doi.org/10.1017/S1474748003000082), Proposition VII.2.1, printed p. 317 (PDF p. 83), in the Library’s semistandard spectral family. The statement concerns a connected reductive group over a nonarchimedean local field. It uses a maximal split torus, a generic cocharacter and an Iwasawa compact open $K$ satisfying both the special vertex and source compact hypotheses. The matrix representation is a closed immersion.

Each semistandard index uses a split component of the Levi, with finite-index valuation image, the source quotient Haar measure, and compact picture at $K$. The quotient measurability, normality and measure invariance assumptions are those of the rational Fourier family and the source orbit measures. The data include `WeylSectionComparisonData`, packet data at $K$, component Schwartz membership, the square-integrable weight condition for the rational $\Xi$ and matrix height, modular normalization, and tempered coefficients for normalized induction of the square-integrable data.

Fix one index $t=(P,\mathcal O)$, with $P=MU$, and a coherent smooth section $v$ there. Choose compact lifts $n_w$ of all the classes $w$ in `WeylClasses C t`, the relative Weyl classes from $M$ to itself. For each $w$, `packetSummand` is the normalized comparison `C.smoothComparison` of $v$ at $n_w$, extended by zero off its target orbit. `packetSection` adds these sections at each target orbit $\mathcal O'$ of $M$. In particular, it keeps all contributions from distinct classes carrying $\mathcal O$ to the same $\mathcal O'$.

At $(P,\mathcal O')$ the Fourier family of `schwartzPacket` for $v$ equals

$$
\gamma(G\mid M)c(G\mid M)^2
\sum_{w\mathcal O=\mathcal O'} {}^\circ c_{P\mid P}(w) v.
$$

This is an equality of sections on actual inducing representatives. Evaluating at $\omega'\in\mathcal O'$ reads the summand on $w^{-1}\omega'$ by the comparison law and coherence. The scalar is `sourceWeylScale`. The section $v$ can be chosen independently of the other components of the spectral family. This permits prescribing individual values when studying the endomorphisms of an induced representation.
