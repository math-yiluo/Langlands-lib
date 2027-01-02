# Field automorphisms and the adelic Whittaker coefficient

Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, §§3.1–3.2, pp. 42 and 45–47, uses the standard splitting and the Whittaker normalization of the conjugate-dual twist. The comparison in §5.4, p. 116, after (5.4.8), requires the analogue of Arthur, *The Endoscopic Classification of Representations* (2013), Lemma 4.2.3, pp. 177–179. `WhittakerGaloisStatement` gives the field automorphism part of the global change of variables for a trace character. It works for any extension of number fields $F/K$ in the same universe.

For $s\in\operatorname{Aut}_K(F)$, let $\widehat s$ be `AdelicFunctoriality.adeleEquiv` on $\mathbb A_F$. The adelic trace satisfies
$$
 \operatorname{Tr}_{F/K}(\widehat s a)=\operatorname{Tr}_{F/K}(a).
$$
If $\psi$ is a complex additive character of $\mathbb A_K$ trivial on $K$, then $\chi=\psi\circ\operatorname{Tr}_{F/K}$ is trivial on $F$. Let $\sigma$ be `WhittakerGalois.action`, given by applying $\widehat s$ entrywise to an adelic matrix of size $r+1$. Then `WhittakerExtension.Compatible` holds for $\chi,\sigma$. In particular the pullback preserves left rational invariance. For any left rationally invariant function $f$ and any adelic point $g$,
$$
 W_{f\circ\sigma,\chi}(g)=W_{f,\chi}(\sigma g).
$$
Here $W$ is `whittaker`, using the sum of the first superdiagonal entries and the total integral convention. No convergence or nonvanishing is asserted. For the quadratic extension take $s$ to be the nonidentity automorphism. This supplies the extra field action in the comparison of extensions with the pinned twist.
