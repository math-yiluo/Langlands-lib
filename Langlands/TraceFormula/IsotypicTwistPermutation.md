# Isotypic components under a unitary twist

Let \(\pi\) be a unitary action of a group \(G\) on a complex Hilbert space \(H\), let \(\theta\) be an automorphism of \(G\), and let \(U\) be a linear isometric equivalence of \(H\) with
\[
U\,\pi(g) = \pi(\theta g)\,U \qquad (g\in G).
\]
The module shows that \(U\) permutes the isotypic components of a Hilbert-sum decomposition of \(\pi\) into irreducibles with finite multiplicities. It then computes the trace of \(XU\), for an operator \(X\) that preserves closed invariant subspaces, as a sum over the classes that this permutation fixes. It assumes no multiplicity one, unlike `HilbertSumTwistPermutation`, which permutes the irreducible summands themselves.

## Declarations

- `twistImage U P` is the image \(U(P)\) of a subspace, and `twistImageEquiv U P` is the restriction of \(U\) as a linear isometric equivalence \(P\simeq U(P)\).
- `twistImage_invariant` and `isIrreducibleInvariantSubspace_twistImage`: \(U\) carries invariant subspaces to invariant subspaces and irreducible invariant subspaces (in the sense of `IsIrreducibleInvariantSubspace`) to irreducible invariant subspaces.
- `unitarilyEquivalentSubspaces_twistImage`: if the actions on \(P\) and \(Q\) are unitarily equivalent, so are the actions on \(U(P)\) and \(U(Q)\).
- `unitaryIsotypicComponent π hA b` is, for a family \(A\) of irreducible invariant subspaces and a unitary equivalence class \(b\) of its members, the supremum of the members of class \(b\). This is the component \(C(b)\) of `UnitaryIsotypicHilbertSum`. `equivalentIrreducibles π P` is the set of all irreducible invariant subspaces of \(H\) unitarily equivalent to \(P\).
- `exists_unitaryIsotypicComponent_twist`: suppose \(H\) is the Hilbert sum of the members of \(A\), and each member is unitarily equivalent to only finitely many members. Then there is a map \(\tau\) on the classes with \(U(C(b)) = C(\tau b)\) for every class \(b\).
- `hasSum_unitaryIsotypic_twistedTrace`: in the same setting, let \(X\) be a bounded operator that preserves every closed invariant subspace and suppose \(XU\) is trace class. Then the components are closed, they form a Hilbert sum, and for a map \(\tau\) as above
\[
\operatorname{tr}(XU) = \sum_{b\,:\,\tau b = b} \operatorname{tr}\bigl(XU|_{C(b)}\bigr),
\]
where \(XU|_{C(b)}\) is the compression `summandCompression` to \(C(b)\). The sum converges as a `HasSum`.

## Proof

Invariance and irreducibility of \(U(P)\) follow from the covariance relation: a closed invariant subspace \(Q\le U(P)\) pulls back to the closed invariant subspace \(U^{-1}(Q)\le P\), which is \(0\) or \(P\). An equivalence \(e\colon P\simeq Q\) becomes \(U\circ e\circ U^{-1}\colon U(P)\simeq U(Q)\), and \(U^{-1}\pi(g)=\pi(\theta^{-1}g)\,U^{-1}\) gives its equivariance.

For the permutation, choose a representative \(P\in A\) of each class \(b\). The Hilbert-sum clause of `unitarySchurHilbertSum` gives a member \(R\in A\) unitarily equivalent to the irreducible subspace \(U(P)\); put \(\tau b\) equal to the class of \(R\). The last clause of `unitaryIsotypicHilbertSum` identifies \(C(b)\) with the supremum of all irreducible invariant subspaces of \(H\) equivalent to \(P\), and \(C(\tau b)\) with that for \(R\). The image of a supremum is the supremum of the images. Each image \(U(Q)\) of an irreducible \(Q\) equivalent to \(P\) is irreducible and equivalent to \(U(P)\), hence to \(R\); this gives \(U(C(b))\le C(\tau b)\). Conversely, an irreducible \(Q'\) equivalent to \(R\) is equivalent to \(U(P)\). Applying the same transport to \(U^{-1}\), which satisfies the covariance relation for \(\theta^{-1}\), shows that \(U^{-1}(Q')\) is irreducible and equivalent to \(P\). So \(Q'=U(U^{-1}(Q'))\le U(C(b))\).

For the trace, `unitaryIsotypicHilbertSum` also gives that the components are closed, invariant and form a Hilbert sum. The operator \(XU\) maps \(C(b)\) into \(C(\tau b)\), because \(U(C(b))=C(\tau b)\) and \(X\) preserves the closed invariant subspace \(C(\tau b)\). The last clause of the Hilbert-sum trace theorem `hilbertSumTrace` then gives the sum over the classes fixed by \(\tau\).

## Source

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), registered as `clozel-1991-selfdual-galois`. There \(F_c\) is a CM field with maximal totally real subfield \(F\), \(U\) is the unitary group over \(F\), and \(D^\times\) is its base change to \(F_c\). In §4.3, printed p. 122, \(R\) is the representation of \(U(\mathbb A_c)=\tilde U(\mathbb A)\), where \(\tilde U=\operatorname{Res}_{F_c/F}D^\times\), on \(L^2(U(F_c)\backslash U(\mathbb A_c))\), and \(I_\theta\) is the operator given by the generator \(\theta\) of \(\operatorname{Gal}(F_c/F)\). Then (4.6) writes \(\operatorname{trace}(R(\varphi)I_\theta)\) as a sum of \(\operatorname{trace}(\pi(\varphi)I_\theta)\) over the representations \(\pi\) of \(\tilde U(\mathbb A)\) fixed by \(\theta\). The untwisted quotient \(L^2(U(F)\backslash U(\mathbb A))\) of the unitary group belongs to Proposition 4.11 and is not the space of (4.6). In §4.4, (4.18), printed p. 129, the same trace is the sum of \(\operatorname{trace}(\eta(\varphi)I_\theta)\) over the \(\theta\)-fixed \(\eta\) occurring in \(R\). On p. 130, after the spherical factorization (4.19), Clozel forms the operator \(I_{\theta,S}\) by projecting \(I_\theta\) onto \(\eta^{K^S}\simeq\eta_S\); there the strong multiplicity one theorem for \(D^\times\) (§3.1) makes the unramified Hecke characters occurring in (4.18) distinct.

This module abstracts the spectral step of (4.6) and (4.18) to a unitary action with finite multiplicities. It groups each \(\eta\) with its multiplicity into one isotypic component and compresses the full twisted operator \(XU\) to each fixed component. It uses no strong multiplicity one and no projection to spherical vectors: \(K^S\) does not occur in its hypotheses or conclusions. It does not construct the decomposition of an automorphic \(L^2\) space; the module `QuotientTwistIsometry` constructs the operator \(I_\theta\) on a quotient \(L^2\) space and proves its covariance.
