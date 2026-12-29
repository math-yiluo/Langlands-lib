# The marked torus in the comparison of admissible triples

`AdmissibleTriple.markedTorus` proves the six clauses of
[`AdmissibleTriple.MarkedTorusStatement`](AdmissibleTripleInputs.md).
They supply the geometry of the endoscopic group used in the comparison of
admissible triples. In the proof of Proposition IV.3.4, Labesse chooses a
conjugator $y$ of marked tori and relates the Weyl action of
$y\sigma(y)^{-1}$ to membership in $I_\gamma$. The six clauses isolate
properties of the torus and the stable centralizer used in this argument.

Let $A$ be an elliptic endoscopic datum over a number field $F$. Write
$H$ for `A.M.group`, $i$ for `A.M.incl` on geometric points and $I_p$ for
`A.stableGroup p`. The marking is a maximal torus by `A.H.maximal`.

1. A point $n$ centralizing all $i(a)$ acts by the identity on the marked
   torus. Hence `exists_incl_of_acts_one` writes $n=i(b)$ for some $b$,
   which witnesses membership in the range of $i$.
2. The torus is connected and commutative, so it lies in the identity
   component of the centralizer of each $i(c)$. The inclusion
   $i(a)\in I_{i(c)}$ is `incl_mem_stableGroup` applied to $a,c$ in that order.
3. For arbitrary $p$, `EllipticEndoscopy.commute_of_mem_stableGroup` uses
   `mem_stableGroup_iff` to read $h\in I_p$ on rational points of
   $H_{\bar F}$ via $e=$ `(geomEquiv A.M.group).symm`. The rational inclusion
   in [`stableCentralizer`](StableCentralizerProof.md) puts $e(h)$ in the full
   centralizer for the identity twist. The conjugation equation is therefore
   $e(h)^{-1}e(p)e(h)=e(p)$. Multiplying on the left by $e(h)$ and using
   injectivity of $e$ gives $hp=ph$.
4. [`smul_mem_stableGroup`](StableGroupGalois.md) carries $h\in I_p$ to
   $\sigma(h)\in I_{\sigma(p)}$. This uses Galois transport of the centre
   and of the neutral component of the full centralizer.
5. A central point $z$ has trivial inner automorphism. Thus $zp$ and $p$
   induce the same inner automorphism and
   [`stableGroup_central_mul`](StableGroupTransport.md) gives $I_{zp}=I_p$.
6. Suppose $m i(a)m^{-1}=i(c)$. Both the marked torus and its conjugate
   by $m$ are maximal tori of the identity component of the centralizer
   of $i(c)$. Conjugacy there gives a correction $h\in I_{i(c)}$ on the
   left of $m$. The lemma `torus_normalize` provides this $h$ and an
   automorphism $r$ of the torus points. Its conclusion `A.H.Acts (h * m) r`
   means precisely $(hm)i(b)(hm)^{-1}=i(r(b))$ for every $b$.

The torus lemmas in steps 1, 2 and 6 are proved in
[`StableGroupTorus`](StableGroupTorus.md).

The source for the comparison is J.-P. Labesse, *Stable twisted trace formula:
elliptic terms* (2004), proof of Proposition IV.3.4, p. 519
(`labesse-2004-stable-twisted-elliptic-terms`, SHA-256
`e129df3620e371648920cf948198ee0afdf1dcb806edac2c51be28359f15668f`).
