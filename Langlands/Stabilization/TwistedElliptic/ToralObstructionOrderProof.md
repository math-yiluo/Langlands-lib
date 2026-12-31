# Annihilating the toral obstruction by two products

`toralObstructionOrder` proves `ToralObstructionOrderStatement`. Write \(B\)
for the geometric torus, \(i\) for its inclusion, \(\theta_B\) for its
twist and \(r=d^{-1}q\theta^*(d)=i(w)\). The denominator is
\(H=i^{-1}(I_r)\vee C\), where \(C=i^{-1}(Z(J_r))\).
`toralObstruction` supplies a locally constant discrepancy cocycle and the
identification criterion. Injectivity of \(i\) identifies that cocycle with
the given \(u\).

## Product over the values of the cocycle

Local constancy and compactness give a finite image of cardinality \(n\).
The map \(x\mapsto u_\sigma\,\sigma(x)\) permutes the image since
it sends \(u_\tau\) to \(u_{\sigma\tau}\) and the corresponding map
for \(\sigma^{-1}\) is its inverse there. Multiplying over the image
therefore gives \(u_\sigma^n\sigma(b)=b\), with \(b\) the product
of the distinct cocycle values (`ToralObstruction.orbit_product`).

## Product over a twist period

The automorphism \(\operatorname{Int}(r)\theta^*\) fixes \(I_r\)
pointwise and acts on \(i(B)\) by \(\theta_B\). Thus \(\theta_B\)
preserves \(C\), using `specialCentre` to recognize the elements
of \(i(B)\) commuting with \(I_r\). Every twist-fixed torus element
belongs to \(i^{-1}(I_r)\) by `EndoscopicTorus.toral_stabilizer_mem_I`.

In `ToralObstruction.twist_relation`, the inclusion of
\[
 u_\sigma\,\sigma(w)w^{-1}\theta_B(u_\sigma)^{-1}
\]
conjugated by \(d\) equals \(\sigma(q)q^{-1}\). The latter belongs
to \(Z(J_q)\) by semi-specialness and hence commutes with \(I_q\).
`ToralObstruction.center_iff` puts the displayed expression in \(C\).

Induct on \(j\) with \(v_0=1\) and \(v_{j+1}=w\theta_B(v_j)\).
Multiplying the displayed relation by the twist of the inductive
relation gives
\[
 u_\sigma\,\sigma(v_j)v_j^{-1}\theta_B^j(u_\sigma)^{-1}\in C
\]
at every index. Multiply for \(0\le j<m\) and put
\(a=\prod_{j<m}v_j\). The product of the \(\theta_B^j(u_\sigma)\)
is twist-fixed by the period hypothesis, hence belongs to \(H\).
This proves \(u_\sigma^m\sigma(a)a^{-1}\in H\)
(`ToralObstruction.period_product`).

Finally, if \(km+\ell n=1\) by Bézout's identity, then \(t=a^kb^\ell\)
satisfies \(u_\sigma\sigma(t)t^{-1}\in H\) for every \(\sigma\).
The criterion in `toralObstruction` gives the identification.
