# A special identification gives an inner comparison

Suppose \(y\) identifies the special points \(q,r\) in the sense of
`TwistedInnerForm.Identifies`, witnessed by special pairs with cochains
\(A_\sigma,B_\sigma\). Write \(e(g)=y^{-1}gy\). For stable models \(M,N\)
at the two points, `TwistedInnerForm.Identifies.innerComparison` proves
the conditions of `InnerComparison` for the inclusion of \(M\), the
point \(r\), and the geometric inner automorphism \(e\).

`StableModel.range_onPoints` identifies the geometric points of the
model with the prescribed subgroup \(I_q\), using base change on points.
In particular \(I_q\) is Galois stable. `StableModel.range_conj` uses
`PrenormTransport.I_conj` to see that \(e(I_q)=I_r\) on geometric
points. Both inclusions over the algebraic closure have smooth sources.
Thus these sources are reduced, and factorization in both directions
on algebraically closed points proves equality of subgroup functors.

On the ambient group the discrepancy between \(e(\sigma g)\) and
\(\sigma(e(g))\) is conjugation by \(y^{-1}\sigma(y)\). To get a
conjugator **in** \(I_r\) on the stable subgroup, put
\[
 u_\sigma=yB_\sigma\sigma(y)^{-1}A_\sigma^{-1}\in I_q .
\]
Specialness supplies \(a_\sigma\in I_q\) and \(b_\sigma\in I_r\)
acting by conjugation as \(A_\sigma\) and \(B_\sigma\) on their
respective subgroups. `LPair.Special.exists_lc_inner` chooses each
representative as a function of the cochain value, preserving local
constancy. For \(g\in I_q\) and \(v_\sigma=e(u_\sigma a_\sigma)\)
the defining formula for \(u_\sigma\) gives
\[
 b_\sigma\sigma(e(g))b_\sigma^{-1}
     = v_\sigma e(\sigma g)v_\sigma^{-1}.
\]
Consequently \(v_\sigma^{-1}b_\sigma\in I_r\) works. Local constancy
follows from that of the cochains and of the orbit map of \(y\).
The target is semi-special by specialness of the second witness.

`TwistedInnerForm.Identifies.symm` also exchanges the witnesses to
obtain the inverse identification. Its cochain discrepancy transports
back to \(u_\sigma^{-1}\) under conjugation by \(y\).
