# Factoring the adjusted discrepancy at the original representative

`toralIdentificationCriterion` proves `ToralIdentificationCriterionStatement`.
Write \(q=X.\mathrm{point}\), \(B=Y.\mathrm{incl.range}\),
\(y=dt\) and \(r=d^{-1}q\theta(d)\).

First `discrepancy` extracts innerness from a special identification by
\(y\). For its two special cochains \(A,B'\), fix \(\sigma\) and set
\[
  v=yB'_\sigma\sigma(y)^{-1}A_\sigma^{-1}\in I_q .
\]
The identity
\(\sigma(y)y^{-1}=A_\sigma^{-1}v^{-1}(yB'_\sigma y^{-1})\)
gives an inner action on \(I_q\). Indeed the first cochain acts by an
inner automorphism there. The second does so after transport by \(y\)
using `PrenormTransport.I_conj`. The group lemmas `move` and `compose`
transport and compose the witnesses, including the inverse action.

Conjugating this discrepancy by \(d^{-1}\) gives
\(x=d^{-1}\sigma(d)\sigma(t)t^{-1}\). This lies in \(B\), by the
hypothesis on \(d\) and Galois invariance of the torus. The same `move`
lemma compares innerness on \(I_q\) with innerness of \(x\) on \(I_r\).

The lemma `factor` uses \(B\subseteq J_r\). If \(x\) acts like
\(c\in I_r\), then \(c^{-1}x\) commutes with \(I_r\). It therefore belongs
to \(B\) by `mem_range_of_centralizes_I`, hence also to \(Z(J_r)\)
by `specialCentre`. This puts \(c\) in \(B\) as well. Conversely the
central factor acts trivially on \(I_r\), so the action is inner.

Finally `translated_mem` puts \(y^{-1}q\theta(y)=t^{-1}r\theta(t)\)
in \(B\) using compatibility of the torus inclusion with the twist.
For the reverse implication `specialToralTransport` now applies with
the inner actions transported back to \(I_q\).
