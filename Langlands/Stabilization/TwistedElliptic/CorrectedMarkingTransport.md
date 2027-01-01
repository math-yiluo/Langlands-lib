# Simultaneous transport into an endoscopic torus

`Corrected.toral_transport` starts with a rational resolution whose maximal
torus belongs geometrically to a preserved Borel pair. It finds a transporter
and an endoscopic torus. The translated point and the translated cochain lie in
that torus, which is exactly the transported image on geometric points. This
is the transport step in `CorrectedMarkingStatement`. It uses only the
preserved pair part of the fixed data.

First `translated_pair` transports the Borel pair by the inner twist followed
by conjugation by any $x$. Intertwining of the adjoint actions gives preservation,
and evaluation on geometric points identifies the image. Choose $x$ by
`quasiSplitTorusTransfer`, so that the cochain $a$ of the translated point $q$
takes values in this image $A$. The Galois discrepancy of the transport is
conjugation by $a_\sigma$, which gives Galois stability of $A$.

Conjugating a reference preserved pair at $1$ to this pair gives $y$ with
$y^{-1}q\theta^*(y)$ in the reference torus $U$ and $yUy^{-1}=A$.
The central factor $z_\sigma$ lies in $U$ and hence in $A$. Descent gives

$$q\sigma(q)^{-1}=\operatorname{Ad}(q\theta^*)(a_\sigma^{-1})
 a_\sigma z_\sigma^{-1}\in A.$$

[The discrepancy calculation](PreservedPairTransportProof.md) applies here
with $q\sigma(q)^{-1}\in A$. The lemma `PreservedPairTransport.discrepancy`
gives $nUn^{-1}=U$ and $n^{-1}\theta^*(n)\in U$ for $n=y^{-1}\sigma(y)$.
It requires only torus membership of the discrepancy, so the argument
also applies at singular points.

The fixed Weyl correction gives a twist-fixed $b$ with
$y^{-1}\sigma(y)\sigma(b)^{-1}b\in U$. The ambient frame construction
realizes $bUb^{-1}$ as an endoscopic torus. With $d=yb^{-1}$ the corrected
transporter $d^{-1}x$ puts the point in that torus. Its cochain is the
product of $d^{-1}a_\sigma d$ and $d^{-1}\sigma(d)$, both in the same
torus. Conjugation also transports the image equality.
