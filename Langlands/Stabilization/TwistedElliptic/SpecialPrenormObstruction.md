# A necessary norm condition for special prenorms

The argument uses the common transporter of a prenorm and the inner action
of a special pair, in the sense of Labesse, *Stable twisted trace formula:
elliptic terms* (2004), III.3.3 and III.4.3. It gives a necessary condition
for the existence assertion in III.4.9. The norm calculation is a consequence
of these definitions.

Write $\psi$ for the geometric group isomorphism of the twisted inner form,
$u$ for its cochain and $S$ for the geometric stable subgroup at $p\theta$.
Suppose $\sigma^2=1$. For a transporter $x$, put $e=\operatorname{Int}(x)\psi$
and define $m$ in the original geometric group by

$$
e(m)=b=xu(\sigma)\sigma(x)^{-1}.
$$

In `norm_transport`, the Galois discrepancy formula from
`SpecialPrenormInner.geomIso_transport_smul` gives

$$
e(\sigma(m)m)=b\,\sigma(b)b^{-1}b
=xu(\sigma)\sigma(u(\sigma))x^{-1}.
$$

Canceling conjugation by $x$ identifies $\psi(\sigma(m)m)$ with the
cochain product $u(\sigma)\sigma(u(\sigma))$. This calculation needs only
$\sigma^2=1$ and the inner twisting data.

In `norm_mem`, take a special pair that is a prenorm of $p\theta$, with
point $q$ and transporter $x$. Then $e(S)=I_q$ by
`SpecialPrenormInner.mem_geomStable_iff_mem_I`. The inner action of $b$
on $I_q$ is induced by some $e(c)$ with $c\in S$. It follows that
$z=c^{-1}m$ centralizes $S$. In particular $z$ commutes with $c$, so

$$
\sigma(m)m=\sigma(c)\bigl(\sigma(z)z\bigr)c.
$$

Since $S$ is Galois invariant, this belongs to every subgroup $K$ containing
$S$ and all such products $\sigma(z)z$. This proves the norm condition.
`not_specialPrenormStatement` additionally shows how a violation at a
rational quasi-semisimple point would contradict `SpecialPrenormStatement`
by applying the existence conjunct to that point.
