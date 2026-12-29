# From individual lifts to a torus cocycle

`WeylLift.twist_of_lifts` starts with lifts $n_\sigma$ of the Weyl actions
$r_\sigma$ determined by $r_\sigma(\sigma w(a))=w(\sigma a)$. The inverse
image description of the maximal torus $C$ shows that each lift normalizes
its geometric points, and hence acts by a geometric automorphism $d_\sigma$
of $C$.

Two lifts of the same action differ by an element mapping into the full
torus of $S$, by `weylProperties`. Their difference therefore belongs to
$C$ and acts trivially on it. Conjugating the carrying equations by Galois
and using the formula for $r_\sigma$ shows that $n_\sigma\sigma(n_\tau)$
and $n_{\sigma\tau}$ lift the same action. This gives the cocycle identity
for the $d_\sigma$. On any subgroup where $w$ is equivariant, one can
compare the lift with the identity. Thus the automorphisms are trivial on
an open subgroup by `open_equivariant`.

Finally `exists_twist` realizes the twisted torus. Composing its point
formula with the inclusion of $C$ gives the asserted conjugation law in
the lifting group.
