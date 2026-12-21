# Transport of stabilizer measures at a special point

In Labesse, *Stable twisted trace formula*, §V.3, p. 526, the stabilizer
of an adelic endpoint need only be defined over the adeles. Labesse uses
its local inner identifications with the stable centralizer of the special
point to transport the Tamagawa normalization. This module specifies
the transport using the connected enlargement of §IV.2, pp. 513–514, and
the local density convention of Labesse, *Nombres de Tamagawa des groupes
réductifs quasi-connexes*, §1.2, pp. 409–410.

Write \(I_1^*\subset G_1^*\) for the enlarged pair. `Enlargement.Inner`
is a connected reductive group \(B\) with a geometric isomorphism
\(\psi_1:B\to G_1^*\) whose descent uses the given cochain \(u\).
For an admissible \(x\), `Inner.stabilizer` is the subgroup of
\(B(\mathbb A_F)\) defined by
\[
 x\psi_1(g)x^{-1}\in I_1^*(\overline F\otimes_F\mathbb A_F).
\]
`mem_stabilizer` gives this test directly.

## Relative Haar normalization

`Inner.IsTransport` compares a two-sided Haar measure \(m\) on this
subgroup with the connected Tamagawa measure \(di\) of \(I_1^*\).
It requires a finite set of places \(s\) and the following data.

* Away from \(s\), the map \(\mathrm{Int}(yx)\psi_1\) with a geometric
  adelic \(y\) in \(I_1^*\) must give a homeomorphism \(e\) onto the
  corresponding part of \(I_1^*(\mathbb A_F)\).
* Choose closed matrix embeddings of \(B\) and \(G_1^*\) intertwined
  over the algebraic closure via \(\psi_1\). At each \(v\in s\), choose
  charts at the identity of the two one-place subgroups, with the same
  parameter dimension. Write \(U_v(r),V_v(r)\) for the images of balls
  of radius \(r\), and \(a_v\) for the ratio of their trace densities
  from `AdelicTransport`. The Gram determinants must be nonzero.
  `LocalRatio.pos` proves positivity by division of positive densities.
* For every compact identity neighborhood \(C\) away from \(s\), require
  \[
    \lim_{r\downarrow 0}
    \frac{m(C\prod_{v\in s} U_v(r))}
         {di(e(C)\prod_{v\in s} V_v(r))}
    =\prod_{v\in s}a_v.
  \]
  The definition requires such neighborhoods to exist. The products use
  any one enumeration of the distinct places, whose factors commute.

This test compares the scales of invariant forms. The trace form is
preserved by geometric conjugation, and taking the square root of the
absolute Gram determinant gives the Jacobian of a basis change. The
local Artin factors are the same for inner forms. Thus the formula uses
only the ratio at the exceptional places, with no extra global scale.

`SpecialTransportStatement` asks for existence of the ambient inner
model and, in every such model, closedness of each stabilizer and existence
and uniqueness of its measure under this test. It includes stabilizers
at points with no rational representative.
