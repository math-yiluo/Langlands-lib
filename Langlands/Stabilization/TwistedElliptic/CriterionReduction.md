# Two cohomological steps in the Langlands criterion

Labesse, *Stable twisted trace formula, elliptic terms* (2004), Theorem
IV.2.2, pp. 514–515, relates triviality of an obstruction to the existence
of a rational twisted conjugate with a prescribed special prenorm.
This module states the two cohomological steps separately and proves
how they imply the criterion given two facts about centralizers.

## The transporter and its class

Let \(F\) be a number field and put \(B=\bar F\otimes_F\mathbb A_F\).
Use the twisted inner form `D` of a connected reductive group \(G\) with
twist \(\theta\), quasi-split chart \(G^*,\theta^*\), companion group
isomorphism \(\psi\), twisted-space map \(\varphi\), and cochain \(u\).
Fix a special point \(q\in G^*(\bar F)\), a model `M` of \(I_q\), a
resolution `R` of the inclusion, an enlargement `P` with inclusion \(j\),
and \(\delta\in G(\mathbb A_F)\).

`Enlargement.one_mem_obs_iff` unpacks the cokernel in IV.2. The condition
\(1\in\mathrm{obs}_\delta\) says precisely that there is a transporter
\(x\) with a factorization `A` representing `R.ambientToClasses z` for
some `z : R.AmbientH0`. Indeed, `obs` is the image of `Obs` under the
quotient map, and its kernel is the range of `R.ambientToClasses`.
This argument selects one class and makes no uniqueness assumption. The
domain of the homomorphism uses the **original** ambient torus complex
on adelic points, including when the stable centralizer is disconnected.

For \(x_0\in G^*(\bar F)\) and \(y\in G(\mathbb A_F)\), write
\[
 X(x_0,y)=j\bigl(\operatorname{diag}(x_0)\psi(\operatorname{ext}y)^{-1}\bigr),
 \qquad a_\sigma=x_0u_\sigma\sigma(x_0)^{-1}.
\]
The two statements use the same conditions on \(x_0,y\). The point
\(X(x_0,y)\) must be a transporter for \(\delta,q\) in the sense of
`Enlargement.IsTransporter`, and each \(a_\sigma\) must be a product
\(b_\sigma c_\sigma\) with \(b_\sigma\in Z(J_q)\) and \(c_\sigma\in I_q\)
on geometric points. The latter is a geometric condition, stronger in
form than the factorization in the definition of a transporter, which
allows the stable factor over \(B\).

## The two statements

- `TrivialObstructionTransporterStatement` starts with a transporter and
  a factorization representing an ambient image as above. It asks for
  \(x_0,y\) satisfying the two conditions. The new transporter need not
  equal the given one. This isolates the exactness argument of p. 515
  through the decomposition into a geometric factor and an adelic
  factor. Labesse uses the lifting of the discrepancy and then removes
  the remaining locally trivial class of the ambient group. Here the
  geometric factor is written in chart coordinates, and \(y\) is the
  inverse of the adelic factor in the paper. The centre of \(J_q\) is
  retained explicitly as in the discrepancy on p. 513.
- `GlobalPrenormObstructionStatement` starts with any \(x_0,y\) satisfying
  the two conditions. It asks for a factorization of this particular
  \(X(x_0,y)\) representing an ambient image. This is a formulation at
  the level of representatives of the argument on p. 514. For the
  geometric transporter the cochains can be taken over \(\bar F\), so
  projection to adelic classes kills them. The right translation by
  \(\psi(\operatorname{ext}y)^{-1}\) accounts for the ambient image.
  This last step uses the action of the adelic group on the relative
  class, as in the change of variables of §V.3, p. 526. The formulation
  leaves the ambient element \(z\) existential and does not require the
  translated class to be the identity before taking the cokernel.

These are derived statements. The module does not prove either
cohomological assertion.

## Proof of the reduction

`langlandsCriterion_of_transporters` uses both statements and, for every
quasi-semisimple \(q\), the inclusion \(I_q\le J_q\) and the fact that
each element of \(J_q\) centralizing \(I_q\) belongs to \(Z(J_q)\).
These are the geometric facts from §II.1 and Lemma II.2.1 used in
factoring the cochain of a special pair. The special point supplied by
`LocallyEverywhere` has a preserved pair, so the facts apply.

Starting from triviality, `one_mem_obs_iff` and the first statement
supply \(x_0,y\). By `diagonal_of_prenormTransporter` we have
\[
\operatorname{diag}(x_0)\varphi(y^{-1}\delta\theta(y))
 \theta^*(\operatorname{diag}(x_0))^{-1}=\operatorname{diag}(q).
\]
`hasGlobalPrenorm_of_geometric` applies the rationality argument of
`CriterionRational` to this equality. The condition on \(a_\sigma\)
gives the required special pair at \(q\).

Conversely, a global prenorm supplies \(p\in G(F)\), \(y\) with
\(y^{-1}\delta\theta(y)=p\) adelically, and a special pair at \(q\)
that is a prenorm of \(p\). `isTransporter_of_prenorm` constructs
\(x_0\) and verifies both conditions with that \(y\). The second
statement gives the desired factorization, and `one_mem_obs_iff` gives
\(1\in\mathrm{obs}_\delta\).
