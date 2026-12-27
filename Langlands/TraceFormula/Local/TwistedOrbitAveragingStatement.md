# Twisted orbital finiteness from a relatively invariant measure

`TwistedOrbitAveragingStatement` gives a sufficient condition for ordinary
orbital finiteness in the analysis of the equisingular integral of Mœglin
and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, pp. 185–186. It is an internal extension of the averaging argument
in `Endoscopy.Tempered.OrbitConvergenceProof` to a twisted orbit and a
finite-index subgroup of the stabilizer.

Let $G$ act by right conjugation on a topological twisted space $Y$. Both
spaces are second countable locally compact Hausdorff with Borel measures.
Take $p\in Y$ and a closed subgroup $Z$ of finite index in the full
stabilizer of $p$. Use a two-sided Haar measure on $G$ and the subgroup and
quotient measures of an `OrbitMeasure` for $Z$. Suppose $Q$ is a closed
subgroup of $G$ satisfying the following two conditions.

* There is a nonzero measure $\sigma$ on $Y$, finite on compact sets and
  carried by the $Q$-orbit of $p$. Pushing it forward under conjugation by
  $q$ multiplies it by the modular character of $Q$ at $q$, as in
  `OrbitCovariance`.
* For each compact $S\subset Y$ there is a compact $K\subset G$ with
  $g\in QK$ whenever the conjugate of $p$ by $g$ lies in $S$.

Then the preimage of every compact $S$ under the orbit map on
$Z\backslash G$ has finite quotient measure. The compact set $K$ may depend
on $S$. In semisimple descent one can obtain it by first bounding the
semisimple conjugates and then taking compact representatives for a
parabolic quotient in the centralizer. The modular character condition
allows averaging with a function normalized on the $Q$-cosets. The finite
index accounts for the passage from the full stabilizer to $Z$.
