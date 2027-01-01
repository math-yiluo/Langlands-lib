# Which elliptic pairs extend to triples?

`AdmissibleTripleTransportStatement` isolates the stable identification needed
in the extension step for the triples of Labesse, *Stable twisted trace
formula* (2004), §IV.3.3. This is an internal criterion derived from the
Library's definitions of `AdmissiblePair.Carries`, `AdmissibleTriple`, the
transport theorem for endoscopic pairs and the auxiliary statements below.

`AdmissibleTriple.TransportInputs` collects the fields of
`AdmissibleTriple.Inputs` other than `torus`. These comprise the special pair
comparison (including transport on relative classes), the adelic coefficient
and geometric character statements, endoscopic roots, pre-torus, pre-character,
endoscopic space and restriction, connected enlargement and special measure.
The statement first identifies `AdmissibleTriple.Inputs` with the conjunction
of these hypotheses and `EllipticTorusIdentificationStatement`. The latter
asks for a stably identified elliptic toral representative in every elliptic
special class. The existing `Inputs.torus` contains this hypothesis.

For a twisted inner form over a number field with connected reductive source,
assume `TransportInputs` and let $P$ be an elliptic admissible pair.

* Given an elliptic torus $T$, a point $r$ in its image, and a transporter $y$
  identifying the base point of $P$ with $r$, there is a triple with torus
  $T$ and base point $r$. The very same $y$ carries $P$ to its pair,
  so character values agree under the canonical comparison of relative
  class groups.
* A triple with pair equivalent to $P$ exists if and only if
  `P.base.HasIdentifiedTorus`.
* Such an extension exists whenever the stable centralizer is commutative.

All three conclusions use only the auxiliary inputs listed above and the
specified hypotheses at $P$. In particular, a rational conorm obtained by
geometric transport alone gives no such character comparison.
