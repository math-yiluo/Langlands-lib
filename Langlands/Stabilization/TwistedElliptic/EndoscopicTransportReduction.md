# Reduction of the transport of the pre-endoscopic complex to its inputs

`EndoscopicTransportStatement` (module `EndoscopicTransport`) asks, for good
pre-endoscopic indices, for a canonical topological isomorphism of the
degree-zero classes of the abelianized pre-endoscopic complexes attached to every
geometric comparison, compatible with inverses and composites, and equal to the
identity for the endoscopic Weyl group (Labesse, *Stable twisted trace formula:
elliptic terms* (2004), §IV.3, p. 517). This module states six inputs and
proves the statement from them and the fact that every endoscopic Weyl element
relates its index to itself (`endoscopicTransport_of_related`). All indices below are assumed good
(`PreIndex.Good`) and all comparisons related (`PreIndex.Related`).

## The inputs

- `LiftStatement`: every comparison has a lift (`PreIndex.Lift`) to the maximal
  torus, the pre-endoscopic torus, the simply connected torus and the quotient
  `V`.
- `CorrectionStatement`: every lift has a correction (`PreIndex.Lift.Correction`),
  that is, its Galois discrepancy on the maximal torus splits into a part through
  the pre-endoscopic torus, trivial on the fixed centre, and a part through `V`.
- `InducedStatement`: a lift and a correction induce a cochain transport
  (`CoeffComplex.Transport`) of the complexes of adelic classes, given on
  representatives as in `PreIndex.Lift.Induces`.
- `CompositionStatement`: if two lifts with corrections induce `φ` and `φ'`,
  then the composite lift `Lift.trans` (module `EndoscopicLift`) with some
  correction induces the composite transport `φ.comp φ'` (module
  `TransportCalculus`).
- `WeylTrivialStatement`: for an endoscopic Weyl element, every transport induced
  by a lift and a correction is the identity on degree-zero classes. This is the
  statement that the endoscopic Weyl group acts trivially on the abelianized
  complex, including independence of the correction.
- `ContinuityStatement`: induced transports are continuous for the topologies
  `EndoscopicTorus.preTopology` coinduced by the edge maps.

Conversely, `inputs_of_endoscopicTransport` shows that
`EndoscopicTransportStatement` implies every input except
`CompositionStatement`, which is a compatibility of the constructions on
representatives: the lifts, corrections and transports are part of
`PreIndex.Canonical`, the Weyl input is the clause for the endoscopic Weyl group,
and an induced transport agrees with the continuous isomorphism `C`.

`endoscopicTransport_of_inputs` obtains the extra hypothesis on Weyl elements
from `EndoscopicWeylStatement` and `EndoscopicSpaceStatement` via
`PreIndex.related_of_mem_weyl` in `EndoscopicWeylRelated`. The proof of
`endoscopicTransport_of_related` uses this hypothesis only in the Weyl clause.

## The proof

`PreIndex.onH0_roundTrip` is the main step. Let `A` lift `w` from `I` to `J`
and `A'` lift `v` from `J` back to `I`, with `w.trans v` in `I.Weyl`, and let
`φ` and `ψ` be transports induced by them with corrections. By the composition
input, `A.trans A'` with some correction induces `φ.comp ψ`; by the Weyl input
its map on classes is the identity; by `onH0_comp` this map is
`ψ.onH0 ∘ φ.onH0`. The input is applied to `w.trans v` itself, an element of
`I.Weyl` equal to the identity in the cases used, so no transport of lifts along
equalities of comparisons is needed (`self_trans_symm_mem`).

For the endoscopic Weyl group, the hypothesis `hR` gives the comparison, the
Weyl input gives the identity directly, and the existence inputs give the lifts,
corrections and transports demanded by `PreIndex.Canonical`.

For a comparison `w`, choose a lift `A`, a correction and a transport `φ`, and the
same for the inverse lift `A.symm` with transport `ψ`. The round trip applied to
`A, A.symm` and to `A.symm, A` shows that `φ.onH0` and `ψ.onH0` are inverse
bijections; by the continuity input they define a topological isomorphism `C`.
For any other lift `A₁` with any correction and induced transport `φ₁`, the round
trip applied to `A₁, A.symm` gives `ψ.onH0 ∘ φ₁.onH0 = id`, hence
`φ₁.onH0 = φ.onH0 = C`.

Compatibility with inverses: given `C` canonical for `w` with a transport `φ`
inducing `C`, and any transport `φ'` induced by a lift of `w.symm`, the round
trip gives `φ'.onH0 ∘ C = id`, so `φ'.onH0 = C⁻¹`.

Compatibility with composites: given `C` for `w` from `I` to `J` and `D` for `v`
from `J` to `K`, let `φ''` be induced by any lift `A''` of `w.trans v`. Take
transports `ψ` and `ψ'` induced by the inverse lifts of the lifts defining `C`
and `D`. The composite lift `(A.symm.trans A'').trans A'.symm` of `J` with itself
has comparison equal to the identity; the composition input, applied twice, and
the Weyl input give `ψ'.onH0 ∘ φ''.onH0 ∘ ψ.onH0 = id`. With `ψ.onH0 ∘ C = id`
and `D ∘ ψ'.onH0 = id` this gives `φ''.onH0 = D ∘ C`. The comparison statements
use `Related.symm` and `Related.trans` of `EndoscopicLift`.
