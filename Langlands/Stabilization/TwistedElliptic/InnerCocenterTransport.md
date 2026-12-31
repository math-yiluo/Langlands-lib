# Transport through an inner form

Let $G$ have a quasi-split inner form $H$ over a field $F$ with a specified
local isomorphism $e:H\to G$ on the finite Galois cover in
`QuasiSplitInnerForm`. The discrepancy of the local identifications is
given by the action of the adjoint group of $H$. Given any homomorphism
$q:G\to C$ to a commutative group scheme, `InnerCocenterTransport` records
a homomorphism $r:H\to C$ agreeing with $q\circ e$ on every point of the
cover. In particular this construction applies to cocenter projections.

`nonempty_innerCocenterTransport` proves existence by fpqc descent. For two
cover points on a test scheme, pull back the adjoint quotient along the
discrepancy point. Over this refinement the discrepancy acts by actual
conjugation. Its image under the local isomorphism followed by $q$ cancels
by commutativity. The refinement is an effective epimorphism, so the two
maps already agree on the original test. `LocalGroupHom.descend` then gives
$r$. `InnerCocenterTransport.baseChange_eq` expresses compatibility as an
equality of group homomorphisms after extension of scalars.

In the other direction, `InnerCocenterTransport.exists_compatible` takes a
central morphism $z:Z\to H$ and produces $f:Z\to G$ with
$q\circ f=r\circ z$. The local maps $e\circ z$ agree since the adjoint
action fixes the full scheme-theoretic centre by
`IsAdjointQuotient.innerAction_act_of_mem_center`. Descend them and check
the equality of composites after pulling each test back to the cover.
This construction uses the discrepancy in the adjoint group directly and
requires no global lift of its cocycle to $H$.
