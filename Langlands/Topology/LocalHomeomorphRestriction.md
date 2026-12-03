# Restriction and extension along a local homeomorphism

For a local homeomorphism \(f:S\to T\), `post` composes a local
homeomorphism to \(S\) with \(f\). It preserves the precoverage by
joint surjectivity on the underlying point spaces. It also
preserves pullbacks of arrows with a common codomain, which are computed
in the underlying category of spaces. Hence it is continuous. A cover
of a composite local homeomorphism lifts by composing each covering
arrow with the structure map to \(S\). This gives cocontinuity.

`siteRestriction` is precomposition along `post` on the two sites of
local homeomorphisms. `restriction` transports it to ordinary sheaves
using the opens equivalences. The sheafification of the presheaf left
Kan extension along the opposite of `post` defines `extension`, left
adjoint to `siteRestriction`.

At \(U\to T\), every object of the Kan extension indexing category
factors through the identity on \(U\) equipped with a lift \(U\to S\).
That lift is uniquely determined by the object and any factorization.
The discrete category of lifts is therefore final. These Kan extension
colimits are coproducts in modules and preserve finite limits. The
proof follows the discrete-lift calculation in
`Langlands.Geometry.EtalePullbackAdjunction`. The local homeomorphism property of
a lift follows by cancellation. The Kan-extension evaluation isomorphism
adapts Mathlib's `lanEvaluationIsoColim` in `Mathlib.CategoryTheory.Functor.Flat`.
Exact sheafification then gives finite
limit preservation by `extension`. This proves that `siteRestriction`
and ordinary `restriction` preserve injective objects. Restriction also
preserves limits by the extension adjunction and colimits by the
adjunction with pushforward obtained from pullback of local
homeomorphisms.

The local-homeomorphism site convention and its relation to the opens
are the ones used by J. S. Milne, *Étale Cohomology* (1980), III §3,
after Lemma 3.14, printed p. 118 (PDF p. 132,
`milne-1980-etale-cohomology`).
