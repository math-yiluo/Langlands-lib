# Absolute convergence for the original global weights at a fixed radius

Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–49,
expresses the centrally projected contribution of an inducing Levi in (3.14)
using its global unnormalized weighted characters. Splitting and then
integrating over a complementary axis leads to (3.15). The following
reduction concerns a single ambient Levi and a fixed radius.

For a section family `A`, a parabolic factorization `T` and a local
normalization `Z`, `Z.ForwardModel T` collects the following data.

* A `CanonicalRay` for each spherical inducing label and intermediate Levi
  supplies the height model, a transverse direction and finite blocks for
  the forward operators.
* The Levi interval parametrizes the Levi spaces bijectively. The outside
  compact picture holds almost everywhere on each projected axis.
* `CompactModel` holds on the unrestricted spectrum and `CasimirAction`
  holds on the spherical labels.

Assume finite profiles at the given radius. For a level test, `integrable`
uses the height pairing and `CanonicalRay.integrable` for each full term,
including its discrete coefficient and outside factor. The split extension
changes the global weight alone. The local trace still pairs the original
normalized operator with the same test action. By `finite_level` only
finitely many spherical labels have nonzero action at any twist. All other
local traces vanish, giving `summable_full` for the integrals of the norms.

For the original global weight, `original_ae` uses equality on outside
fixed vectors to identify the trace with that for the split extension
almost everywhere. On spherical labels the latter is a finite sum of
integrable pieces. On ramified labels the outside compact picture forces
the action to vanish almost everywhere. This proves `original_integrable`.
Independently, restricting `finite_action` to the projected labels proves
`original_summable` for the integrals of the norms. Together the two results
give absolute convergence before passage to the local characters.

Finally `integral_sum` uses normalized relative measures and assumes that
integrating each local trace along the complementary axis gives the local
weighted character almost everywhere. It transfers the original sum to
the split extension and applies `IntertwiningData.integral_sum`. This
identity concerns the inner sum for a fixed inducing Levi. The construction
of the forward blocks, the fibre identity and the global trace formula
itself are separate inputs.
