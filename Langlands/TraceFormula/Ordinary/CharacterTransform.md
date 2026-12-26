# Finite sums for individual central tests

Fix an ordinary K-group system, a level and a radius \(t\). Assume
`FiniteProfiles t` on each component. `Level.characterTransform` is a
complex linear map on the central test space with values in finitely
supported functions on `D.Support t`. Its coordinate at a tagged class
\(\pi\) is the trace of the integrated lift on that class. The coefficient
\(a_{\mathrm{disc}}(\pi)\) enters when evaluating the distribution.

The component result `finite_character_support` uses
`TraceFamily.finite_visible` from `VisibleClasses`. Indeed finite profiles
imply finite-dimensional translate spaces for each norm-one test. Passing
to the prescribed central character restricts the set of visible classes.
For `finite_label_support`, expand the projected trace of each slice. If
it is nonzero, some class in that slice with the given central character
has nonzero coefficient and character value. Distinct slices are disjoint,
so these witnesses give an injection into a finite set. This argument
also applies to lifts without outside invariance.

Taking a finite union over components proves finiteness on the K-group.
Linearity follows from the integrated character identities in
`DiscreteLinear`. `characterTransform_lift` allows every lift projecting
to the same unit extension. Consequently `characterTransform_compare`
identifies the entire functions on the support when the adelic extensions
at two levels agree. `label_of_mem_support` uses the hyperspecial condition
and the projected test to give a unique outside label for each nonzero
coordinate.

Finally `sum_characterTransform` evaluates `discreteAt` by the finite sum
of the coordinates weighted by `aDisc`, and `sum_label_values` evaluates
it by the finite sum of nonzero projected label traces. Both equalities
use uniqueness of the sums in `DiscreteAt` and `LabelExpansion`. The
finite sets depend on the test.
