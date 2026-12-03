# Checking definitional equality with functors abstracted

An equality of composites of maps between derived complexes can have two definitionally equal
presentations. Checking conversion through `Functor.obj`, `Functor.map` and `NatTrans.app`
can unfold the constructions of the derived functors. `castWithOpaque` expresses the two
presentations as types of an auxiliary implication in which selected constants are parameters.
The implication is checked by the kernel and specialized to the original constants.
`applyWithOpaque` uses the same abstraction when checking the application of a proof.

Before abstracting, both functions replace every local definition (`let` variable) in the
proof and in the target by its value, with assigned metavariables instantiated. The free
variables that remain, together with their types, become further parameters of the auxiliary
theorem. Comparing a local definition with its value underneath projections of the derived
functors would otherwise force the kernel to unfold those projections. For the same reason,
the result is ascribed to the target with local definitions replaced. It is then
definitionally equal to the original goal by unfolding the local definitions alone. A proof
or target with unassigned metavariables is rejected, since the local contexts of those
metavariables would not be abstracted.

The auxiliary theorem is created with `mkAuxTheorem` with `zetaDelta := true`. No local
definitions remain to be abstracted, so the elaborator's own type check of the closure is
skipped. The kernel still checks the auxiliary theorem when it is added to the environment.

The selected constants are given as a list, and each one becomes a parameter whose type is
the type of the constant with the earlier selected constants replaced by their parameters.
So a constant whose stated type mentions another selected constant must come after it in the
list. A constant whose stated type mentions a selected constant must itself be selected, or be
unfolded before the call; otherwise the auxiliary theorem does not typecheck. A selected
constant also cannot be unfolded during the check. Definitions needed to identify the two
presentations, such as functor composition or an abbreviation in the statement of a selected
constant, therefore stay unselected.

`inlineLocalDefinitions` is the replacement of local definitions on its own. Applied to a
finished proof term, it removes the comparisons between local definitions and their values
from the kernel's check of the whole proof.
