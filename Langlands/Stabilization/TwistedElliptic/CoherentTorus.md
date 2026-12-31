# One Hasse pairing per torus

Fix a number field \(F\). `HasseCharacters.torus` chooses a pointed
character bijection for each \(F\)-torus. `torus_natural` shows that
these choices are compatible with every torus morphism. The choice
has a further finite realization property. Given a finite family of tori
and a finite Galois subfield \(D\) of the algebraic closure,
`torus_realization` finds a finite Galois extension of \(F\) containing
\(D\) that splits the family and realizes **all** the chosen pairings
by `Splitting.pairing` at that level.

The proof is a compactness argument applied to the common splitting field
construction in `SplitAdjoint`. The set of possible pointed bijections
for one torus is finite. Indeed, the dual localization kernel is finite,
and `torusHasseCharacters` identifies the Hasse kernel with its finite
character group. A pointed bijection is determined by its underlying
function between these finite sets.

Take a single ultrafilter refining the filter of upper tails on the
finite Galois subfields. Each torus splits at every level containing
one of its splitting fields. Thus on a set in the ultrafilter its
finite-level pairing is defined. Finiteness and
`Ultrafilter.eventually_exists_iff` yield a pairing that occurs on a
set in this ultrafilter. Intersecting finitely many such sets and an
upper tail proves the realization property. For a morphism, intersect
the two sets for source and target and use `Splitting.atLevel_adjoint`
at one common level.

This provides a simultaneous choice. The proof gives no uniqueness or
independence from the ultrafilter.
