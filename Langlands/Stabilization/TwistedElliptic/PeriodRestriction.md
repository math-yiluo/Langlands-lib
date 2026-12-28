# Rational character restriction to the kernel of the marked torus quotient

Let $S=\ker(v:T\to V)$ be `fixedPart`. The characters of $S$ include
the characters of its finite component group. Their descent from the
algebraic closure uses `galoisInvariantLattices` for the affine commutative
group scheme $S$.

`geometricRestriction_galois` computes the action on a restricted
character. Precomposing the integral form by a Galois element corresponds
to acting on the character by the inverse element, by the geometric
lattice pairing and functoriality of character pullback.
`geometricRestriction_invariant` therefore identifies invariance of the
restricted character with fixedness of the integral period class. For
each Galois element this follows by applying `geometricRestriction_zero`
to the difference of the two forms.

`MatrixPairing.restrictFixedForm` descends the geometric restriction of
a form in `characterForms` to a rational character of $S$. Its kernel is
exactly the integral pullbacks along $v$. For a twisted inner form with
connected reductive ambient group and the marked character extension
property, `restrictFixedForm_split` identifies the restriction of the
split form of an ambient character. Transport the character to the
quasi-split group by `innerEquiv` and restrict it along $S\to T\to G^*$.
This follows from compatibility of absolute characters with pullback
and the definition of the ambient pairing.

For elliptic endoscopy under these hypotheses, `restrictFixedForm_surjective`
lifts a rational character geometrically using `PeriodKernel`. Its
invariance and `mem_characterForms_iff_fixed` of `PeriodElliptic` show
that any such lift belongs to `characterForms`.

`formRestrictionOfEquiv` then gives the `FormRestriction` used in
`PeriodAssembly` at an elliptic point, assuming an additive equivalence
from the rational characters of $S$ to those of the stable centralizer
that respects restriction of ambient characters. The comparison of these
two character groups is a separate geometric input.
