# Character restriction and the height weight on the full orbit

For a rational point \(d\) write \(B\) for its twisted centralizer in the
adeles and \(C\) for the twisted centralizer in the norm-one group. Let
\(U\) denote the fixed positive split centre. Given a homomorphism
\(\omega\) on the adeles trivial on \(U\), `character_fullCentralizer_iff`
identifies triviality on \(B\) with triviality on \(C\). The forward
implication is restriction, and the converse follows by multiplying the
two factors in `fullCentralizerProduct`.

For regular \(d\) and commutative target, `character_flagHeightKernel_iff`
then gives the same test on the kernel of flag heights. For circle-valued
characters the inner weight is zero or equals the character-free weight
according as the restriction to \(B\) is nontrivial or trivial. For
continuous characters trivial on the rational subgroup and the whole
positive split centre, `integrated_regular_eq_zero_of_fullCentralizer`
gives vanishing of the entire integrated polynomial in the nontrivial
case by `integrated_regular_eq_zero_of_centralizer`.

The character-free weight is left \(C\)-invariant. Multiplying its argument
by \(a\in C\) on the left translates the height density on the right by
\(a\), by `heightDensity_mk`. Right invariance of the compatible quotient
measure preserves its integral. Thus `FlagMeasures.fullHeightWeight`
defines a function on the actual adelic orbit \(B\backslash G(\mathbb A_F)\)
using `fullOrbitProduct`. At the class of \(zx\), with \(z\) in the
positive split centre and \(x\) norm one, its value is exactly the
character-free height weight at \(x\).
