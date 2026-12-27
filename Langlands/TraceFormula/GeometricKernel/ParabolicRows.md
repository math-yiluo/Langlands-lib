# The rational parabolic as a union of radical translates

Let $P=MN$ be a standard parabolic preserved by the based action. The
bijection `leviEquiv` sends a rational Levi section to its principal
image. Together with `latticeEquiv`, this lets `exists_parabolicRows`
identify $M(F)\times N(F)$ with the rational parabolic in the adelic
group by $(m,n)\mapsto nm$. The multiplication in `kernelStructure`
is in the opposite order, so the proof inverts the inputs and the output.

For a coarse class $o$, `mem_class_radical_mul` proves $nm\in o$ if and
only if $m\in o$. The automorphism $u\mapsto m\theta(u)m^{-1}$ preserves
the rational lattice in both directions. Taking the inverse image of
$n$ expresses $nm$ as $m\theta(u)$, where `classStability` applies.

Consequently `tsum_parabolicRows` rewrites an absolutely convergent
complex sum over $P(F)\cap o$ as a sum over $m\in M(F)\cap o$ of the
sums of $f(nm)$ over $N(F)$. The restriction is implemented by indicators,
and only summability after restriction is assumed. This is the discrete
reindexing used to split the two sides of the geometric kernel comparison
in Labesse–Waldspurger, arXiv:1204.2888, source `1204.2888.tex`, lemma
`intsurjnil`, into individual Levi rows.
