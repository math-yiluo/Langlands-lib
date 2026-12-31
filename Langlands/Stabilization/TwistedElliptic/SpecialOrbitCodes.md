# Components comparing two special pairs

The construction adapts the equivalence relation on $L$-pairs in
Labesse, *Stable twisted trace formula, elliptic terms* (2004), III.3.5,
to comparisons with an arbitrary fixed special pair. It is used in the
proof of `SpecialOrbitReductionStatement`.

## The component function

Fix a pair $A$ at $q$. Each `Entry A Ω` supplies a special pair $B$ at
$r$, a geometric $y$ carrying $q$ to $r$ under twisted conjugation, and
the data of an adelic transporter at some $\delta\in\Omega$. Put

$$
d(\sigma)=y B.a(\sigma)\sigma(y)^{-1} A.a(\sigma)^{-1}.
$$

The two descent identities have the same central factor. Cancelling it
shows that conjugation by $A.a(\sigma)\sigma(y)$ and by $yB.a(\sigma)$
has the same result on $q$. Thus $d(\sigma)$ fixes $q$. Both cochains
have the same central defect as $D.u$. Their values at the identity are
$D.u(1)$, which is central. Cancelling the common defect gives

$$
d(1)=1,\qquad
d(\sigma\tau)=d(\sigma)A.a(\sigma)\sigma(d(\tau))A.a(\sigma)^{-1}.
$$

`Entry.code` records the right coset $I_qd(\sigma)$ in the full
stabilizer. The finite index theorem in `SpecialIndexReductionProof`
gives a finite target. Equality of two such cosets means that the second
representative times the inverse of the first belongs to $I_q$.
The cochains and the action on $y$ are locally constant, so the component
function is locally constant.

A stable model makes $I_q$ Galois invariant. For special $A$, each
$A.a(\sigma)$ acts on $I_q$ by an inner automorphism of $I_q$. Moreover,
$d(\sigma)$ normalizes $I_q$. The displayed formula therefore implies that
left multiplication preserves equality of component values. If two entries
with conjugators $y$ and $y'$ have equal functions, `Entry.stable` uses
$y^{-1}y'$ as the transporter between the two special pairs. Conjugating
the coset equality by $y^{-1}$ gives precisely their equivalence condition.

## Counting functions

For any function $f$ on a group whose equalities are preserved by left
multiplication, `fibre` is the subgroup $U$ given by $f(a)=f(1)$.
Indeed $f(a)=f(b)$ if and only if $a^{-1}b\in U$. Hence $f$ factors
through an injection from the left coset space $\Gamma/U$ into its target.
For finite target this bounds the index. For each possible $U$ there are
only finitely many functions on this finite coset space with the given
finite target. `finite_functions` takes the union over the realized
subgroups, assuming these form a finite set.
