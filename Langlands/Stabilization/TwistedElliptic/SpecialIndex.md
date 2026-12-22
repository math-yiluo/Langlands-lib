# The stabilizer of an admissible pair

Labesse, *Stable twisted trace formula* (2004), Proposition IV.3.5
(pp. 519–520), relates the coefficient of a point to that of a pair.
The first identity is used to regroup the character sum in V.3.2 (p. 527).

For `X : SpecialData D` at $q$, `X.Components` consists of geometric
cosets $I_q y$ admitting a representative with `D.Identifies q q y`.
Thus $y$ centralizes the twisted point, and for special cochains $a,b$
over it the descent test is
$$y b_\sigma \sigma(y)^{-1} a_\sigma^{-1}\in I_q.$$
This uses the equivalence of special pairs in III.3.5 and III.4.4.
With $a=b$ the test is fixedness of the coset for descent by
$a_\sigma\sigma(-)a_\sigma^{-1}$. The definition allows any two
special witnesses. `X.Fix κ` uses cosets with a representative also
carrying the character to itself. `X.Orbit κ` consists of all characters
on this same model giving equivalent pairs. Their orders are `index`,
`pairIndex` and `multiplicity`, respectively.

`SpecialIndexStatement` separates out the geometric assertions needed
for the count, for connected reductive ambient groups over number fields.
The component set is finite. Each element of $I_q$ transports the
class group by the identity. Each identification by $y$ induces a
bijection on components by $x\mapsto y^{-1}xy$. For a special prenorm
witness $w$ of $p$, the components of `StableIndex` map bijectively to
those of $q$ by $x\mapsto w\psi(x)w^{-1}$, where $\psi$ is the group
isomorphism of the inner twist. `index_eq` and `index_rational` take
cardinalities under these hypotheses.

Under `SpecialPairsStatement`, `carries_exists` transports a character
along an identification by pulling back along the inverse canonical
isomorphism. `carries_unique` uses uniqueness of that isomorphism and
its surjectivity. Under both statements, left multiplication by an
element of $I_q$ leaves the target character unchanged.

`ComponentCount.decompose` proves the counting lemma directly for
cosets and transport relations. For each reachable character $\nu$ choose
a transporter $r_\nu$ from $\kappa$ to $\nu$. The map
$(\nu,I_q x)\mapsto I_q x r_\nu$ from the product with the stabilizer
is injective since the coset determines $\nu$ and right translation
is invertible. For surjectivity take a transporter $y$ with target
$\nu$ and use $y r_\nu^{-1}$ in the stabilizer. `decomposition` applies
this lemma and `index_factor` takes cardinalities to obtain
$$\widetilde\iota_{G^*}(q)=
n(q,\kappa)\widetilde\iota_{G^*}(q,\kappa).$$
Finiteness of the component set and the identity coset give positivity
of the left side, hence of each factor. The comparison with endoscopic
centralizers in the second identity of IV.3.5 is separate.
