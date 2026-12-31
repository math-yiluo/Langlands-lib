# Choosing a torus in a quasi-split group

`QuasiSplitTorusChoiceStatement` restricts `TorusChoiceStatement` to
quasi-split simply connected groups $G$ over number fields $F$. Given two
finite Galois subextensions $L,D$ of an algebraic closure, it asks for a
maximal torus $T$ and a finite Galois splitting field $E$ containing both
subextensions. Its cocharacter lattice over $E$ must satisfy
`LocalLatticeConditions` for $F,L,E$. The argument is an internal step in the
torus approach to the discrepancy in Labesse, *Stable twisted trace formula,
elliptic terms* (2004), IV.2.2, pp. 513–515.

`Adelic.quasiSplitTorusChoice_of_archimedean` proves this assertion assuming
`ArchimedeanTorusStatement`. The latter asks for a maximal torus satisfying
`Adelic.ArchimedeanNorm` in any quasi-split simply connected group over an
infinite completion of a number field.

## Proof

Choose one prime $w(v)$ of $L$ over each finite prime $v$ of $F$. Form the
finite set of $v$ where $w(v)$ has ramification index different from one,
and include one auxiliary finite prime. At each prime of this set the group
remains quasi-split and simply connected. Following the local argument of
`Langlands.GroupScheme.Rational.NumberFieldAnisotropicMaximalTorusProof`,
apply `localEllipticTorus`. The derived group is the whole group by
semisimple perfectness and its simply connected covering is an isomorphism.
The resulting maximal torus has zero rational cocharacters by injectivity
of base change to the algebraic closure and vanishing of the invariants there.

Choose the tori at infinity by hypothesis. `simultaneousTorusApproximation`
realizes the prescribed local isomorphism classes by a single maximal torus
$T/F$. Take the compositum of a finite Galois splitting field inside the
chosen closure with $L$ and $D$. Choose primes of this field above the
$w(v)$ and places above each infinite place. The comparison theorems
`Adelic.finite_cocharacters` and `Adelic.infinite_cocharacters` transfer the
local conclusions to this splitting field. The finite set used for
approximation depends on $L$ and the auxiliary prime, so no ramification
restriction on the splitting field is needed.
