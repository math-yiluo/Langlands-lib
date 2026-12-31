# Twisted elliptic stabilization with rational sources for missing parameters

`CorrectedEllipticStabilizationStatement` proposes a modification of Labesse,
*Stable twisted trace formula: elliptic terms* (2004), V.4.2. It asserts a
full comparison for each fixed matching family. This file states the new
conjecture and proves some formal properties of the interface. A proof of
the comparison would require new geometric and analytic arguments.

## Which rational classes are missing?

In `Corrected`, fix a frame $J$ of the quasi-split chart $L$. For an
ordinary prenorm $X$ let $s(X)$ be `MW.parameter mwAssociation J X`.
`Covered J X` means that $s(X)$ is attained by the special pair chosen at
the base point of **some elliptic admissible triple** for this inner form.
Neither a character restriction nor a test function enters this decision.
`MW.parameter_eq` tests equality by equivalence of pairs. By
`mwPrenormRealization` all ordinary prenorms of an elliptic rational point
give the same parameter, and on rational stable classes the parameter map
is injective. This uses the ordinary-prenorm part of the MW comparison.
There is no assumption of surjectivity onto the entire parameter space.

All original conorm classes remain. The additional classes come from
rational elliptic points whose parameter fails `Covered`. The rational
point and its actual stable centralizer stay in the orbital integral,
including at singular points. The parameter selects a part of the sum.
It does not trivialize a twist or identify two rational resolutions.

## The endpoint and the rational character

Labesse III.2.1–2, p. 499, allows a central defect $\partial u=\xi$ and
$\partial z=\xi^{1-\theta^*}$. His III.3.1–6, pp. 500–502, motivates using
one $x$ for the point $q=x\varphi(p)x^{-1}$ and for
$a_\sigma=xu_\sigma\sigma(x)^{-1}$. In `Marking` the equations `point`
and `cochain` give exactly `LPair.IsPrenorm`. In particular $a$ has the
original defect. The transported Galois action on the centralizer uses
$\operatorname{Int}(a_\sigma)\sigma$. On a marked torus, `ambient` gives
transport by the same $x$ and the torus isomorphism is over $F$. The
requirement $a_\sigma\in T$ agrees with the torus construction in the proof
of III.3.4. The descent equation $\sigma(q)=z_\sigma a_\sigma^{-1}q a_\sigma$
(in the twisted space) passes to the coinvariants of $T$. This motivates
requiring both `Represents` and `Rational`, the latter using the central
twist on the conorm. Neither requires the action on the full stable
centralizer to be inner relative to its untwisted model.

The distinction matters in III.4.1–6, pp. 503–505. The specialness
condition in III.4.3 imposes an inner action on the stable group.
In III.4.6, case (2c), the appeal on p. 505 to III.3.1 for
$\operatorname{Ad}(y_1^{-1}\sigma(y_1))=\operatorname{Ad}(n_\sigma)$
requires a **prescribed adjoint coboundary**. Realizing the torus in
III.3.1 controls the action on that torus and leaves a torus factor in a
normalizer lift. The stronger equality would kill the adjoint twist since
$a_\sigma=n_\sigma\zeta'_\sigma$ with central $\zeta'_\sigma$. In the
rational degree-four example this would trivialize the change from
$\mathrm{SU}(2,2)$ to $\mathrm{SU}(3,1)$, already impossible over the reals
by real rank. The obstruction in `PairExpansionUnitaryGeometricProof`
excludes even a different special pair anywhere on the geometric orbit
of $1$. Equality of parameters would give geometric conjugacy by
`MW.parameter_eq` and `LPair.Equivalent`. Thus the identity must use the
additional part. Altering links between special endpoints alone cannot
supply its orbital integral.

The $\mathrm U(3,3)$ test in `UnitaryTorusObstruction` addresses a different
step. Geometric transport to a torus and rationality of its conorm do not
by themselves give `TwistedInnerForm.Identifies` with the original special
rational structure. In a noncommutative stable group a change in cochain
can act nontrivially by conjugation. Any use of unrestricted stable
identification, beyond cases where commutativity removes that ambiguity,
needs its own proof. This formulation makes no blanket use of the
containment assertion in `EndoscopicPairStatement`. Even a parameter with
a special point goes to the additional part if it has no compatible
elliptic triple. A matrix obstruction alone does not settle that parameter
test. To deduce failure for group schemes one must realize the groups,
twists, actions and points, derive the matrix hypotheses from the proposed
identification and supply the ellipticity, resolution, enlargement and
normalized measure hypotheses for the special data.

For a resolution $R$ of the stable centralizer at $p$, `Marking.inclusion`
uses the rational maps on the complexes of tori from IV.1. As in
`EndoscopicTorus.Alignment.inclusion`, the leftmost source term is
trivial. The maps on $T_{\rm sc}$ and $V$ commute with the differential
by the two squares through $T$. Passing to degree zero for adelic classes
therefore gives `toRational`. A `Lift` requires the pullback of the actual
continuous relative character $\kappa$ to equal the endoscopic character
on every class. Both the rational bracket and the endoscopic bracket must
give $\omega$. The source integral is `Kappa.orbital` for $p,R,\kappa$,
with its orbital sign, abelianization and the normalized $N.dx(p)$. No
measure is transported from a putative special model.

## Indexing and the equality

Labesse IV.3.3–6, pp. 519–520, starts from special admissible pairs and
uses the action of endoscopic automorphisms and component indices to count
stable conorms. Here `IsEndoscopicSystem` still selects one representative
per equivalence class with the prescribed bracket. The **new assertions**
`Indexing.realize`, `separate`, `unique` and `orbits` require the following.

* Every rational elliptic point has an adapted resolution and marking.
  For that resolution every matching character has a marked extension
  and a link to a stable class in the chosen system. The marking may be
  chosen again for the character. This includes existence of a marking
  even if there are no matching characters.
* At any class linked to a lift, membership in the old `Relevant` set is
  equivalent to coverage of the lift's parameter. Two lifts linked there
  have the same parameter.
* Every rational point linked from an uncovered parameter in a representative
  has orbital data. The definition of `Extra` tests at the chosen class
  representative and uses a subtype of `Classes`, so many markings or
  links to one class still give only one summand. `Indexing.disjoint`
  proves disjointness from the old set by `separate`.

These requirements concern geometry, with no trace equality in the
indices. They are conclusions for **every** frame and system. The
statement quantifies over number fields and connected reductive groups,
with a twisted inner form, a quasi-semisimple origin and `SplitRegular`.
It follows V.1, pp. 521–522, in imposing triviality of the continuous
circle character both on $G(F)$ and on the positive split centre $A_G$.
`TrivialOnRational` alone in `EllipticStabilizationStatement` supplies only
the first. The separate subgroup $A_L$ fixed by the twist governs the
average. The conjecture supplies the automorphism assertion, measures on
both sides, rational representatives, frames and endoscopic systems.
`Indexing.extend` chooses additional orbital data over any given old
measures.

V.4.1, p. 528, asks for existence of a transfer tested at special
conorms. As in `OrbitalAverage`, this comparison is conditional on fixed
functions. `Matched` requires test functions satisfying the old tests and,
for every uncovered lift and every linked rational target with orbital
data, equality with its rational $\kappa$ integral. It tests all
corresponding translates $t,n(t)$ of those same functions. `Averaged`
is a conclusion. With $dz_H=c\,n_*dz_L$ it gives the ratio $c$ multiplying
the orbital integral of the source average. The ratios and coefficients
and the component divisors on both sets of classes must be positive.

Writing $C_B$ for `ConormClasses` and $C'_B$ for `Extra`, the proposed
stable value and V.4.2 comparison (p. 529) are

$$
 S_B=\tau(H_B)\left(\sum_{z\in C_B}\frac{O_z^1(g_{B,0})}{\widetilde\iota_B(z)}
 +\sum_{z\in C'_B}\frac{O_z^1(g_{B,0})}{\widetilde\iota_B(z)}\right),
 \qquad
 T_e(f,\omega)=\sum_B\frac{\tau(L)}{\lambda(B)c_B\tau(H_B)} S_B.
$$

`Comparison` includes summability over all rational conjugacy classes,
over each of the two inner sets and over the weighted outer family.
`M.ellipticTrace` retains the Jacobian and the full V.1.2 terms.
`M.twistedTau N` is the Jacobian times the ambient Tamagawa number
divided by `N.index`. Keeping the V.4.2 coefficient is motivated by the
same ratio cancellation and orbit counting. Extending IV.3.4–6 to these
lifts, including the stabilizer counts, is a substantial proof obligation.
Neither separation nor equality of MW parameters proves those counts.

A possible route starts with the stable elliptic expansion V.2.1,
pp. 524–525. One must justify using adapted resolutions there (keeping
the same normalized coset volumes and using index independence), prove
transport and the character comparison for the covered part, and reindex
the remaining rational character sums with their full multiplicities.
The special side can also have parameters without a rational source.
V.3.1, pp. 526–527, motivates cancellation **after** the character sum,
which would require proof. The invocation of III.4.9, p. 509, in V.3.2
cannot simply be used for coverage here. In a decomposition as in
`PairExpansion.trace_eq_add` both sums remain inside the `twistedTau`
factor. No MW unipotent distribution enters this statement. It concerns
the semisimple orbital terms directly. The negation of the old Lean
statement alone settles neither the printed theorem nor the printed V.3.2.

## Specialization and normalization

If `Sufficient` holds, `Sufficient.empty` eliminates each extra index by
applying coverage to its marking. `Sufficient.matches_iff` removes the
extra tests and `Sufficient.st` sums over the empty type. Thus
`Comparison.original` returns the old averaged matching, rational
summability and `EndoscopicExpansion.Identity` on these data. This is a
conditional reduction at a specified character and family.

For arbitrary coverage, the replacement input to `IndexComparison` is
`Comparison M N m f g Γ` on a fixed matched family. The first projection
supplies both averaged comparisons. The second supplies rational
summability and `Corrected.Identity`, including both inner series. Use
`(m B).base` for all measure and coefficient comparisons and `(m B).ST`
for the stable value throughout. In `NormalizedExpansion.convert`, the
per-datum KS equality and the MW equality after division by the Jacobian
use `Compatible` independently of the stable value. Substitution into the
weighted series gives summability and the two normalized equalities, with
the Jacobian cancelled only for MW. One must retain the additional series
when stating these conclusions. The old `NormalizedExpansion.Identity`
itself uses only the old stable value.

`MatrixComparison` supplies the comparison witnesses from the matrix
pairings and diagrams. `FamilyDiagram` builds these diagrams using the
auxiliary point and inner alignment. `ArithmeticExpansion` uses the order
and transport comparisons. `ConnectedExpansion` specializes these to
connected groups, with `NormMark.of_expansion` already separating the
fixed expansion step for the old value. These coefficient constructions
can be carried out before invoking the family equality. Their implications
assuming the refuted universal comparison do not give positive applications.
`zero_family` proves that for any specified measures the local hypotheses
`Matched` and `Comparison` have the zero input, by evaluating the integrals
and all three kinds of sums at zero. This does not construct the measures
or test detection of a missing orbit. The latter requires a nonzero example
with actual transfer.
