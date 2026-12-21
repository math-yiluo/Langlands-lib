# The elliptic expansion and uniqueness of its constants

Arthur, *The Endoscopic Classification of Representations*, §4.1,
pp. 166–168, (4.1.6)–(4.1.9) and Proposition 4.1.1, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*, arXiv
v5, §5.1, pp. 100–101, (5.1.3)–(5.1.9) and Proposition 5.1.1, use the
following geometric expansion. See also Arthur, *Unipotent Automorphic
Representations: Global Motivation*, §8, Theorem 8.1, p. 55, (8.2)–(8.3),
Remarks 1 and 2 and the uniqueness argument there.

## Groups and classes

We take complex reductive groups in faithful matrix realizations. `Algebraic`
means closed in $\mathrm{GL}_n(\mathbb C)$ for the relative Zariski topology.
Polynomials in the entries suffice since denominators that are powers of the
determinant can be cleared. `Reductive` requires algebraicity and triviality
of every connected normal algebraic subgroup consisting of unipotents,
which expresses triviality of the unipotent radical. In characteristic zero
one can test this on the whole group since the unipotent radical of the
identity component is characteristic in that component. We use the complex
points and the usual topology for `Coefficient.neutral` and
`Coefficient.componentOrder`, as algebraic and analytic connected components
coincide for complex linear algebraic groups.

For $g\in G$, `Component G g` is $G^0g$. For $s$ in a component (or union
of components) $S$, `cent G s` is $S_s=C_{G^0}(s)$. `Elliptic G s` tests
semisimplicity in the matrix representation and finiteness of $Z(S_s^0)$.
Thus the extra translations by $Z(S_s^0)^0$ in the general equivalence
relation disappear. `EllReps G S R` requires precisely one member of the
finite set $R$ in each $G^0$-conjugacy class of elliptic elements of $S$,
and requires all members of $R$ to be elliptic elements of $S$.

For a family `σ : Sigma`, `eWeight σ G R` is the real number

$$
 e_\sigma(S)=\sum_{s\in R}|\pi_0(S_s)|^{-1}\sigma(S_s^0).
$$

The component order is the index of the identity component in the full
$S_s$. It is finite for algebraic centralizers. This formula uses the
centralizer inside $G^0$ even if $G$ is disconnected.

## Scope of the statement

`SigmaSupport` extends a family by zero outside connected reductive groups
and requires the vanishing for infinite centre in (4.1.9) and (5.1.9).
The extension fixes otherwise unspecified values in the matrix model.
`SigmaUniquenessStatement` isolates the argument following (4.1.9). Two
supported families coincide if, for each connected reductive group with
finite centre, there is a common finite transversal on which their elliptic
sums coincide. Indeed, the central classes, including the identity, give
copies of the unknown at the group itself. Every other class uses a proper
connected centralizer. This is the injectivity step in Arthur's induction,
with the common right hand side eliminated. It does not assert existence of
transversals, existence of the family, or the Weyl formula. This module
states the injectivity result without proving it.
