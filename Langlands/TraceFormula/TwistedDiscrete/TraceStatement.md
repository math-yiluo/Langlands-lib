# Twisted traces on the discrete part

This module states six propositions and does not prove them. The setting is that of
[the transport statements](TransportStatement.md): a norm-preserving representation
$\rho$ of $G$ on a complex Hilbert space $H$ and a twist $U$ with
$\rho(\theta g)\,U=\omega(g)\,U\,\rho(g)$. Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.5.1, printed pp. 1204–1206, consider the
operator $\rho_{\mathrm{disc}}(f)\,\rho_{\mathrm{disc}}(\gamma,\omega)$ on the discrete
spectrum (`moeglin-waldspurger-2016-twisted-stabilization-2`). Here it is $XU$, where
$X$ satisfies `IsInBicommutant ρ X`: it commutes with every bounded operator commuting
with $\rho$. The decomposition of its trace below is derived from the twisted relation.
It is the standard computation behind the spectral side of a twisted trace formula,
which Mœglin–Waldspurger do not write out.

Notation: $U'$ is `U.toContinuousLinearEquiv.toContinuousLinearMap`. For a closed
subspace $W$ and a bounded operator $Y$, $Y_W$ is `summandCompression W Y`, the
operator $P_W\,Y|_W$ on $W$. $E(V)$ is `isotypicPart ρ hρ V`. `IsTraceClass` and
`operatorTrace` are the Library's trace class and trace (`Langlands.Analysis.OperatorIdeals`).

## FixedIsotypicTraceStatement

Let $X$ be in the bicommutant and $P$ a `PointedIrreducible ρ` with a twisted
self-intertwiner $A$. Let $B_A$ be `twistedMultiplicityOperator hρ hU P A hA` on the
multiplicity space $M$. Suppose $(XU')_{E(P)}$ is trace class. Then:

- $X_P\circ A$ is trace class;
- if $X_P\circ A\ne0$, then $B_A$ is trace class;
- $\operatorname{tr}\bigl((XU')_{E(P)}\bigr)=\operatorname{tr}(X_P\circ A)\cdot\operatorname{tr}(B_A)$.

The isotypic part $E(P)$ is the Hilbert tensor product $P\otimes M$ through
$w\otimes m\mapsto T_m(w)$. The twist acts as $A\otimes B_A$ there, and $X$ acts as
$X_P\otimes 1$. So $XU$ acts on $E(P)$ as $(X_PA)\otimes B_A$, whose trace is the
product. If $X_PA=0$, both sides vanish. This holds whether or not $B_A$ is trace class,
because `operatorTrace` of any operator times $0$ is $0$. By the multiplicity
statement, the product does not depend on the choice of $A$. For the identity twist,
$B_A$ is the identity and the factor is the multiplicity.

## NonfixedVanishingStatement

For $X$ in the bicommutant and irreducible $V$: if $U(E(V))\ne E(V)$, then $U(E(V))$
is orthogonal to $E(V)$ and $(XU')_{E(V)}=0$. The operator $XU$ maps $E(V)$ into
$U(E(V))=E(U(V))$, which $X$ preserves.

## DiscreteTwistedTraceStatement

For $X$ in the bicommutant:

- If $(XU')_{\operatorname{discretePart}\rho}$ is trace class, its trace is the sum,
  converging as a `HasSum`, of $\operatorname{tr}\bigl((XU')_E\bigr)$ over the isotypic
  parts $E$ with $U(E)=E$.
- The same holds for $D$, the closure of the supremum of the members of any set $S$ of
  isotypic parts, summing over the members of $S$ fixed by $U$.

The trace-class hypothesis on the compression is the condition for interchanging the
trace with the sum over classes. The isotypic parts are mutually orthogonal and span
a dense subspace of $D$. The trace of a trace-class operator is the sum of the traces of
its diagonal blocks, and the nonfixed blocks vanish.

## FiniteRankStatement

For $X$ in the bicommutant whose restriction to the discrete part,
$X\circ(\operatorname{discretePart}\rho).\mathrm{subtype}$, has finite-dimensional range:

- $(XU')_{\operatorname{discretePart}\rho}$ is trace class;
- the set of isotypic parts $E$ on which $X$ is not zero is finite;
- its cardinality is at most the rank.

$U$ maps the discrete part onto itself, so the compression has finite rank. The
images $X(E)$ of distinct isotypic parts are nonzero orthogonal subspaces of the range.
In this case the sum of the previous statement has finitely many nonzero terms.

## IdentityTwistStatement

For $\theta=\mathrm{id}$, $\omega=1$ and $U=\mathrm{id}$, which form a twist:

- the identity of any irreducible $P$ is a twisted self-intertwiner;
- the induced operator on the multiplicity space is the identity, whose trace is
  `Module.finrank ℂ (multiplicity hρ P)` when the multiplicity space is
  finite-dimensional.

For $X$ in the bicommutant with $X_{E(P)}$ trace class,
$\operatorname{tr}(X_{E(P)})=\operatorname{tr}(X_P)\cdot\operatorname{finrank}(M)$.
This is the untwisted multiplicity formula. If $X_P\ne0$, the identity of $M$ is trace
class, so $M$ is finite-dimensional. If $X_P=0$, both sides vanish.

## SeparatedDiscreteTermStatement

Let $I$ and $R$ be families of complex numbers and $X$ a family of operators in the
bicommutant, all indexed by a type of test data. Let $S$ be a set of isotypic parts,
and assume `DiscreteTermSeparation I R X U S` from [the definitions](Basic.md). Then
for every $f$, $I(f)-R(f)$ is the sum, converging as a `HasSum`, of
$\operatorname{tr}\bigl((X(f)U')_E\bigr)$ over the members $E$ of $S$ with $U(E)=E$.
This is the interface for a discrete term whose separation from the proper-Levi and
remaining contributions has been established. Combined with
`FixedIsotypicTraceStatement`, each term is
$\operatorname{tr}(X_PA)\operatorname{tr}(B_A)$ for an irreducible $P$ in $E$.
