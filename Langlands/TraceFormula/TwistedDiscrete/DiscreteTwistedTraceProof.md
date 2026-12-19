# The twisted trace on the discrete part as a sum over fixed classes: proof

The module `Langlands.TraceFormula.TwistedDiscrete.DiscreteTwistedTraceProof` proves
`DiscreteTwistedTraceStatement` of [the trace statements](TraceStatement.md). The setting is
that of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
printed pp. 1203–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`): a norm-preserving
representation $\rho$ of a group $G$ on a complex Hilbert space $H$, a unitary $U$ with
$\rho(\theta g)\,U=\omega(g)\,U\,\rho(g)$, and an operator $X$ in the bicommutant of $\rho$. The
statement is derived; Mœglin–Waldspurger do not write out this computation.

Notation: $U'$ is `U.toContinuousLinearEquiv.toContinuousLinearMap`; for a closed subspace $W$
and a bounded operator $B$, $B_W$ is `summandCompression W B`, the operator $P_W\,B|_W$ on $W$;
$E(V)$ is `isotypicPart ρ hρ V`. `IsTraceClass` and `operatorTrace` are the Library's trace class
and trace. A `HasSum` is an unconditional sum over an arbitrary index type.

The proof uses two results on the isotypic parts:

- `IsotypicDecompositionStatement` ([the transport statements](TransportStatement.md)): distinct
  isotypic parts $E(V)\neq E(W)$ are orthogonal, and the closure of the sum of all isotypic parts
  is `discretePart ρ`;
- `NonfixedVanishingStatement`: if $U(E(V))\neq E(V)$, then $(XU')_{E(V)}=0$.

They are proved by `isotypicDecomposition` ([its module](IsotypicDecompositionProof.md),
`Langlands.TraceFormula.TwistedDiscrete.IsotypicDecompositionProof`) and `nonfixedVanishing`
([its module](NonfixedVanishing.md), `Langlands.TraceFormula.TwistedDiscrete.NonfixedVanishing`),
both imported here.

## Declarations

- `isHilbertSum_comap_of_closure_iSup`: let $F_i$ be pairwise orthogonal subspaces of $H$ and
  $D$ the closure of $\sum_i F_i$, complete. Then the subspaces
  $F_i'=$ `Submodule.comap D.subtype (F i)` of $D$, assumed complete, form a Hilbert sum of $D$
  (`IsHilbertSum`).
- `hasSum_trace_summandCompression_of_closure_iSup`: for complete pairwise orthogonal $F_i$ with
  closed span $D$ and a bounded $B$ on $H$ with $B_D$ trace class, every $B_{F_i}$ is trace class
  and $\sum_i \operatorname{tr}(B_{F_i})=\operatorname{tr}(B_D)$.
- `hasSum_trace_summandCompression_subtype`: in the same situation, if $B_{F_i}=0$ whenever a
  predicate $p(i)$ fails, then $\sum_{i\,:\,p(i)}\operatorname{tr}(B_{F_i})=\operatorname{tr}(B_D)$.
- `hasSum_trace_fixedIsotypicParts`: let $F\colon\iota\to$ `isotypicParts ρ hρ` be injective with
  closed span $D$. Assume that distinct isotypic parts are orthogonal and that $(XU')_E=0$ for
  every isotypic part $E$ with $U(E)\neq E$. If $(XU')_D$ is trace class, then
  $\sum_{i\,:\,U(F_i)=F_i}\operatorname{tr}\bigl((XU')_{F_i}\bigr)=\operatorname{tr}\bigl((XU')_D\bigr)$.
- `discreteTwistedTrace_of_isotypicDecomposition_of_nonfixedVanishing`:
  `IsotypicDecompositionStatement` and `NonfixedVanishingStatement` imply
  `DiscreteTwistedTraceStatement`.
- `discreteTwistedTrace : DiscreteTwistedTraceStatement`: the reduction applied to
  `isotypicDecomposition` and `nonfixedVanishing`.

## Proofs

**The Hilbert sum inside the closed span.** The $F_i'$ are pairwise orthogonal because the inner
product of $D$ is that of $H$ (`orthogonalFamily_iff_pairwise`). For density, let $Q$ be the
closure in $D$ of $\sum_i F_i'$. Its image in $H$ is closed, since $D$ is closed in $H$ and the
inclusion of $D$ is a closed embedding. Each $F_i$ lies in $D$ and hence in the image of
$F_i'\subseteq Q$; so $\sum_i F_i$ and its closure $D$ lie in the image of $Q$, that is, $Q=D$.
`IsHilbertSum.mkInternal` concludes.

**The trace.** Each $F_i$ is complete, hence closed in $H$, so $F_i'$ is closed in $D$ and
complete. With $F_i\le D$ and the Hilbert sum above, `hilbertSum_trace_hasSum_comap`
(`Langlands.Analysis.CompressionSubspace`) gives both conclusions: it transports the trace of
the compression of $B_D$ to $F_i'$ to the trace of the ambient compression $B_{F_i}$.

**Dropping the vanishing terms.** The inclusion $\{i : p(i)\}\to\iota$ is injective, and outside
its range $B_{F_i}=0$, whose trace is $0$ (`operatorTrace_zero`).
`Function.Injective.hasSum_iff` transfers the sum.

**Isotypic parts.** Apply the previous lemma to the subspaces $F_i$ (complete by
`completeSpace_isotypicParts`), $B=XU'$ and $p(i)\colon U(F_i)=F_i$. Distinct indices give
distinct isotypic parts, which are orthogonal; the compressions with $U(F_i)\ne F_i$ vanish.
Neither the stability of the family under the twist nor any countability is used.

**The reduction.** Every isotypic part is $E(V)$ for an irreducible subrepresentation $V$. For
$E(V)\neq E(W)$, the second clause of `IsotypicDecompositionStatement` gives orthogonality, and
`NonfixedVanishingStatement` gives $(XU')_{E(V)}=0$ when $U(E(V))\ne E(V)$. For the discrete part,
take the identity family of `isotypicParts ρ hρ`: by `sSup_eq_iSup'` and the third clause of
`IsotypicDecompositionStatement`, its closed span is `discretePart ρ`. For a set $S$ of isotypic
parts, take the inclusion of $S$: its closed span is, by definition, the subspace
$\overline{\sum_{E\in S}E}$ of the statement.
