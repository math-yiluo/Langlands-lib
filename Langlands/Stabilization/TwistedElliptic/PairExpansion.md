# The expansion over elliptic admissible pairs

`PairExpansionStatement` formulates Theorem V.3.2 of Labesse,
*Stable twisted trace formula* (2004), p. 527. In the number field
setting of `Prestabilization`, the ambient group is connected reductive,
the rational chart origin is quasi-semisimple and `SplitRegular θ`
holds. The character $\omega$ is trivial on rational points. The
statement uses the rational orbital expansion for $T_e$ and the central
average $f^0$ of `RationalExpansion`.

For the chosen twisted inner form, `IsPairSystem ω P` requires the
elements of $P$ to be elliptic admissible pairs of bracket $\omega$,
with exactly one representative of each such equivalence class.
The assertion includes existence of such systems and, for any one of
them, summability and the equality
$$T_e(f,\omega)=\tau(L)\sum_{A\in P}
\frac{O^{\kappa_A}_{q_A}(f^0)}
{\widetilde\iota_{G^*}(q_A,\kappa_A)}.$$
`AdmissiblePair.term` divides the integral of `SpecialOrbital` by the
order of the stabilizer defined in `SpecialIndex`. The coefficient
`twistedTau` is the one in V.2.1. The use of arbitrary representatives,
including the auxiliary choices in `SpecialData`, and explicit
summability specify the meaning of the sum.

## Conditional reindexing

`PairExpansion.Comparisons` collects the four statements on special
pair transport, indices, brackets and measures. From pair transport
alone `exists_system` takes representatives of the quotient on eligible
pairs. `stable_equivalence` transports characters along identifications
to deduce the equivalence relation on special models. The quotient
`Classes` indexes the blocks obtained by forgetting the character.

For an elliptic model $X$ of a special point, `block_eq` starts from
summability of its character series. Send each matching character at
$X$ to its representative $B$ in the block. `fibre_card` computes the
size of this fibre even if $B$ uses another point or resolution. Choose
a conjugator identifying $X$ with the base of $B$. Transport along it
and its inverse relates the fibre bijectively to the orbit of the
character of $B$ at that base. The bracket condition is preserved.
The orbital integral is constant in the fibre. By IV.3.5 the cardinality
of the fibre times the stabilizer order equals the point index, which
is unchanged by transport. Summing over fibres therefore gives the
character sum at $X$ divided by its point index.

`sum_blocks` uses `PrenormStatement`, `SpecialPrenormStatement`,
`ConnectedEnlargementStatement` and `RationalTransportStatement`.
It chooses an elliptic special model over every rational elliptic
point. By III.3.6 and III.4.9 the induced map from stable rational
representatives to `Classes` is injective. On its image the comparison
of V.3.1 for $f^0$ and `index_rational` identify the block with the
summand of V.2.1. Off its image a nonzero block would contain a
representative, hence give a nonzero character sum at its elliptic
base. V.3.1 would then give a rational preimage. Thus the **block**
vanishes there, allowing cancellation among individual integrals.

`expansion_of_summable` takes these inputs together with
`SpecialComparisonStatement`, `EllipticClassesStatement` and
`PrestabilizationStatement`. It compares the sum of the blocks with the
sum obtained by grouping the series over $P$. This last step assumes
summability over individual pairs. Proving this convergence and
establishing the input statements remain necessary for the unconditional
theorem.
