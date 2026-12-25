# Computing the trace with dual multiplicities

`RGroup.trace_expansion` proves the Hilbert space calculation of
`RGroup.TraceStatement`, derived from Arthur, *On elliptic tempered
characters*, Acta Math. 171 (1993), §2, pp. 87–88, equation (2.3).

## Compression and reconstruction

Write $I_{ai},P_{ai}$ for the bounded maps of `Resolution` and $T_a$
for the test operator on the space labelled by $\pi(a)$. Irreducibility
of the finite group representation makes its module over the group
algebra simple and hence nonzero, so each label has at least one index
$i$. For such an index the relation $AI_{ai}=I_{ai}T_a$ gives
$P_{ai}AI_{ai}=T_a$. The trace-class ideal law for bounded maps between
different Hilbert spaces thus gives one direction of `traceClass_iff`.
For the converse, apply $A$ to the resolution of the identity to obtain
\[
   A=\sum_{a,i} I_{ai}T_aP_{ai}.
\]
Each term is trace class if $T_a$ is. The auxiliary finite sum lemma
proves closure and trace additivity together by induction, using the
zero and addition laws in `OperatorTraceProof` and `TraceClassIdealProof`.

## The trace on each copy

Postcomposition by $R(r)$ preserves trace class. The dual multiplicity
action and the projection identities give
\[
  P_{ai}R(r)I_{ai}=\rho_a^\vee(r)_{ii}\,1.
\]
Use `operatorTraceCyclicity` with the trace-class factor $T_a$ and the
bounded maps $R(r)I_{ai}$ and $P_{ai}$. It changes the trace of
$R(r)I_{ai}T_aP_{ai}$ on the ambient space to the trace of
$T_a P_{ai}R(r)I_{ai}$ on the constituent space. Scalar linearity
therefore gives $\rho_a^\vee(r)_{ii}\operatorname{tr}(T_a)$.

Summing over $i$ yields the ordinary matrix trace of $\rho_a(r^{-1})$,
since transposition preserves the diagonal. `sum_dualEntry` identifies
this with `RGroup.trace a` at $r^{-1}$ via the character of the chosen
representative. Finite additivity over labels and linear evaluation on
singletons give the asserted evaluation of `RGroup.virtual`.

## Declarations

- `copies_nonempty`: every label has a basis index.
- `sum_dualEntry`: the diagonal sum of `dualEntry a r` is
  `RGroup.trace a r⁻¹`.
- `Resolution.compress`: $P_{ai}R(r)I_{ai}=\rho_a^\vee(r)_{ii}\,1$.
- `Resolution.expand`: $A=\sum_{a,i} I_{ai}T_aP_{ai}$.
- `Resolution.traceClass_iff`: the trace-class equivalence.
- `Resolution.trace_eval`: the trace identity for trace-class $A$.
- `trace_expansion`: combines `traceClass_iff`, `isTraceClass_postcomp`
  and `trace_eval` into `RGroup.TraceStatement`.
