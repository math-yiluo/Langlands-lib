# Translates of the range of Arthur truncation

Write $H(x)$ for the minimal Iwasawa height and $p(g)$ for the norm-one
factor of an adele $g$ in the splitting by the positive central torus.
For a norm-one element $u$, `HasTruncationShift` requires
\[
  \varpi_\beta(H(x)-H(xu))\le \varpi_\beta(T_2-T_1)
\]
for every adele $x$ and every simple root $\beta$, with the full fundamental
weights used in the truncation cutoffs.

`exists_truncationNesting` gives a regularity threshold for $T_1$. Above
it, if $S_i$ are canonical truncation spaces at $T_i$ in the sense of
`TruncationCompression`, the shift inequality for $u=p(g)$ implies
$R(g)S_1\subseteq S_2$. There is no rank restriction. The existence of the
second projection at $T_2$ is part of the hypotheses.

This follows from the constant-term vanishing in `iwasawaTruncationIdempotent`
and the fixed point lemma `truncation_eq_self_of_constantTerm_vanishing`.
Indeed, whenever the cutoff test on a missing root holds at $x$ for
$T_2$, it holds at $xu$ for $T_1$. The constant term of the right translate
at $x$ is the original constant term at $xu$, hence vanishes.
Local boundedness and measurability of the first truncation follow from
`truncationSelfAdjoint` above a second threshold. The proof uses the
maximum of the two thresholds.

`IsCanonicalTruncation.apply_restriction` computes each projection on
restrictions of measurable rationally invariant functions bounded on
compact sets. It descends the function to the norm-one quotient and
uses `normOneTruncation_restrict`. The canonical pullback intertwines the
action with norm-one translation. Thus on these representatives the
pointwise argument puts $R(g)P_1 v$ in $S_2$. This extends to all $v$ by
$L^2$ induction, since indicators of sets of finite measure can be lifted
by extension by zero, the property is additive, and $S_2$ is closed.
Taking $v\in S_1$ gives the asserted inclusion.
