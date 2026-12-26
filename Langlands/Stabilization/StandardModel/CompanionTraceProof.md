# Proof of the companion trace formula

`companionTrace` proves `CompanionTraceStatement` (module
`CompanionTrace`). It assumes `HilbertSumTraceStatement`, the statement
that the trace of a trace-class operator does not change under
compression to a closed subspace containing its range, and that it splits
along a Hilbert sum. The first conjunct, `Formula` together with
`Characters`, holds for every `CompanionAction`. The second conjunct,
`ComponentIdentification`, follows from the first and from the uniqueness
clause of `FinitePlaceProductStatement`, which is a hypothesis of
`ComponentIdentification` itself. Throughout, $I(f)$ is the integrated
operator `T.induction.act f`, $R$ the involution `T.R`, $K=\ker(R+1)$ the
subspace `T.negative`, and the compression of an operator $B$ to a closed
subspace $S$ is $P_S B\iota_S$ (`orthogonalCompression`).

## The two component terms

`act_add` and `act_smul` show that $f\mapsto I(f)$ is linear. On each
vector, $I(f)x$ is the Bochner integral of $f(h)\pi(h)x$
(`TestAction.integrated`), and the integral is additive and commutes with
scalars. For a bounded operator $B$, the linear form `traceForm B` sends
$f$ to $\operatorname{tr}(B I(f))$. It is linear because
$B I(f)$ is trace class (`isTraceClass_postcomp`) and the trace is additive
(`operatorTrace_add`) and homogeneous (`operatorTrace_smul`). Definitionally, `traceForm 1` evaluates to
`levi` and `traceForm R` to `twisted`.

## The trace formula

`act_commutes` shows that $R$ commutes with $I(f)$. A bounded operator
passes through the Bochner integral, and $R$ commutes with every
$\pi(h)$.

In `formula`, $R I(f)$ and $(1-R)I(f)$ are trace class by
`isTraceClass_postcomp`. Writing $(1-R)I(f)=I(f)+(-1)\cdot R I(f)$, trace
additivity and homogeneity give
$\operatorname{tr} I(f)-\operatorname{tr}(R I(f))
=\operatorname{tr}((1-R)I(f))$, which is the first identity of `Formula`.

For the second identity, the range of $(1-R)I(f)$ lies in $K$: for
$y=I(f)x$, $R(y-Ry)+(y-Ry)=Ry-y+y-Ry=0$ by the involution law
$R^2=1$. The first part of `HilbertSumTraceStatement` therefore says that
the compression of $(1-R)I(f)$ to $K$ has the same trace as
$(1-R)I(f)$. `double` computes that compression. For $x\in K$ we have
$Rx=-x$, so by `act_commutes`
$$
P_K(1-R)I(f)x=P_K\bigl(I(f)x-I(f)Rx\bigr)=P_K\bigl(I(f)x+I(f)x\bigr)
=2P_KI(f)x .
$$
So the compression of $(1-R)I(f)$ to $K$ is twice the compression of
$I(f)$, which is trace class by `isTraceClass_sandwich`. Hence
$$
\tfrac18\operatorname{tr}((1-R)I(f))=\tfrac18\cdot2\operatorname{tr}(P_KI(f)\iota_K)
=\tfrac14\operatorname{tr}(P_KI(f)\iota_K).
$$

## The character expansion

Fix a `Decomposition` `D` of $K$ with summands $W_i$ and actions
$\pi_i$. Let `projection i` be the composite $P_{W_i}P_K$ from the whole
space onto $W_i$. For $x\in W_i$, the intertwining law
`D.intertwines` says that $\pi_i(g)x$ and $\pi(g)x$ are the same vector of
the whole space. Projecting that vector, which already lies in $W_i$,
gives `project`: $P_{W_i}P_K\pi(g)x=\pi_i(g)x$.

`Decomposition.representation i` is the `TestAction` on $W_i$ with group
action $\pi_i$ and test operators `block i f`, the compression to $W_i$ of
the compression of $I(f)$ to $K$. Its fields are proved as follows:

- joint continuity (`continuous`) composes `projection i` with the
  continuous action on the whole space, by `project`;
- the integral formula (`integration`): $f(g)\pi_i(g)x$ is the image of
  $f(g)\pi(g)x$ under the bounded map `projection i`, so it is integrable
  and its integral is $P_{W_i}P_KI(f)x$, which is `block i f x` by
  definition;
- trace class follows from applying `isTraceClass_sandwich` twice.

`Decomposition.characters` takes these actions as `rep`, and their
irreducibility is `D.irreducible`. The trace of `(rep i).act f` is by
definition the trace of the double compression. The second part of
`HilbertSumTraceStatement`, applied to the Hilbert sum `D.sum` of $K$ and
the trace-class compression of $I(f)$ to $K$, gives absolute summability
of these traces and their sum, $\operatorname{tr}(P_KI(f)\iota_K)$.
Multiplying by $1/4$ and rewriting with the two identities of `formula`
gives the sum $\tfrac18(\operatorname{tr}I(f)-\operatorname{tr}(RI(f)))$
required by `Characters`.

## Component identification

In `companionTrace`, `ComponentForms.endo` and `ComponentForms.op` are
the linear forms chosen by the existence clause of
`FinitePlaceProductStatement` from the local and complementary factors.
The hypotheses of `ComponentIdentification` say that `traceForm 1` and
`traceForm R` take the same values on product tests. The uniqueness clause
of the same statement therefore gives `X.endo hs x = T.traceForm 1` and
`X.op hs x = T.traceForm T.R`. After this substitution, the first two
conclusions hold by definition. The third is the two identities of
`formula` composed, since `negativeTrace` is the trace of the compression
of $I(f)$ to $K$.
