# Natural involutivity of the connected Aubert functor

## Three different conclusions

Use the namespace `Langlands.Aubert.General.RationalPointFamily`. Fix a
connected reductive group over a nonarchimedean local field, a maximal split
torus and a generic cocharacter. For the functor also choose a linear order
on the simple roots. Write $\iota$ for the inclusion of the full subcategory
of finite-length smooth complex representations, $D$ for
`rationalAubertFunctor` and $A$ for its restriction `rationalAubertAction`.

* [RationalInvolutivityProof](../../Langlands/Representation/Aubert/General/RationalInvolutivityProof.md)
  proves `rationalInvolutivity`. Under the root, topology and finite-length
  hypotheses of `RationalInvolutivityStatement`, the alternating operator
  $\sum_I(-1)^{|I|}i_I r_I$ squares to the identity on the exact
  Grothendieck group. This equality concerns classes.
* [RationalAubertEquivalence](../../Langlands/Representation/Aubert/General/RationalAubertEquivalence.md)
  gives `rationalAubertAction_isEquivalence` with `rationalAubertExact` as
  input. Thus $A$ has a quasi-inverse. In fact, for the contragredient
  equivalence $e:C\simeq C^{\mathrm{op}}$ of the finite-length category $C$,
  the adjunction `A ⋙ e.functor ⊣ A.op ⋙ e.inverse` identifies that
  quasi-inverse with `e.functor ⋙ A.op ⋙ e.inverse` by uniqueness of right
  adjoints.
* `RationalAubertFunctorInvolutivityStatement` asks for
  `Nonempty (ι ⋙ D ⋙ D ≅ ι)`, equivalently a natural identification of
  $A$ with its quasi-inverse. Naturality includes every map between
  finite-length objects. The
  [reduction](../../Langlands/Representation/Aubert/General/RationalAubertInvolutivityReduction.md)
  `rationalAubertFunctorInvolutivity_iff_contragredientCommutation` proves
  that this is equivalent to
  [natural commutation with the contragredient](../../Langlands/Representation/Aubert/General/RationalAubertContragredientNaturality.md),
  $D(X^\vee)\simeq (DX)^\vee$. The reduction proves the equivalence of
  propositions. An application in either direction still needs its premise.

## Which comparisons use the square?

The proof of
[opposite induction](../../Langlands/Representation/Aubert/General/RationalAubertOppositeInductionProof.md)
is `rationalAubertOppositeInductionStatement_of_jacquet rationalAubertFunctorJacquet`.
The alternative implication
`rationalAubertOppositeInductionStatement_of_involutivity_of_jacquet`
has an additional premise, unused in that proof.

For `E : RationalRealization F G` in `Langlands.Endoscopy.CoTempered`,
put `P := SmoothRep.finiteLengthPullbackEquivalence.{u,max (u+1) v} E.equiv`
as defined in
[RationalAubertEquivalenceTransfer](../../Langlands/Endoscopy/CoTempered/RationalAubertEquivalenceTransfer.md).
The concrete action `E.aubertAction.{u,v}` is definitionally
`P.functor ⋙ E.chart.aubertAction.{u,v} ⋙ P.inverse`.
Both outside functors are faithful by equivalence. The middle factor has
proof of faithfulness

```lean
(rationalAubertExact.{u,v} F E.chart.G E.chart.reductive E.chart.T E.chart.i
  E.chart.ν E.chart.maximal E.chart.generic).2.2.1
```

Composition therefore gives faithfulness directly. The instance
`RationalRealization.aubertAction_faithful` in
[RationalAubertActionExact](../../Langlands/Endoscopy/CoTempered/RationalAubertActionExact.md)
also gives this conclusion by transporting preservation of short exact
sequences and irreducibles. In `RationalTerminalModel`, `E.actionSquare hi`
enters `E.actionFaithful hi`. All three proofs of faithfulness agree by
proof irrelevance. The instance supplies `E.aubertAction.Faithful` without
`hi`.

* [RationalTerminalFaithful](../../Langlands/Endoscopy/CoTempered/RationalTerminalFaithful.md)
  constructs `RationalRealization.Matches.faithfulOperatorModel` and
  `faithfulTerminalComparison`. The respective `_eq` lemmas use `hi` to
  name the older constructions on their right sides. Both proofs are `rfl`.
* The second conjunct of `OrdinaryInductionStatement` takes an additive,
  complex-linear, faithful action, together with the induction, operator,
  comparison and regularity data. `OrderedConnected.Comparisons` takes the
  opposite-induction result. The older `CoTempered.OrderedConnectedStatement`
  also asks for the natural square, and `OrderedAnalysis.Lemmas.involutive`
  packages it. The propositions `OrderedFaithful.Connected`,
  `OrderedFaithful.Analysis` and `OrderedFaithful.Bounded` in
  [OrderedFaithful](../../Langlands/Endoscopy/CoTempered/OrderedFaithful.md)
  omit that premise.
  [OrderedFaithfulProof](../../Langlands/Endoscopy/CoTempered/OrderedFaithfulProof.md)
  proves their conjunction as `CoTempered.orderedFaithful`.
  `OrderedFaithful.connected` supplies `rationalAubertOppositeInduction`
  for the whole induction and uses `E.aubertAction_faithful` in the
  one-block reflection argument. The analysis applies this connected
  comparison, and the bounded result in turn applies the analysis.
  The packet, induction model and regularity hypotheses remain in force.
  `Classification.OrderedConnectedStatement` in the bounded inputs is a
  separate packet assertion.

## What a lift must respect

The following is a categorical test for a proposed lift. It uses ordinary
right-to-left composition. Let $i\dashv r$ and $\bar i\dashv\bar r$ be
two adjunctions with left adjoints from $\mathcal B$ to $\mathcal A$.
Write $T=ri$ and $\bar T=\bar r\bar i$ for their monads on $\mathcal B$.
For endofunctors $F,E$ of $\mathcal A$ and $F_b,E_b$ of $\mathcal B$,
suppose specific natural isomorphisms are given for $H=F,E$,

$$
\phi_H:iH_b\xrightarrow{\sim}H\bar i,\qquad
\psi_H:rH\xrightarrow{\sim}H_b\bar r.
$$

Define $\sigma_H=(\psi_H\bar i)\circ(r\phi_H):TH_b\to H_b\bar T$.
To lift $\alpha:F_b\xrightarrow{\sim}E_b$ to
$\beta:F\xrightarrow{\sim}E$ compatibly with **both** specified comparisons
requires

$$
(\alpha\bar T)\circ\sigma_F=\sigma_E\circ(T\alpha).
$$

Indeed, insert $\psi_E\circ(r\beta)=(\alpha\bar r)\circ\psi_F$ into the
left side, then use $(\beta\bar i)\circ\phi_F=\phi_E\circ(i\alpha)$.
This proves necessity for this form of lift. It asserts neither sufficiency
nor a criterion for an unrelated isomorphism of the underlying functors.

For example, let $\mathcal A$ be the finite-dimensional complex
representations of $C_3$ and $\mathcal B$ the finite-dimensional complex
vector spaces. Use $i=\bar i=\mathbb C[C_3]\otimes -$ and $r=\bar r$ the
forgetful functor. Take $F$ to twist the action by inversion, $E$ the
identity and $F_b=E_b=\mathrm{Id}$. Take $\psi_F$ and both comparisons for
$E$ to be identities. For $\phi_F$ use $[g]\otimes y\mapsto[g^{-1}]\otimes y$.
This intertwines the actions since $C_3$ is abelian. It respects the
free-forgetful unit and counit, given by $y\mapsto[1]\otimes y$ and
$[g]\otimes x\mapsto gx$. It also respects the reverse adjunction, whose
unit and counit are $x\mapsto\sum_g[g]\otimes g^{-1}x$ and
$[g]\otimes y\mapsto\delta_{g,1}y$, by reindexing the sum by inversion.
Yet $\sigma_F$ inverts the group basis and $\sigma_E$ fixes it. The
displayed condition fails for $\alpha=\mathrm{id}$. Indeed $F$ exchanges
the two nontrivial characters, so no natural isomorphism $F\simeq E$
exists. This example tests an abstract inference from the adjunctions.
It makes no claim about the specific Aubert comparisons.

## Source boundary

Cheng and Kaletha, *The Aubert and Bernstein involutions for disconnected
groups*, arXiv:2607.10660v1, literature `cheng-kaletha-2607-10660-v1`,
file `Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`,
SHA-256 `4de66d85603dd8067815598b34f7d12ba3eef8fca6a8c120605c298e23b82d99`.
Definition 2.4.4 and Propositions 2.5.3–4, printed pp. 11–12, distinguish
the covariant Aubert functor from contravariant cohomological duality.
Proposition 2.5.4(1),(4) gives the two assertions related by the Lean
reduction. Proposition 2.5.3(5) attributes commutation for cohomological
duality to [Che26b].

The proof of Proposition 3.8.3, pp. 42–44, takes $i_I$ to be induction
from a standard parabolic and $r_I$ restriction for its opposite. It
compares two composites of cohomological duality and contragredience and
invokes [Che26b, Corollary 3.7] for lifting an isomorphism from Levi
categories and [Che26b, Proposition 2.3] for the adjunction comparisons.
The bibliography on p. 55 identifies [Che26b] as Yongshen Cheng,
*Homological duality commutes with contragredient*, and [Che26a] as his
thesis *Functorial dualities for representations of p-adic groups*. These
two references are identified here only through the joint paper. Its
argument refers out for details, so this account leaves the precise lifting
hypotheses and their verification for the relevant dualities open. The
monad calculation above is an independent check. Its formulation here
comes solely from the two compatibility equations for a proposed lift.
