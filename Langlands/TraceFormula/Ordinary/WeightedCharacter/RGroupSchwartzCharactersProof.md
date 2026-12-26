# Fourier inversion on continuous distributions

`RGroup.schwartzCharacters` proves `RGroup.SchwartzCharactersStatement` in
[`RGroupSchwartzCharacters`](RGroupSchwartzCharacters.md). The proof uses
four results of the Library:

- `RGroup.schwartz`, the proof of `RGroup.SchwartzStatement` in
  [`RGroupSchwartzProof`](RGroupSchwartzProof.md): for each $r\in E$ there is
  exactly one continuous linear functional on the central Schwartz space whose
  value at $f$ is $\operatorname{tr}(R(r)\rho_q(F))$ for every compact lift $F$
  of $f$, the operator being trace class;
- `RGroup.integrated`, the proof of `RGroup.IntegratedStatement` in
  [`RGroupIntegratedProof`](RGroupIntegratedProof.md): $\rho_q(F)$ is trace
  class exactly when every constituent $q_a$ is traceable at $F$, and then
  $\operatorname{tr}(R(r)\rho_q(F))$ is the evaluation of the virtual vector
  `virtual q.classes r` at the characters of the constituents;
- `RGroup.inversion` in [`RGroupCharactersProof`](RGroupCharactersProof.md),
  the finite Fourier inversion (2.4) of Arthur, *On elliptic tempered
  characters*, Acta Math. 171 (1993), §2, in the free vector space on the
  labels;
- `InvariantSchwartz.virtualEval_projection` in
  [`InvariantSchwartzProof`](InvariantSchwartzProof.md), the value of a
  virtual evaluation on the image of a test in the invariant quotient.

## The functionals and their expansion

For each $r$ the proof takes for $L_r$ the functional that `RGroup.schwartz`
provides (`Exists.choose`); the first assertion of the statement is its
defining property. Let $F$ be a compact lift of a test $f$, that is
`CentralLift.project μC ζ F = f`. At $r=1$ the intertwiner $R(1)$ is the
identity, so $\rho_q(F)$ itself is trace class. The second part of
`RGroup.integrated` then gives
$$
  L_r(f)=\sum_{a}\operatorname{tr}(a(r^{-1}))\,\operatorname{ch}_a(F)
$$
for every $r$, where $\operatorname{ch}_a(F)$ is the character of the constituent
labelled $a$, and the sum is the evaluation of `virtual q.classes r` under the
linear extension `Finsupp.lift ℂ ℂ _ (fun p => p.character μ F)`.

## Recovering a constituent character

Fix a label $a$ and put
$$
  T_a=|E|^{-1}\sum_{r\in E}\operatorname{tr}(a(r))\,L_r .
$$
The private lemma `inverse_apply` applies the linear extension of the
characters at $F$ to both sides of `RGroup.inversion`, whose right side is the
singleton at the label $a$ with coefficient one. Moving the linear map through
the scalar and the finite sum and substituting the expansion of $L_r(f)$ gives
$T_a(f)=\operatorname{ch}_a(F)$ on every compact lift.

If $\theta=T_a$, the first part of `RGroup.integrated` gives traceability of
$q_a$ at every compact lift, and the identity just proved gives the value.
Conversely, let $\theta$ be a continuous linear functional with
$\theta(f)=\operatorname{ch}_a(F)$ on all compact lifts. Then $\theta-T_a$ vanishes
on every projected test, so $L_1+(\theta-T_a)$ has the defining property of
$L_1$. Uniqueness in `RGroup.schwartz` gives $L_1+(\theta-T_a)=L_1$, hence
$\theta=T_a$. This proves the equivalence in the second assertion.

## Evaluation through the invariant quotient

Let $\Theta$ be a family of continuous linear functionals indexed by $P$ and
$\pi$ a map from the labels to $P$ with $\Theta_{\pi(a)}(f)=\operatorname{ch}_a(F)$ on
all compact lifts. The private lemma `virtual_apply` rewrites the virtual
evaluation at the projection $p_\Theta(f)$ by
`InvariantSchwartz.virtualEval_projection` and expands `virtual π r` into its
singletons:
$$
  \operatorname{virtualEval}_\Theta(\mathrm{virtual}\ \pi\ r)(p_\Theta f)
  =\sum_a\operatorname{tr}(a(r^{-1}))\,\Theta_{\pi(a)}(f).
$$
The sum runs over the labels, so the computation holds even if $\pi$ is not
injective. Substituting the agreement at each label turns the right side into
the expansion of $L_r(f)$ above. Thus the composite
$\operatorname{virtualEval}_\Theta(\mathrm{virtual}\ \pi\ r)\circ p_\Theta$ has
the defining property of $L_r$ on compact lifts, and uniqueness in
`RGroup.schwartz` identifies the two continuous linear maps on the whole
central Schwartz space.
