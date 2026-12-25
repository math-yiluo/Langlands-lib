# Descending the ambiguity of the labels

The theorem `Langlands.Stabilization.StandardModel.liftedPacket` proves `LiftedPacketStatement` from the module `Langlands.Stabilization.StandardModel.LiftedPacket`. Notation follows that statement page: $u$ is `image`, $b_\pi$ is `pair`, $d_\pi(r)$ is `phase`, $\eta_{\pi,j}$ is `eigen`, $\lambda_{\pi,j}$ is `label`, $\Theta_{\pi,r}$ is `theta` and $\chi_{\pi,j}$ is `character`. The proof is algebraic and uses four private lemmas.

## Central lift criterion

The lemma `trivial` rewrites membership of the chosen lift in the central subgroup `Z` as `project π r lift = 1`, using the field `kernel` (the kernel of `project π r` is `Z`). By the field `orbit`, `project π r lift` is conjugate to $r$. An element conjugate to $1$ equals $1$ (`isConj_one_right` and `isConj_one_left`), which gives both directions of the equivalence with $r = 1$. This part needs neither `Spectrum` nor `RelativeLabels`.

## The sign characters

Fix a Levi index $\pi$. The lemma `descend` takes the base constituent $j_0$ given by `RelativeLabels` and forms the character $\delta = \lambda_{\pi,j_0}/b_\pi$ of `S`. The first clause of `RelativeLabels` says that $\delta$ is trivial on the kernel of $u$. Since $u$ is surjective (the field `onto`), $\delta$ descends to a character $\varepsilon_\pi$ of the R-group with $\varepsilon_\pi \circ u = \delta$ (`MonoidHom.liftOfSurjective`). The second clause of `RelativeLabels` then becomes

$$
 \lambda_{\pi,j}(s)=\varepsilon_\pi(u(s))\, b_\pi(s)\, \eta_{\pi,j}(u(s))
$$

for every constituent $j$ and every $s$. The theorem chooses $\varepsilon_\pi$ for each $\pi$ with `choose`.

The lemma `sign` shows that any character $\varepsilon$ of the R-group takes the values $\pm 1$: from the field `square`, $\varepsilon(r)^2 = \varepsilon(r^2) = 1$ in $\mathbb{C}$, and `sq_eq_one_iff` gives $\varepsilon(r) = 1$ or $\varepsilon(r) = -1$. This proves the first clause of `Expansions`.

## The two expansions

The lemma `twist_value` shows that $\mathrm{twisted}(\pi, r, f) = d_\pi(r)\,\Theta_{\pi,r}(f)$. After unfolding, the normalized operator is the scalar $d_\pi(r)$ times the lifted operator composed with the induced action, and the lifted operator is trace class by the field `traceClass` of `LiftedTrace`. The scalar clause of `OperatorTraceLinearityStatement` moves the scalar out of the trace. This is the only use of `OperatorTraceLinearityStatement`.

The operator form is the sum over $\pi$ of $b_\pi(s)\,\mathrm{twisted}(\pi, u(s), f)$. Rewriting each summand with `twist_value` gives $b_\pi(s)\,d_\pi(u(s))\,\Theta_{\pi,u(s)}(f)$, that is, the coefficient `coeff` $a(\pi,s)$ times $\Theta_{\pi,u(s)}(f)$.

For the endoscopic form the proof compares the summands for each $\pi$. On the right, $\varepsilon_\pi(u(s))\,a(\pi,s)\,\Theta_{\pi,u(s)}(f)$ is rewritten with `twist_value` as $\varepsilon_\pi(u(s))\,b_\pi(s)\,\mathrm{twisted}(\pi,u(s),f)$. `Spectrum` expands the twisted trace as $\sum_j \eta_{\pi,j}(u(s))\,\chi_{\pi,j}(f)$, and the scalars are distributed over this finite sum. On the left, each term $\lambda_{\pi,j}(s)\,\chi_{\pi,j}(f)$ is rewritten with the factorization of `descend`. Associativity then matches the two sums term by term.
