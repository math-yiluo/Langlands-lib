# Proof of the component expansions at a Hecke level

The theorem `levelComparison` proves `LevelComparisonStatement`. It takes the
three hypotheses `LevelSumsStatement`, `WeylRegroupingStatement` and
`EndoscopicRegroupingStatement`. It then applies them to the individual
expansions and matching data in `LevelComparison.RegularAt` and
`LevelComparison.EllipticAt`. The ordinary and twisted conclusions are proved
separately as `LevelComparison.ordinary` and `LevelComparison.twisted`, from two
general lemmas. The computation is the regrouping of the two counts in Arthur,
*The endoscopic classification of representations* (2013), §§4.3–4.4,
pp. 185–198, and Mok, *Endoscopic classification of representations of
quasi-split unitary groups*, §§5.5–5.6, pp. 117–129. The Lean argument consists
only of rewriting with these hypotheses and simplifying the coefficients.

## The two general lemmas

1. `spectralEq`. Take `R : RegularAt H J A f D l κ sign op`. The first half of
   `LevelSumsStatement` is `LevelSums.Spectral`. Applied to `R.proper`, it
   rewrites the proper remainder `H.remainder J A f` as the lifted sum
   `WeylRegrouping.lifted R.lifts R.d R.r₀ R.ε R.a`. The third conjunct of
   `WeylRegroupingStatement`, applied to `R.matchesAt`, evaluates this lifted sum
   as $|L|/\kappa/|I|\cdot\sum_x \mathrm{sign}(x)\,\mathrm{spectral}(D_x,
   \mathrm{op}_x)$. Here $L$ is the type of lifts. The field `R.count`
   replaces $|L|$ by $l$, which gives
   $$H.\mathrm{remainder}\,J\,A\,f=\frac{l}{\kappa\,|I|}\sum_{x\in I}
     \mathrm{sign}(x)\,\mathrm{spectral}(D_x,\mathrm{op}_x).$$

2. `ellipticEq`. Take `D : EllipticAt U iota value G R σ l κ z m sign endo` and
   the quotient law `SigmaQuotient σ`. The second conjunct of
   `EndoscopicRegroupingStatement`, applied to `D.matchesAt`, gives
   `EndoscopicRegrouping.lifted D.B D.L σ κ D.ε D.a` as
   $|L|/\kappa/|I|$ times the signed sum of `endoscopic σ G (R x)` evaluated on
   the translated values $s\mapsto b(mx,zs)$. As before, `D.count` replaces $|L|$
   by $l$. The proof unfolds `endoscopic`, which is a finite sum over $R_x$. It
   then replaces each $b(mx,zs)$ by $\mathrm{endo}(x,s)$ with `D.translate x s`.
   This is used only at members $s\in R_x$, as the hypothesis requires.

## The ordinary level

`ordinary` introduces the data of `LevelComparison.Ordinary` with $l=[O:H_0]$
and $\kappa=1$. The auxiliary identity `hc` states
$$\bigl([O:H_0]/1\bigr)/|I|=c,\qquad c=\texttt{classicalConstant}\ H_0\
  \psi.\mathrm{Components},\qquad I=\psi.\mathrm{Components}.$$
It is proved by unfolding `classicalConstant` ($=[O:H_0]\cdot|I|^{-1}$ in
$\mathbb Q$, cast through $\mathbb R$ to $\mathbb C$) and using
`Nat.card_eq_fintype_card`.

* Spectral identity: `spectralEq` followed by `hc`.
* Endoscopic identity: The value $s$ is first rewritten as $\mathrm{value}(e_0)$
  by the hypothesis $\mathrm{value}(e_0)=s$. The second conjunct of
  `LevelSums.Stable` (the second half of `LevelSumsStatement`) applies with
  $e_0\in U'$, $\iota(e_0)=1$ and the prediction $m$. Its input is the field
  `stable` of the elliptic datum, which is stated for
  `LevelSums.replace value e₀ m`. It identifies
  $\sum_{e\in U'}\iota_e\,\mathrm{value}(e)-\mathrm{value}(e_0)+m$ with the
  lifted sum. `ellipticEq` then applies to the constants `h.constants`. The
  quotient law it needs is the component `h.constants_spec.2.1` of
  `SigmaStatement.constants_spec`. Finally `hc` rewrites the coefficient.

## The twisted level

`twisted` builds the required `TwistedBalance.Expansion`. Its fields `weyl`,
`reps`, `elliptic`, `op`, `endo` and `value` are those of the given
`TwistedValues` datum, as are the two descent identities `regular_value` and
`elliptic_value`. Its scale is $\tfrac12\delta$, where $\delta$ is the common
sign. The two equations `scale = 1/2 * δ` and `value = D.value` then hold by
`rfl`. Two fields remain.

* `spectral_eq`. Fix a test $f$. The hypothesis gives a level $U$, a test $f_U$
  with `includeLevel fU = f`, a joint datum $d$ and three facts: the comparison
  `HeckeLevi.Comparison` with the main trace sum as $M$, the vanishing of that
  main sum at $f_U$, and a datum in `RegularAt` with $I$ a singleton, $l=1$ and
  $\kappa=2$. The sixth conjunct of the comparison at $f_U$ writes the invariant
  component (the form `HeckeParameter.form id C φ` evaluated at $f$) as the main
  sum plus `H.remainder`. After the main sum is replaced by $0$, `spectralEq`
  evaluates the remainder as $\tfrac{1}{2\cdot1}\,\delta\,
  \mathrm{spectral}(\mathrm{weyl},\mathrm{op}_f)$. `simp` reduces the
  singleton sum and reassociates the product.
* `endoscopic_eq`. Fix a test $f$ and a family $Y$ matching it. The hypothesis
  gives an `EllipticAt` datum on the finite support of $Y$, with the values
  `TwistedBalance.predicted`. The first conjunct of `LevelSums.Stable` with
  $\kappa=2$ identifies the weighted sum of predictions over the support with
  the lifted sum. `ellipticEq`, again with `h.constants_spec.2.1`, evaluates
  that sum. `simp` reduces the singleton sum to the scale times
  `endoscopic h.constants T.group reps (endo f)`.

`levelComparison` pairs the two results.
