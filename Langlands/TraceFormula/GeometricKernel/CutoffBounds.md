# Compact finiteness for the twisted dual cone

`CutoffBoundsStatement` concerns the cutoff in Labesse–Waldspurger,
*La formule des traces tordue*, `labesse-waldspurger-2012-friday-morning-seminar`,
folder SHA-256 `5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 4578–4587, 4688–4697, 4726–4732 and 9513–9519.

Take a connected reductive group $G$ affine and locally of finite type over a
number field $F$ in `Type`, a maximal split torus, a generic cocharacter and
`RelativeRootReflectionData` for the torus inclusion. Let $\Delta$ be the
simple relative roots and $H$ the minimal height for an Iwasawa compact
and the indicated bijective restriction of character parameters. For any
permutation $\sigma$ of $\Delta$ and set $I$ of its orbits let $J$ be the
union of the orbits in $I$. Write $w_\beta$ for the full fundamental
weight attached to $\beta\in\Delta$.

At a parameter $p$, `TwistedParabolic.tauHat` on $H(x)-p$ tests the strict
inequalities

$$
 \frac{1}{|O|}\sum_{\beta\in O} w_\beta(H(x)-p)>0 \qquad(O\notin I).
$$

The statement asserts measurability and norm at most one for this complex
indicator, invariance under left translation by the positive split centre,
and finiteness of the set of cosets $r\in P_J(F)\backslash G(F)$ whose
chosen representatives give a nonzero cutoff at $rx$ for some $x$ in a
given compact set $C$. The analytic criterion allows any permutation.
For a twisted space the permutation comes from its action on the simple
roots. Rational parabolic descent is treated in `TwistedParabolic.CutoffStatement`.

## Origin of the bounds

Continuity of the individual weight coordinates gives measurability.
The central shift in height belongs to the root annihilator, on which all
full weights vanish, as in `Global.ArthurTruncationCentralTranslation`.
For each $\beta$, apply the ordinary `finite_cutoff_support_on_compact`
of `Global.ArthurTruncationLocalBoundedness` at parameter zero to the
maximal parabolic for $\Delta\setminus\{\beta\}$. The coordinate
$w_\beta(H(rx))$ is invariant under this rational parabolic, by
`pair_fundamentalWeight_parabolicRational_mul` and `pair_fundamentalWeight`.
Its positive values on rational translates of $C$ therefore come from
finitely many compact translates. This gives a common nonnegative upper
bound $B$ for all $w_\beta(H(rx)-p)$.

On an active coset, for $\beta\in O$ outside $J$, positivity of the orbit
sum now gives $w_\beta(H(rx)-p)>-(|O|-1)B$. Take a vector $v$ positive
on all simple roots, so each $w_\beta(v)>0$ by `fullWeight_pos_of_simple_pos`.
For sufficiently large $R$ the ordinary strict dual cutoff for $J$ at
$p-Rv$ contains the twisted active set. Ordinary compact finiteness at
that parameter gives the asserted bound. With no outside roots the
comparison has no inequalities to check.
