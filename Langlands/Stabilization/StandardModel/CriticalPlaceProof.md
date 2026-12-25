# Proof of the expansion at the selected place

The theorem `criticalPlace` proves `CriticalPlaceStatement`. From the hypotheses it takes the sign characters `ε` given by `LiftedPacketStatement`. It then checks the sign condition and each of the four properties of `CriticalPlace.expansion`. Every step unfolds definitions or rewrites with a hypothesis. The only computation is the final linear step in the regularity argument.

## Sign characters and the packet expansions

Apply `LiftedPacketStatement` to `OperatorTraceLinearityStatement` and the packet `V.packet`. This gives two results. The first is the central-lift criterion: the chosen lift for the triple of `(π, r)` lies in its subgroup `Z` exactly when `r = 1`. The second uses `Spectrum` and `RelativeLabels` to give characters `ε` with `V.packet.Expansions ε`. This `ε` is the witness, and `Expansions ε` is the first conjunct of the conclusion.

## `Factorizes`

The private lemma `factors` proves this. Fix a component `x`, a local test `f` at the selected place `q` and a test `g` away from `q`. The operator term of `x` is the linear form on the symmetric module that `FinitePlaceProductStatement` chooses as an extension of the product of `opHere x` and `opAway x`. Its value at `prodAt q f g` is therefore a function of these two factors. By `Realizes` they equal the contractions `atAux` and `awayAux` of the operator forms `V.op x`. Rewrite both arguments by congruence. Then `TwoPlaceProductStatement`, applied with the distinctness of `p` and `q`, turns the value into `atPlaceForm f * away g`, which is `opv x f * opw x g`. The same argument with `V.endo x` gives the endoscopic term.

## `Expands`

At the selected place, the last part of `Realizes` identifies `opv x` and `endov x` with the packet's forms `V.packet.op` and `V.packet.endo` at the local component `V.loc x`. The two expansions in `Expansions ε` at `V.loc x` give the two required sums. In `CriticalPlace.expansion` the coefficients `a` and `a'` and the basis values `Θ` are defined through `V.loc x` and its image in the R-group. The two sides are therefore definitionally equal.

## `TrivialOnlyAtOne`

In `CriticalPlace.expansion`, the predicate `trivialR` on the class of the triple of `(π, r)` says that its chosen lift lies in `Z`. By the central-lift criterion this forces `r = 1`.

## `Regular`

The private lemma `regular` proves this. Apply `CriticalComponentsStatement` to `ComponentSignsStatement`, `TorusEllipticStatement`, the parameter and the determinant data `d`. This gives a map `ρ` from raw sign vectors to components that satisfies `ReadsDeterminants`. Given finiteness of `ψ.scalars` and `Rotations d`, it also gives the ellipticity criterion: `ρ a` lies in the elliptic set exactly when `a` has a one at every doubled block.

Let `x` lie in the elliptic set of the component terms, and suppose its image `rv x` in the local R-group is trivial. The second part of `Identities` puts `x` in `ψ.ellipticSet`. Because `ψ.proj` is a quotient map, `x = ψ.proj g` for a centralizer element `g`. The last part of `ReadsDeterminants` rewrites `ψ.proj g` as `ρ` of the raw determinant vector of `g`. The ellipticity criterion then gives a one at every doubled block of that vector. So a real vector `z` fixed by the sign action satisfies $-z_j = z_j$ at every coordinate, and `linarith` gives $z_j = 0$. The action is therefore `WeylRegular`. This contradicts `KernelCondition` at `g`, whose hypothesis is exactly that `rv x` is trivial.
