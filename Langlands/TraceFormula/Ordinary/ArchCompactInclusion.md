# Smooth compact tests in the archimedean Schwartz space

`archCompactInclusion` and `archHeckeToSchwartz` realize the two continuous
linear injections
\[
 C_c^\infty(G,\zeta)\longrightarrow \mathcal C(G,\zeta),
 \qquad \mathcal H(G,\zeta)\longrightarrow \mathcal C(G,\zeta)
\]
of the models in `Archimedean`. Here compactness is modulo \(Z\), and the
second map restricts the first to the two-sided \(K\)-finite subspace.
Both maps preserve every function value. The setting is Arthur, *A stable
trace formula I*, §1, pp. 13–14. The argument below proves the inclusion
part of the compact approximation problem, related to Knapp,
*Representation Theory of Semisimple Groups*, p. 450, Proposition 12.16(a).
It does not prove density.

Let \(\pi:G\to Q\) be a continuous homomorphism between real reductive
groups with central kernel \(Z\). The weights come from Iwasawa coordinates
and Cartan length on \(Q\). For these inclusions we need neither openness
nor surjectivity of \(\pi\). The circle-valued character enters through
the transformation law, which makes its modulus one sufficient.

`Arch.support_mixed_subset` proves by induction on the two words that a
closed set containing the support also contains the support of every
mixed derivative. At any point outside the set, each defining exponential
curve starts in its open complement and the differentiated function
vanishes along the curve near zero.

Fix a compact support bound \(C\subseteq G/Z\) and an exponent \(r\geq 0\).
Choose a compact \(K\subseteq G\) whose image covers \(C\). The set \(ZK\)
is closed since \(Z\) is a closed kernel. Every mixed derivative \(D f\)
is supported there, and `IsEquivariant.mixed` gives
\(\lvert D f(zy)\rvert=\lvert D f(y)\rvert\). The weight
\(\Xi(\pi y)^{-1}(1+\sigma(\pi y))^r\) is continuous by positivity of
\(\Xi\) and nonnegativity of the length. Taking a nonnegative upper
bound \(M\) on \(K\) gives `exists_archCompact_bound`,
\[
 \nu_r(D f)\ \leq\ M\,\lVert (D f)|_K\rVert_\infty .
\]
This proves membership. Applied to a difference of functions on the same
support piece, the estimate gives convergence in each Schwartz seminorm
from compact-open convergence of the derivatives. `TestModel.continuous_iff`
then yields continuity on the locally convex inductive limit. Injectivity
follows by evaluation.
