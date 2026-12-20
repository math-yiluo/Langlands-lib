# Character twist of inducing sections

The two complex linear maps act on scalar functions on the adelic group.
For an automorphism $\tau$ defined over $F$ and a circle-valued character
$\chi$, `packetPullback` sends $v$ to
\[
  (Uv)(g)=\chi(\tau^{-1}g)v(\tau^{-1}g).
\]
This is the source-character convention of `ProperLevi.transfer` for the
pure automorphism (both translating elements equal to the identity).

Let $Q$ be the target parabolic and use an Iwasawa compact $L$ to compute
its height. For $\nu\in X^*(Q)\otimes\mathbb R$, `shiftedSection` sends $v$
to
\[
  (T_\nu v)(g)= (Uv)(g)/\exp\langle i\nu,H_{Q,L}(g)\rangle.
\]
The formula comes from inverting `IsIwasawaCompact.parameterTwistEquiv` at
$i\nu$. If $Q=\tau P$ and the compacts correspond, factoring a transported
section at parameter $\lambda$ into a section and a height power at
$(\tau^{-1})^*\lambda+i\nu$ requires exactly this division. When the character
has nontrivial restriction to the split centre of the inducing Levi, one can
choose the shift to absorb that restriction before testing the inducing
conditions. The definition accepts any shift and imposes no automorphy,
continuity or integrability condition. It defines neither a map of completed
induced spaces nor a choice of shift.
