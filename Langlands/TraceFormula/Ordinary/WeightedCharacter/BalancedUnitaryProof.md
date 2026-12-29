# Proof of the common unitary normalization

The scalar \(u(s)=(s\bar s)^{1/4}\) satisfies \(|u(s)|^2=|s|\)
by the norm formula for a real power. Thus \(u\) is nonzero off zero.
There \(s\bar s\) is on the positive real axis, where the principal
fourth root is complex analytic. Restricting scalars and composing
with \(s\mapsto s\bar s\) gives real analyticity.

In `balancedUnitary`, continuity extends the norm identity separately
for each vector. Applying it to a nonzero vector shows that \(\sigma\)
never vanishes. Hence
\[
  T_x=u(\sigma(x))A_x,\qquad
  G_x=\frac{\sigma(x)}{u(\sigma(x))}B_x
\]
have continuous columns, and the norm identity makes \(T_x\) an
isometry. To check continuity of \(T_y G_y w\) at \(x\), compare it
to \(T_y G_x w\). Their distance is \(\|G_y w-G_x w\|\), which tends
to zero, and \(T_y G_x w\) converges by continuity on the fixed vector
\(G_x w\). The composition identity on the dense set therefore gives
\(T_xG_xw=w\) everywhere. This proves surjectivity and identifies
the inverse. The specified forward map determines the equivalence
uniquely.

Finally \(|u|^2=|\sigma|\) gives the phase norm. After pullback,
analyticity of the phase and of both families of columns follows by
composition, division by nonzero scalars and scalar multiplication.
