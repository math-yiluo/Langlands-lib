# Comparing transporter differentials

`transporterDifferential` proves `TransporterDifferentialStatement` from
[`SpecialObstructionInputs`](SpecialObstructionInputs.md). For two
factorizations with the same geometric cochains $U,z,b$, any triples
solving their respective equations have equal adelic differentials.
This comparison takes place before passage to adelic classes. It retains
the geometric factors in the calculation of
[`TransporterClassAlgebra`](TransporterClassAlgebra.md).

Use the frame of [`TransporterClassConcrete`](TransporterClassConcrete.md).
Specialness gives the semi-specialness needed to construct this frame.
The equivalences `stable_iff` and `ambient_iff` transfer the equations of
`Computes` to the frame. Write $(d,w,v(t))$ for a solution. The proof
compares the three components separately.

* The first component equals $1$ by `stable_cocycle` for each solution.
* For the middle component `ambient_differential` proves
  $$
  t_T\!\left(\frac{\sigma(w_\tau) w_\sigma}
  {f(d_{\sigma,\tau})w_{\sigma\tau}}\right)
  = d_{CG}\!\left(U_{\sigma\tau}^{-1} U_\sigma \sigma(U_\tau)\right).
  $$
  Here $t_T$ includes the ambient simply connected torus and $d_{CG}$
  maps geometric points to adelic points. To compose the two residual
  conjugations, `Ad_residual` removes the central correction to each
  action. The stable equation then identifies their composite with the
  action at $\sigma\tau$ followed by conjugation by
  $t_T(f(d_{\sigma,\tau}))$. The remaining central factor acts trivially
  (`Ad_residual_mul`). Apply $\sigma$ to the ambient equation at $\tau$
  and conjugate by the residual factor at $\sigma$. Substitute this
  composite action and the ambient equations at $\sigma$ and
  $\sigma\tau$. `ambient_aux` cancels the common noncommuting factors.
  The twist defect lifts to the torus, so conjugation by $t$ fixes its
  adelic image. This gives the displayed identity. Equality of $U$ and
  injectivity of $t_T$ now give equality in the torus.
* The compatibility `P.v_spec` identifies the second arrow of the
  complex with $w\mapsto v(\mathrm{rr}(w))$. By `ambient_rr` and the
  definitions of the residual factors, the last component is
  $$
  \frac{\sigma(v(t))}{v(\mathrm{rr}(w_\sigma))v(t)}
  =\frac{v(\zeta_\sigma)}{v(\beta_\sigma)}.
  $$
  In `last_differential` the factors from the stable torus disappear
  under $v$ and the other common factors cancel in the commutative
  target. Injectivity of the torus inclusion $t_H$ identifies the lifts
  $\zeta,\beta$ for both factorizations since $z,b$ agree.

Function and product extensionality combine these equalities. In
particular the calculation requires no choice of representatives that
would make either individual differential trivial.
