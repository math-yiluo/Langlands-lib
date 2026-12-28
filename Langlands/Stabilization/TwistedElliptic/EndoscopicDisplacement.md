# Lifting the Galois displacement

Use the two `PreIndex` objects $I,J$ and distinguish the target torus maps by primes. Write $e,b,c$ for the comparison on $T,T_{\rm sc},V$, and $f'$ for the composite of the pre-endoscopic map $i'$ with $j'$. A `Lift.Correction` supplies $Z_\sigma,V_\sigma,W_{\sigma,\tau}$ with the identities in `EndoscopicTransport`. This module derives the corresponding identities on geometric adelic points.

Define the displacement on the covering torus by

$$d_\sigma(s)=f'(Z_\sigma(s))\,V_\sigma(v(s)).$$

The definitions `d` and `dw` evaluate this formula on geometric and geometric adelic points. In `d_proj` the displacement hypothesis becomes

$$r'd_\sigma(s)=\sigma(e(\sigma^{-1}s))/e(s).$$

All expressions are represented by morphisms by `GeometricEvaluation.Represents`, including the conjugated expressions. Geometric equality therefore gives `dw_proj` and the two squares `wide_cover` and `wide_quotient`.

Two further identities follow by applying $r'$, substituting the displacement and the cover square, and cancelling the finite kernel on morphisms that agree at the unit. They are

$$d_{\sigma\tau}(s)=\sigma(d_\tau(\sigma^{-1}s))d_\sigma(s),\qquad
\sigma(b(z))=b(\sigma z)d_\sigma(r(\sigma z)).$$

Finally expand the first identity and use the hypothesis `second` to express the quotient of the three $V$ factors as $f'(W_{\sigma,\tau}(v(s)))$. In `second_d` the remaining product maps to one under $f'$. Applying `Represents.cancel` through $f'$ gives `wide_second` on geometric adeles,

$$\frac{\sigma(Z_\tau(\sigma^{-1}s)) Z_\sigma(s)}{Z_{\sigma\tau}(s)}\,W_{\sigma,\tau}(v(s))=1.$$
