# Differentiation on the level test space

The integrals after splitting in Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–49, (3.14)–(3.15), involve a normalized local operator and the action of a level test. This module gives an internal criterion for the derivative estimates used to control these traces.

`TwistScalars C p z` uses the complexified Lie algebra at infinity and the Cartan frame $C$ used for the radius. It requires one Casimir with nonnegative real inverse Cartan form and parameters $\Lambda+u(p(j))$, with $u$ real linear, injective and purely imaginary in the frame. At each index $j$ an infinitesimal character with that parameter must evaluate the Casimir to $z(j)$. In finite dimension `TwistScalars.offset` applies `CasimirAxis.of_imaginary` and `exists_offset` to obtain a single real $a$ for which $|a-z(j)|\ge 1+\|p(j)\|$.

`SectionFamily.CasimirAction` assumes a linear operator $Z$ on the level test space acting on the indicated family by the scalars $z(\eta)$, with the preceding parameter condition for the relative twist coordinates. Starting with $f_0=f$, `test` takes $f_{n+1}=a f_n-Z f_n$. Linearity and the action hypothesis give $\pi_\eta(f_n)=(a-z(\eta))^n\pi_\eta(f)$ by induction.

`CasimirAction.bounds` applies `CompactModel.uniform_level` to each $f_n$. Assuming the compact model, finite inducing profiles, a polynomial growth bound on the local weight and strong measurability of the paired trace, this constructs `IntertwiningData.DerivativeBounds`. The Casimir action and these regularity conditions are inputs to this criterion.
