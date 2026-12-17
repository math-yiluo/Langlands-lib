# Specializations of the twisted discrete trace

This module states three propositions and does not prove them. Each produces, from an existing construction, the data of
[the twisted trace statements](TraceStatement.md):
a representation, a twist $U$ with `TwistCovariant`, and operators in the
bicommutant.

## CentralPullbackTwistStatement

The setting is `Langlands.Endoscopy.RationalPullback.Central`: a `Datum Γ A`, a
`Section A π` of $\pi:\Gamma\backslash G\to Q$, and a measure $\nu$ on $Q$, under
the hypotheses of `ActionStatement` (continuity of $\omega$, measurability of
$\pi$, `MeasurableSection`, `Invariant`). The unitary operators $R(x)$ and $T_d(a)$ of
`Realizes D S ν R T` realize Mœglin–Waldspurger's action on the central quotient
(*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed
pp. 1203–1204, `moeglin-waldspurger-2016-twisted-stabilization-2`). By
`ActionStatement` they satisfy $T_d(x\,a\,\theta(y))=\omega(y)\,R(x)\,T_d(a)\,R(y)$.
The statement asserts:

- $R(1)=1$ and $R(xy)=R(x)R(y)$, given as proofs `h1` and `hmul`;
- $T_d(a)=R(a)\,T_d(1)$ for all $d$ and $a$;
- $U=T_d(1)$ is a twist for the representation `representationOfUnitaryFamily R h1 hmul`,
  with the automorphism `D.θ.toMulEquiv` and the character `D.ω`:
  $R(\theta y)\,U=\omega(y)\,U\,R(y)$.

The second item takes $(x,a,y)=(a,1,1)$ in the covariance law. The third compares
$(x,a,y)=(\theta y,1,1)$ with $(x,a,y)=(1,1,y)$.

## CanonicalTwistStatement

The setting is the canonical automorphic quotient of a connected reductive group $G$
over a number field $F$. Take an automorphism $\theta$ of $G(\mathbb A_F)$ with the
hypotheses `hN`, `hC`, `hR` and `hθν` of `canonicalTwistIsometry`, which is the twist
$I_\theta:\varphi\mapsto\varphi\circ\theta^{-1}$ on
$L^2$ = `Lp ℂ 2 (canonicalMeasure F G)`. The representation is the right regular
representation `canonicalL2RightAction F G centralSplitTorusCharacter hG`. Its discrete
part `discretePart (canonicalL2RightAction F G centralSplitTorusCharacter hG)` is, by
definition, `Langlands.Global.discreteSpectrum F G hG`. The statement asserts:

- $I_\theta$ is a twist with $\omega=1$: $R(\theta g)\,I_\theta=I_\theta\,R(g)$;
- for every integrable $f$, the integrated operator $R(f)$ =
  `canonicalIntegratedAction F G hG f hf` lies in the bicommutant.

If moreover $R(f)$ restricted to the discrete spectrum has finite-dimensional range,
the statement also asserts:

- the compression of `canonicalTwistedIntegratedAction` ($R(f)\,I_\theta$) to the
  discrete spectrum is trace class;
- its trace is the sum, converging as a `HasSum`, of the traces of the compressions to
  the isotypic parts fixed by $I_\theta$;
- $R(f)$ vanishes on all but finitely many isotypic parts.

This is the finite-rank case of the twisted discrete trace for the actual discrete
spectrum. The trace-class hypothesis of `DiscreteTwistedTraceStatement` holds here,
and the sum over classes is finite. The isotypic parts are those of
`norm_canonicalL2RightAction`.

## CanonicalIdentityTwistStatement

For $\theta$ the identity (`ContinuousMulEquiv.refl`), and any proofs of the four
hypotheses, `canonicalTwistIsometry` is the identity of $L^2$. Combined with
`IdentityTwistStatement`, this is the identity-twist limit of the canonical
specialization.
