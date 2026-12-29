# Cochain transport of pre-endoscopic adelic classes

`induced` proves `InducedStatement` of `EndoscopicTransportReduction`. The
construction `PreIndex.Lift.Correction.exists_induced` only needs the lift
and its correction. Goodness of the indices and the geometric relation on
the comparison impose no further conditions on this construction.

Write the source complex as
\[
 A \xrightarrow{f} S \xrightarrow{g} C,\qquad
 S=T_{\rm sc},\quad C=V,\quad f=j\circ i,\quad g=v\circ r,
\]
where \(r:S\to T\) and \(v:T\to C\). Use primes for the target.
The lift acts by \(a,b,c\) on the three terms and by \(t\) on \(T\).
Write \(Z_\sigma,V_\sigma,W_{\sigma,\tau}\) for the correction morphisms
before translating their inputs. This is the convention of `EndoscopicTransport`.

## Identities before passage to classes

For a morphism \(h\) over the algebraic closure, write
\({}^\sigma h(x)=\sigma h(\sigma^{-1}x)\). `GeometricEvaluation.Represents`
compares evaluation on geometric points with evaluation over the geometric
adeles. `Represents.conj` includes the conjugated maps in this comparison.
Thus `wide_eq` transfers equalities from geometric points, and `cancel`
also permits comparison after a map with finite kernel when the two
morphisms agree at the unit. All maps compared here preserve the unit.
This cancellation concerns morphisms from a torus and requires no
injectivity of \(f'\) or \(r'\) on adelic points.

The lift gives \(f'a=bf\) and \(g'b=cg\). `wide_pre` transfers the first
square directly, and `wide_last` composes `wide_cover` and `wide_quotient`.
The displacement of `EndoscopicDisplacement` satisfies
\[
 d_\sigma(s)=f'(Z_\sigma(s))V_\sigma(v(s)),\qquad
 {}^\sigma t(s)=t(s)r'(d_\sigma(s)).
\]
The first three action identities follow as follows.

- `wide_actA` restricts this equation to \(s=rf(x)\). Since \(gf(x)=1\),
  the \(V_\sigma\) term vanishes. The lift squares identify the two sides
  with the images of \({}^\sigma a(x)\) and \(a(x)Z_\sigma(rf(x))\) under
  \(r'f'\). Cancel through \(r'\) and then \(f'\), using `finite_r` and
  `finite_pre`.
- `wide_actB` expands `dw_cover`, which gives
  \({}^\sigma b(y)=b(y)f'(Z_\sigma(ry))V_\sigma(gy)\).
- `wide_actC` lifts a geometric point of \(C\) along \(v\) by
  `TorusResolution.geometricExact`. Applying \(v'\) to the displacement
  eliminates the \(Z_\sigma\) contribution by \(g'f'=1\) and gives
  \({}^\sigma c(z)=c(z)g'(V_\sigma(z))\).

For `wide_actU`, evaluate `wide_second` on the translated image under
\(r\) and solve for the conjugate of \(Z_\tau\). The resulting identity
before translating the input is
\[
 {}^\sigma Z_\tau(ry)=Z_{\sigma\tau}(ry)/
   \bigl(W_{\sigma,\tau}(gy)Z_\sigma(ry)\bigr).
\]
For `wide_actV`, `boundary` translates the input of `Correction.second`
back by \((\sigma\tau)^{-1}\), giving
\[
 f'W_{\sigma,\tau}=({}^\sigma V_\tau)V_\sigma/V_{\sigma\tau}.
\]
Solve for \({}^\sigma V_\tau\). For `wide_actW`, apply \(f'\) to the
identity
\[
 {}^\sigma W_{\tau,\upsilon}=
 W_{\sigma\tau,\upsilon} W_{\sigma,\tau}/W_{\sigma,\tau\upsilon}.
\]
Expanding the four images by `boundary` gives the commutative group
identity `boundary_boundary`. Cancel through \(f'\) as above.

## Passage to adelic classes

`Adelic.geometricClassMap` uses `wideTransport` and `atWide_diagonal_mem`
to descend evaluation through the quotient by diagonal geometric points.
The three maps of the lift descend directly. On representatives the other
three maps are
\[
 U_\sigma(y)=Z_\sigma(r(\sigma y)),\quad
 V^{\rm tr}_\sigma(z)=V_\sigma(\sigma z),\quad
 W^{\rm tr}_{\sigma,\tau}(z)=W_{\sigma,\tau}((\sigma\tau)z).
\]
Each orbit of a representative is locally constant by
`AdelicCoefficient.isLocallyConstant_points`. Pair the orbit map with
the locally constant correction, using continuity of multiplication in
the Galois group for the last map, then evaluate and project.

Finally quotient induction reduces both squares and all six action laws
of `CoeffComplex.Transport` to the identities on representatives. The
projection preserves multiplication and division. The six equations of
`PreIndex.Lift.Induces` hold by definition.
