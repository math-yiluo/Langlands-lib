# Transports with bijective components are bijective on classes

This module proves that a transport \(\varphi\colon D\to E\) of coefficient
complexes (`CoeffComplex.Transport`, from `CochainTransport`) induces a
bijection \(H^0(D)\to H^0(E)\) of degree-zero classes when its three
component homomorphisms \(a\colon A_D\to A_E\), \(b\colon B_D\to B_E\) and
\(c\colon C_D\to C_E\) are bijective. Only the components and the correction
maps \(U\), \(V\), \(W\) of the transport are used, not where they come from,
so the result applies to any transport, in particular to one induced by an
alignment of torus resolutions.

## Notation

A triple \((x,y,z)\) of \(D\) consists of a two-cochain
\(x\colon\Gamma\times\Gamma\to A_D\), a one-cochain \(y\colon\Gamma\to B_D\)
and an element \(z\in C_D\). The corrected map on triples,
`Transport.triples`, sends it to
\[
\bigl(\,(\sigma,\tau)\mapsto a(x(\sigma,\tau))\,U_\sigma(y(\tau))\,W_{\sigma,\tau}(z),\;
\sigma\mapsto b(y(\sigma))\,V_\sigma(z),\; c(z)\,\bigr).
\]
A triple is a cycle (`IsCycle`) when \(x\) and \(y\) are locally constant
and the three cocycle equations hold:
\[
\alpha_\sigma(x(\tau,\upsilon))\,x(\sigma,\tau\upsilon)=x(\sigma\tau,\upsilon)\,x(\sigma,\tau),\quad
\beta_\sigma(y(\tau))\,y(\sigma)=f(x(\sigma,\tau))\,y(\sigma\tau),\quad
\gamma_\sigma(z)=g(y(\sigma))\,z.
\]
`Transport.onH0` is the map that `Transport.triples` induces on cycles
modulo boundaries.

## Results

- `isLocallyConstant_U`: for a locally constant \(y\), the map
  \((\sigma,\tau)\mapsto U_\sigma(y(\tau))\) is locally constant. It combines
  local constancy of \(y\) in the second variable with that of
  \(\sigma\mapsto U_\sigma(y(\tau))\) in the first.
- `triples_injective`: if \(a\), \(b\), \(c\) are injective, so is the
  corrected map on triples. The map is triangular: its last coordinate is
  \(c(z)\), its middle coordinate is \(b(y)\) corrected by a term depending
  on \(z\) only, and its first coordinate is \(a(x)\) corrected by terms
  depending on \(y\) and \(z\) only. A triple in the kernel therefore has
  \(z=1\), then \(y=1\), then \(x=1\).
- `defect_C`, `defect_B`, `defect_A`: the corrected map carries the defect
  of each cocycle equation of \((x,y,z)\) to the defect of the same
  equation for the image triple. More precisely, the image under \(c\) of
  \(\gamma_\sigma(z)/(g(y(\sigma))\,z)\) is the corresponding quotient for
  the image; the image under \(b\) of the defect of the middle equation is
  the image's defect once the last equation holds for \((y,z)\); and the
  image under \(a\) of the defect of the first equation is the image's
  defect once the other two hold. Each is a computation in the commutative
  groups \(A_E\), \(B_E\), \(C_E\) with the compatibilities `actA`, `actB`,
  `actC`, `actU`, `actV`, `actW`, `squareF`, `squareG` of the transport,
  closed by `abel`.
- `onH0_bijective`: if \(a\), \(b\), \(c\) are bijective, then
  `Transport.onH0` is bijective.

## Proof of `onH0_bijective`

*Injectivity.* Let the class of a cycle \(\xi\) of \(D\) map to the trivial
class, so that \(\varphi(\xi)\) is the boundary of a pair
\((u',v')\in\mathrm{LC}(\Gamma,A_E)\times B_E\). Write \(v'=b(v)\) and put
\(u(\sigma)=a^{-1}(u'(\sigma)\,U_\sigma(v))\), which is locally constant.
By construction `Transport.lower u v` equals \((u',b(v))\), and the lemma
`Transport.boundary` says that the boundary of `Transport.lower u v` is the
image under the corrected map of the boundary of \((u,v)\). So the boundary
of \((u,v)\) and \(\xi\) have the same image, and they are equal by
`triples_injective`. Hence \(\xi\) is a boundary.

*Surjectivity.* Let \((t_1,t_2,z')\) be a cycle of \(E\). Define, using
inverses of the bijections \(a\), \(b\), \(c\),
\[
z=c^{-1}(z'),\qquad y(\sigma)=b^{-1}\bigl(t_2(\sigma)/V_\sigma(z)\bigr),\qquad
x(\sigma,\tau)=a^{-1}\bigl(t_1(\sigma,\tau)/(U_\sigma(y(\tau))\,W_{\sigma,\tau}(z))\bigr),
\]
so that the corrected map sends \((x,y,z)\) to \((t_1,t_2,z')\). The cochains
\(y\) and \(x\) are locally constant because \(t_1\), \(t_2\), \(V\), \(W\)
are and by `isLocallyConstant_U`. The cocycle equations for \((x,y,z)\)
follow in the order last, middle, first: in each case the defect lemma
shows that the image of the defect is the defect of the cycle
\((t_1,t_2,z')\), which is trivial, and injectivity of \(c\), \(b\) or \(a\)
gives that the defect itself is trivial. Thus \((x,y,z)\) is a cycle of
\(D\) whose class maps to the class of \((t_1,t_2,z')\).
