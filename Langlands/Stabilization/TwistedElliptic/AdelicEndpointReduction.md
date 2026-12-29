# A finite morphism for the twisted endpoint

The κ-orbital integral of Labesse, *Stable twisted trace formula: elliptic
terms* (2004), §V.2, p. 524, uses an adelic homogeneous space. In the
formulation of `KappaOrbitGeometry`, properness of the endpoint on that
space is one of the geometric inputs to convergence. The two propositions
here isolate a sufficient algebraic condition and the passage to the
measured adelic topology. They are internal statements motivated by this
integral and are given here without proofs.

## The algebraic condition

Fix a connected reductive group \(G\) over a number field, an automorphism
\(\theta\) and a rational quasi-semisimple twisted point \(p\). Let \(I\)
be its stable centralizer. For every torus resolution of \(I\to G\) and
every connected enlargement with \(j:G\to H\) and \(a:A\to H\),
`FiniteTwistedEndpointStatement` asks for a homogeneous quotient
\(\pi:H\to Q=H/A\) and a finite morphism \(f:Q\to G\) satisfying
\[
  f(\pi(j(x)^{-1})) = x^{-1}p\,\theta(x)
\]
on every test scheme over the field. The fibres of `HomogeneousQuotient`
are specified by \(g^{-1}h\in a(A)\). Inverting the representative
therefore gives the convention used on \(A\backslash H\) and, by
`AdelicPair.restrict_presentation`, on \(I\backslash G\). The right hand
side is `AdelicCoset.twistedConjugate`, with \(p\) pulled back to the test
scheme.

## The reduction

`AdelicEndpointReductionStatement` says that the algebraic condition
implies `AdelicEndpointProperStatement`. The conclusion applies to every
map satisfying `HasEndpoint` and every coset measure satisfying
`IsCosetTamagawa`, with the topology supplied by that measure.

The reason to use the enlargement is that its stabilizer \(A\) is
connected. This makes the open mapping theorem for smooth morphisms
with geometrically connected fibres relevant to the orbit charts on
the quotient. `AdelicQuotientPoint` relates those cosets to quotient
points by descent. Once their topologies agree, the adelic proper
mapping theorem applies to the finite morphism.
