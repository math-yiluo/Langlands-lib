# Integrated right translations on a fundamental domain

`Langlands.Analysis.exists_domain_action` constructs the action on the
particular domain used to integrate a rational kernel. Let a countable
subgroup \(\Gamma\) act on a measurable group \(G\) by left translation.
Assume jointly measurable multiplication and a \(\sigma\)-finite measure
\(\mu\) invariant under both left and right translation. Let \(D\) be a
fundamental domain, \(m=\mu|_D\) finite and \(L^2(m;\mathbb C)\) separable.
The theorem gives a monoid homomorphism \(\pi\) to the bounded complex
linear operators on this Hilbert space, preserving vector norms and having
strongly measurable orbits. For each integrable complex weight \(f\) and
each vector \(\phi\), its integrated action is represented \(m\)-almost
everywhere by
\[
  x\longmapsto \int_G
    \left(\sum_{\gamma\in\Gamma} f(x^{-1}\gamma y)\right)\phi(y)\,dm(y).
\]

## Representatives and the action

Take a measurable subset of the fundamental interior equal to \(D\)
almost everywhere. Each orbit that meets this subset meets it in a unique
point. Define \(s(x)\) to be that point when it exists and \(1\) otherwise.
Countability gives measurability via a union over translates. The selector
is invariant under \(\Gamma\) everywhere, equals the identity \(m\)-almost
everywhere and belongs to the orbit of \(x\) for \(\mu\)-almost all \(x\).

For each \(g\), the map \(x\mapsto s(xg)\) preserves \(m\). Indeed, right
translation takes a fundamental domain to another such domain, and the
preimage of a measurable set under \(s\) is invariant. Its measure on the
two domains agrees. Pullback now gives the linear isometry \(\pi(g)\).
The identity and multiplication laws follow almost everywhere from the
three properties of \(s\), using measure preservation when composing
representatives. To prove strong measurability, compute the coordinates
of each orbit in a countable Hilbert basis by integrating measurable
functions. Finite sums of the corresponding basis components converge
to the orbit vector.

## Unfolding

`integratedTranslationPointwise` gives the pointwise integral of
\(f(g)\phi(s(xg))\) and its integrability for almost every \(x\).
Substitute \(y=xg\) and apply `IsFundamentalDomain.integral_eq_tsum''`
to \(f(x^{-1}y)\phi(s(y))\). Unfolding the norm shows that the sum of
integrals of norms is finite, so the sum passes inside the integral.
Invariance gives \(s(\gamma y)=s(y)\), and \(s(y)=y\) almost everywhere
on the domain. This gives the displayed kernel without any pointwise
choice of a common exceptional set for all vectors.
