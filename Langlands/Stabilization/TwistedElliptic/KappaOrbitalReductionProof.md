# Convergence of the κ-orbital integrals from the geometric parts

This file proves `kappaOrbital_of_parts : KappaOrbitalReductionStatement`
(statement in `Langlands.Stabilization.TwistedElliptic.KappaOrbitalParts`):
`HomogeneousMeasureStatement`, the properness of the endpoint map
(`KappaEndpointProperStatement`), the properness of \((z,x)\mapsto z\,p^x\) on
the positive θ-fixed split centre times the coset space
(`KappaCentreProperStatement`), the local constancy of the sign
(`KappaSignStatement`) and the continuity of the pairing
(`KappaPairingStatement`) imply `KappaOrbitalStatement`. The four parts are
the first four requirements of `KappaOrbitalStatement`; the proof supplies the
fifth, the convergence predicate `Kappa.Good` for a test function \(f\) and for
its fixed-centre average \(f^0=\)`fixedAverage dz f` (Labesse (2004), §V.2,
Theorem V.2.1).

## Two lemmas on proper maps

`Kappa.comp_of_isProperMap`: if \(e\colon X\to G(\mathbb A_F)\) is proper and
\(g\) is continuous with compact support, then \(g\circ e\) is continuous with
compact support. Continuity is that of a composite. The topological support of
\(g\circ e\) lies in \(e^{-1}(\operatorname{tsupport} g)\)
(`tsupport_comp_subset_preimage`), which is compact because \(e\) is proper,
and a closed subset of a compact set is compact.

`Kappa.integral_comp_of_isProperMap`: let \(\Phi\colon Z\times X\to Y\) be
proper, \(X\) Hausdorff and first countable, \(Z\) carrying a measure \(m\)
that is finite on compact sets (and a σ-algebra containing the open sets), and
\(g\colon Y\to\mathbb C\) continuous with compact support. Then
\(h(x)=\int_Z g(\Phi(z,x))\,dm(z)\) is continuous with compact support. The set
\(K=\Phi^{-1}(\operatorname{tsupport} g)\) is compact, hence so are its
projections \(S\subseteq Z\) and \(T\subseteq X\), and
\(g(\Phi(z,x))=0\) whenever \((z,x)\notin K\).

- *Compact support.* For \(x\notin T\) the integrand vanishes identically, so
  \(h(x)=0\); since \(T\) is compact and \(X\) is Hausdorff,
  `HasCompactSupport.intro` applies.
- *Continuity.* For every \(x\) the integrand vanishes off \(S\), so
  \(h(x)=\int_S g(\Phi(z,x))\,dm(z)\)
  (`setIntegral_eq_integral_of_forall_compl_eq_zero`). The restriction of \(m\)
  to \(S\) is finite, \(g\) is bounded by a constant \(C\)
  (`Continuous.bounded_above_of_compact_support`), and for each \(z\) the
  integrand is continuous in \(x\) because \(\Phi\) is. Dominated convergence
  with the constant bound \(C\) (`continuousAt_of_dominated`, which uses first
  countability of \(X\)) gives continuity at every point.

`Kappa.fixedAverage_comp` specializes this to \(Z\) the positive θ-fixed split
centre, \(\Phi(z,x)=z\,e(x)\) and \(m=dz\): then \(h=f^0\circ e\) by the
definition of `fixedAverage`.

The lemmas need no group or Hausdorff structure on \(G(\mathbb A_F)\): the
continuity of \((z,x)\mapsto z\,e(x)\) is part of its properness.

## The theorem

Fix the data of `KappaOrbitalStatement`. The elliptic point \(p\) is
quasi-semisimple (the first conjunct of `IsElliptic`), so
`HomogeneousMeasureStatement` gives `dx.Regular`: the coset space is
Hausdorff and second countable (hence first countable) and `dx.measure` is
finite on compact sets. The three geometric parts form `Kappa.Geometry p dx`,
and the pairing part gives continuity of `Kappa.pairing p R κ`. For a test
function \(f\), `IsTest` contains continuity and compact support of \(f\).

- For \(f\): `Kappa.comp_of_isProperMap` with the endpoint map gives continuity
  and compact support of \(f\circ\)`endpoint p`.
- For \(f^0\): a measure `dz` with `IsTwistedHaar hG θ dz` is a Haar measure,
  hence finite on compact sets, and `Kappa.fixedAverage_comp` with the
  properness of \((z,x)\mapsto z\cdot\)`endpoint p x` gives continuity and
  compact support of \(f^0\circ\)`endpoint p`.

In both cases `Kappa.good_of_pullback` (module
`Langlands.Stabilization.TwistedElliptic.KappaOrbital`) turns these, together
with `dx.Regular`, `Kappa.Geometry` and the continuity of the pairing, into
`Kappa.Good`: the integrand is the product of the locally constant sign, the
continuous pairing and the pulled-back test, so it is continuous with compact
support and therefore integrable.

## Reference

J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math.
Jussieu 3 (2004), 473–530, §V.2.
