# The parts of the κ-orbital geometry

`KappaOrbitalStatement` (module
`Langlands.Stabilization.TwistedElliptic.KappaOrbital`) collects what the
κ-orbital integral
\[
 O^\kappa_p(f)=\int_{H^0(\mathbb A_F,I_p\backslash G)} e(I_x)\,\kappa(x)\,f(p^x)\,dx
\]
of Labesse (2004), §V.2, p. 524 needs before it can be applied to a test
function \(f\) and to its fixed-centre average \(f^0\) in Theorem V.2.1:

1. properness of the endpoint map \(x\mapsto p^x\) from the adelic coset space
   to \(G(\mathbb A_F)\);
2. properness of \((z,x)\mapsto z\,p^x\) on \(A\times H^0(\mathbb A_F,I_p\backslash G)\),
   where \(A\) is the positive θ-fixed split centre `positiveTwistedCentre θ`;
3. local constancy of the sign \(x\mapsto e(I_x)\);
4. continuity of the pairing \(x\mapsto\kappa(x)\) for every torus resolution
   and every endoscopic character \(\kappa\);
5. continuity, compact support and integrability of the integrands for \(f\)
   and for \(f^0=\)`fixedAverage dz f` (the predicate `Kappa.Good`).

Items 1–3 are the three components of `Kappa.Geometry`. This file states
items 1–4 as separate propositions and states that, with the regularity of the
computed coset measures, they imply the whole statement. It states these
propositions and proves none of them.

## The four parts

Each part is quantified exactly as `KappaOrbitalStatement`: a number field
\(F\), a connected reductive \(G\) over \(F\) with an automorphism θ such that
\(1\) is θ-quasi-semisimple and θ is split regular (`SplitRegular θ`), a
rational elliptic point \(p\), and a coset measure `dx` normalized by
`IsCosetTamagawa`. The topology on the coset space is the one carried by `dx`.

- `KappaEndpointProperStatement`: `IsProperMap (Kappa.endpoint p)` (item 1).
- `KappaCentreProperStatement`: the map
  `fun t : positiveTwistedCentre θ × Kappa.Space p => t.1.val * Kappa.endpoint p t.2`
  is proper (item 2).
- `KappaSignStatement`: `IsLocallyConstant (Kappa.sign p)` (item 3).
- `KappaPairingStatement`: `Continuous (Kappa.pairing p R κ)` for every
  `R : Kappa.Resolution p` and `κ : R.K` (item 4).

Each part is one conjunct of `KappaOrbitalStatement`, so each follows at once
from it; none of them adds a hypothesis or strengthens a conclusion.

Mathematically these facts rest on the geometry of twisted conjugacy over the
adeles. Items 1 and 2 come from the closedness of the twisted class of a
quasi-semisimple element and the comparison of that class with the quotient by
the centralizer; item 2 also uses split regularity to bound the centre
variable. Item 3 comes from the invariance of the local Kottwitz signs under
local conjugation, and item 4 from the continuity of abelianization on the
adelic coset space.

## The reduction

`KappaOrbitalReductionStatement` is the implication
\[
\texttt{HomogeneousMeasureStatement}\to(1)\to(2)\to(3)\to(4)\to
\texttt{KappaOrbitalStatement}.
\]
`HomogeneousMeasureStatement` (module
`Langlands.Stabilization.TwistedElliptic.HomogeneousMeasure`) supplies
`dx.Regular` for a quasi-semisimple origin: the coset space is Hausdorff,
locally compact and second countable, and `dx.measure` is finite on compact
sets. What the reduction adds is item 5, the convergence of the two
κ-orbital integrals. For \(f\) it follows from properness of the endpoint
map. For \(f^0(y)=\int_A f(zy)\,dz\) it follows from item 2: the support of
\(f\) pulls back to a compact subset of \(A\times H^0(\mathbb A_F,I_p\backslash G)\),
so the integrals over \(A\) run over one fixed compact set of \(A\).

## Reference

J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math.
Jussieu 3 (2004), 473–530, §V.2.
