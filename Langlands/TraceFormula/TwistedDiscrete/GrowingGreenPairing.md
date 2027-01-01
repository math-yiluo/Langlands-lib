# Weak frame symmetry and the rank-one boundary pairing

This is a derived step in the dimension estimate of `GrowingRankOneCount`.
It separates the use of unitarity on the automorphic quotient from the
calculation in the exterior of a rank-one truncation.

`HasFrameSecondDerivative.symm_pairing` proves that if the weak frame
Laplacians of $x,y$ are represented by $z,w$, then
$\langle z,y\rangle=\langle x,w\rangle$. Choose one directional flow
per frame vector. Each translated pairing at $s$ is the conjugate of
the reversed pairing at $-s$ by unitarity and the flow law. The weak
hypotheses give first derivatives of their sums at every point. Uniqueness
identifies these derivatives up to conjugation, reversal and a minus sign.
Differentiating again at zero cancels both minus signs. The terms from the
identity operator cancel as well.

Write $P$ for orthogonal projection to a closed complex subspace $S$ and
$T=1-P$. For extensions $e_i$ with images $z_i$, boundary vectors $b_i$
and rates $t_i$, `HasRadialTailPairing` prescribes

$$
\langle Tz_i,Te_j\rangle-\langle Te_i,Tz_j\rangle
=(\overline{t_i}-t_j)\langle b_i,b_j\rangle.
$$

`HasRadialTailPairing.green` assumes this exterior calculation, the weak
frame equations, $Pe_i=v_i$ and $Pz_i=(q-t_i^2)v_i$ for one real $q$.
Orthogonality expresses each exterior pairing as the full pairing minus
the projected one. Weak symmetry cancels the full pairings. The projected
terms give $(\overline{t_i}^{\,2}-t_j^2)\langle v_i,v_j\rangle$,
including when the rates are conjugate. `growingTruncation` adds fixed
level and negligible boundary on combinations with zero boundary vector
to obtain `HasGrowingTruncation`. Construction of the extensions and the
exterior calculation are separate hypotheses.
