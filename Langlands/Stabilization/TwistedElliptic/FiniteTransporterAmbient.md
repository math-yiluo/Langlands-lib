# The ambient equation after changing the stable cochain

`change_ambient` uses the cochains of
[FiniteTransporterAlgebra](FiniteTransporterAlgebra.md) for the original
and changed data. Write them as $n$ and $m$ respectively. The cochains
$k,k'$ agree at infinity, the change in the torus point is trivial there,
and the correction to $w$ is trivial there. `ambientCochain_atInfinity`
uses specialization of lifted conjugation to conclude $m_\sigma|_v=n_\sigma|_v$
for each infinite $v$.

The translated difference $E_0^{-1}m_\sigma n_\sigma^{-1}E_0$ is locally
constant by the corresponding properties of the factors. Equality of the
right defects gives the twisted cocycle equation, and the specializations
just computed give the identity at infinity. `HasFiniteCoboundaries` is
the particular first cohomology hypothesis for the twisting cochain $U$.
Its application supplies a trivialization $V$ equal to the identity at
infinity. Thus $E=E_0V$ has the required infinite components and solves
the new ambient equation in torus-first order.
