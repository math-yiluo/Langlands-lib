# A reduction of ambient finiteness

For a torus $U$ over a number field $F$ write $C(U)$ for `Adelic.Classes U`,
the quotient of its geometric adelic points by the diagonal geometric
points, with the action `classAction U`. The group $\Gamma$ is the absolute
Galois group of $F$. The cohomology groups use the one-term complexes of
`ConeFiniteness`.

The definition `AmbientClassInputs` collects three sufficient conditions
suggested by `finite_H0_of_quasiSection`.

1. `TorusClassH1FiniteStatement` asks for finiteness of $H^1(\Gamma,C(U))$
   for every torus over a number field.
2. `TorusClassH2TorsionFiniteStatement` asks for finiteness of
   $H^2(\Gamma,C(U))[n]$ for every such torus and each positive integer $n$.
3. `ResolutionQuasiSectionStatement` asks that the map
   $r:T_{\mathrm{sc}}\to T$ in each torus resolution over a field of
   characteristic zero have a homomorphism $g:T\to T_{\mathrm{sc}}$ with
   $g\circ r$ equal to a positive power map.

`classMap_quasiSection` evaluates the latter identity on a representative
of an adelic class. Passing to the quotient preserves powers. Equivariance
follows from `classMap_action`. For a resolution $R$, the group
`R.AmbientClassH1` is the total degree zero of `R.shiftedAmbient`, whose
terms are $C(T_{\mathrm{sc}}),C(T),1$. Thus `finite_ambientClassH1_of_inputs`
applies the cone calculation to this complex. The two tori come with their
maximal torus hypotheses in $R$.
