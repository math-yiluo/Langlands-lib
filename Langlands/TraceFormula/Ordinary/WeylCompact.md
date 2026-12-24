# Local compatibility and the adelic compact

At a place $v$, `IsWeylCompactAt` requires a maximal compact $K_v$ giving
Iwasawa decomposition for the minimal parabolic and satisfying
$$
 n_v\in M_0(F_v)K_v\quad(n\in N_G(T)(F)).
$$
Here $n_v$ is the image of the rational point and $M_0$ is the standard
minimal Levi. `exists_weylCompact_of_local` assumes such a compact exists
at each place and gives one adelic maximal Iwasawa compact satisfying
`HasLeviRepresentatives` from `WeylOrigin`.

## Proof

Start with the integral family from `IntegralIwasawaFamily.existenceStatement`.
Choose a lift of each element of the finite relative Weyl group. All lifts
belong to the given local compact simultaneously away from finitely many
places. A rational normalizer element differs from the lift of its class
on the left by an element of the rational torus centralizer, hence of the
minimal Levi. This proves the extra local condition almost everywhere.

Patch the family at the exceptional places by local existence. The
coordinate subgroup is compact and maximal by the compact product lift
and local maximality. Iwasawa decomposition follows by lifting a family
of local parabolic factors equal to the identity almost everywhere.
For each inverse normalizer element, `assemble_levi` applies the same
finite-support argument to the Levi factors. At places where the element
already belongs to the compact, choose the identity as its Levi factor.
These local factors lift to an adelic point of the Levi and removing it
on the left leaves a member of the coordinate subgroup.
