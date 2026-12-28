# Vanishing of the spherical contribution

`sharpTwisted` proves `SharpTwistedStatement` by the argument in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
X.6.1, pp. 1221–1222.

First apply `sharpProjection` in each term of the spectral expansion.
The stable linear form evaluates to zero at a nonmatching index and
retains its original value at a matching one. This proves the
projected expansion X.6.1(1), the first assertion.

For a target with trivial sharp character the injective split pairing
identifies its parameter with the identity (`SplitCharacter.trivial`). If the target were a
torus, its dual group would be abelian. Ellipticity and `sharpTorus`
would force an empty ambient simple system and hence an ambient torus.

For the remaining nontoral targets, an ordinary lift and its adjoint
average have equal stable images. Indeed, every translate has the same
image and the average has total weight one. The elliptic restriction
of the average of a spherical lift vanishes by `sharpOrdinary`. Each
stable elliptic form therefore vanishes on the original lift as well.
Applying the spherical transfer hypothesis term by term proves
vanishing of the projected expansion. The characteristic function of
the compact is bi-invariant, giving the last assertion.
