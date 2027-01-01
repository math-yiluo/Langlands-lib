# Which characters in the reference fibre come from geometric transports?

Fix the data of `ReferenceFibre`. Write $D$ for the original global datum and $D_\chi$ for the translate by a locally admissible character. `RealizesCharacter` relates $\chi$ to a geometric torus action $w$ when some global equivalence $x$ from $D$ to $D_\chi$ is paired with $w$. This is an internal comparison of Labesse (2004), IV.3, pp. 517–518, with the matrix formulation of equivalence in the setting of Kottwitz–Shelstad (1999), §§2.1 and 7.1–7.2.

`transportRatios A` is defined independently of the matrix pairing. For every geometric self-transport $(w,d)$ of the pre-index it contains the ratio
$$
 t\longmapsto \frac{\kappa(d^{-1}(\mathrm{toPre}(t)))}{\kappa_E(t)}
$$
on the torus resolution, and these ratios exhaust the set. Here $d$ is the canonical transport on the degree-zero class group, $\kappa$ is its original character and $\kappa_E$ is the character on the resolution.

## Fibres of the action relation

`mem_referenceFibre_iff_realizes` uses the alignment criterion to describe the reference fibre by existence of a realizing action. Each action determines at most one character. Indeed, if $x$ and $y$ realize the same action for $\chi$ and $\psi$, then $yx^{-1}$ centralizes the marking and identifies $D_\chi$ with $D_\psi$. The pointwise marking criterion recovers $\chi=\psi$.

Assume `P.Transports`, the two directions of transport for automorphisms. If $w$ realizes $\chi$, then `realizesCharacter_iff_mem_aut` gives
$$
 v\text{ realizes }\chi\quad\Longleftrightarrow\quad w^{-1}v\in A.\mathrm{Aut}.
$$
For the forward implication, the product of the inverse of the first realizing matrix with the second is an automorphism of the original datum. Its paired action is unique. In reverse, precompose the first matrix with a lift of the geometric automorphism. Thus the actions realizing a character in the fibre form one coset $wA.\mathrm{Aut}$.

## Geometric criterion under the arithmetic tests

Assume the arithmetic tests for the pairing against itself at the absolute level. They give `P.Transports` by the character comparison with `preCharacter` and `endoscopicTransport`. For every self-transport, the recovery theorem applied to the torus isomorphism in the root condition proves `realizes_ratio`. Its ratio passes the local tests and the action realizes it. Uniqueness identifies any character at this action with that ratio. In particular `transportRatios_subset` includes all ratios in the image of the reference fibre on forgetting local membership.

For any $w$ realizing $\chi$, `related_iff_mem_transportRatios` gives
$$
 A.I.\mathrm{Related}(A.I,w) \quad\Longleftrightarrow\quad
 \chi\in\mathrm{transportRatios}(A).
$$
The left side requires an ambient transporter, compatibility of root pairs, and a Galois discrepancy in the endoscopic Weyl group. It gives a canonical class-group transport by `endoscopicTransport`, so the ratio criterion applies. Conversely, let $v$ give a transport with ratio $\chi$. The coset calculation makes $v^{-1}w$ an automorphism, hence a transport. Composing with $v$ gives the geometric conditions at $w$.
