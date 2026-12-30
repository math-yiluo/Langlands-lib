# Choosing the cover torus and detecting central cocharacters

The theorem `anisotropicResolution` proves `AnisotropicResolutionStatement`.
It isolates two geometric ingredients of the inclusion argument in Labesse,
*Stable twisted trace formula: elliptic terms* (2004), Lemma IV.1.3,
pp. 511–512.

## The choice

`exists_anisotropicResolution` follows the construction in
`torusResolution_of_steps`. Write \(I\) for the stable centralizer.
After choosing the derived covers of \(I^\circ\) and \(G\) and lifting the
inclusion, apply `numberFieldAnisotropicMaximalTorus` to the simply connected
cover of \((I^\circ)_{\rm der}\). For this choice of \(S_{\rm sc}\),
`stableToralCentralizer` gives a closed toral subgroup \(S\) and its
centralizer \(T\), a maximal torus of \(G\) stable under the twisted adjoint
action. Take the inverse image \(T_{\rm sc}\) in the ambient derived cover
and the fppf quotient \(V=T/S\). The two maps into \(T_{\rm sc}\) and \(T\)
come from factoring through their inclusions. The composite into \(V\)
vanishes because the image of \(S_{\rm sc}\) lies in \(S\).

## The split directions

In `TorusResolution.central_of_commuting_cover_torus`, let \(\chi\) be a
cocharacter of a connected reductive group \(H\) commuting with the image
of an anisotropic maximal torus of the derived cover \(C\). The cocharacter
lifting theorem in `CoverDynamicLift` gives a cocharacter \(\psi\) of \(C\)
whose projection has the same centralizer as \(\chi\). Thus the projection
commutes with the image of the chosen torus. Pulling the centralizer back
along the derived inclusion and the central isogeny gives the centralizer
of the torus upstairs, which is the torus itself. Consequently \(\psi\)
factors through the anisotropic torus and is trivial. The common centralizer
is all of \(H\).

Now a cocharacter in \(S\) factors through \(I^\circ\) by connectedness.
Apply the preceding argument with \(H=I^\circ\). The central cocharacter
remains central in \(I\) by `isCentral_stable_of_identityComponent`, so
it factors through the split component supplied by ellipticity. That
component maps into the twisted centre, hence into the centre of \(G\).
This proves `TorusResolution.central_of_anisotropic` for any resolution
with \(S_{\rm sc}\) anisotropic.
