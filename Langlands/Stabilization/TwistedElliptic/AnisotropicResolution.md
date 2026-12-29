# Anisotropic resolutions and rational cocharacters

`AnisotropicResolutionStatement` gives two facts for a connected reductive
group \(G\) over a number field \(F\), an automorphism \(\theta\), and a
rational quasi-semisimple point \(p\theta\). Write \(I\) for the stable
centralizer and \(C\) for the simply connected cover of the derived group
of \(I^\circ\).

* There is a `TorusResolution` of \(I\to G\) whose maximal torus
  \(S_{\rm sc}\) of \(C\) is \(F\)-anisotropic.
* If \(p\theta\) is elliptic in the sense of `IsElliptic`, then for **every**
  resolution with this anisotropy property, any \(F\)-cocharacter of \(G\)
  with image in \(S=Z_I(\operatorname{im} S_{\rm sc})\) is central in \(G\).
  The image condition is containment of subgroup functors.

This is an auxiliary formulation of the choice of anisotropic tori in the
inclusion argument of Labesse, *Stable twisted trace formula: elliptic terms*
(2004), Lemma IV.1.3, pp. 511–512. It isolates what is needed to carry
anisotropy across a common toral subgroup. The first part comes from making
the choice in `torusResolution_of_steps` using
`numberFieldAnisotropicMaximalTorus`. The second part uses the split-centre
condition in `IsElliptic` once centrality in \(I^\circ\) has been detected on
the derived cover. Neither part asserts equality of the cohomological indices.
