# The lift after pulling back to the space of germs

Let \(R\) be a commutative ring, \(g : A \to B\) a morphism of sheaves of
\(R\)-modules on a space \(Y\) and \(s \in B(Y)\) a global section.

## Declarations

- `sectionLiftProjection g s` is the projection from the étalé space of
  `sectionLiftPresheaf g s` to \(Y\), as a morphism of topological spaces.
- `exists_pullbackSectionLift g s q`: let \(q : X \to E\) be continuous, where
  \(E\) is that étalé space, and put \(f = \pi \circ q\) with \(\pi\) the
  projection. Then some global section \(a\) of \(f^{*}A\) satisfies
  \(f^{*}(g)(a) = f^{*}(s)\). Here \(f^{*}\) is the ordinary inverse image and
  \(f^{*}(s)\) is `TopCat.Sheaf.pullbackOpenSection f B ⊤ s`.

## Proof

Each point \(x \in X\) gives a germ \(q(x)\) of a local lift of \(s\) at
\(f(x)\). Through `sectionLiftFiberEquiv` and `Langlands.DeligneFormalSpace.inverseImageStalkIso`, this is an
element of the stalk of \(f^{*}A\) at \(x\). Continuity of \(q\) into the
étalé space gives a lift \(b\) of \(s\) on an open \(U \ni f(x)\) and an open
neighbourhood \(W\) of \(x\) on which \(q\) is given by the germs of \(b\).
Pulling \(b\) back and restricting to \(W\) gives a section of \(f^{*}A\).
Its germs on \(W\) are the chosen elements, by `pullbackOpenSection_germ`.
Its image under \(f^{*}(g)\) has the germs of \(f^{*}(s)\) on \(W\), by
naturality and restriction of pulled-back sections.

The chosen stalk elements are therefore locally represented by sections. By
`exists_globalSection_of_locally_represented_germs` they glue to a global
section \(a\). The germs of \(f^{*}(g)(a)\) and of \(f^{*}(s)\) agree at every
point, so the two sections are equal.
