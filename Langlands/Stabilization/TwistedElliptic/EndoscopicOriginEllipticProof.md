# Ellipticity in the adjoint chart

The marked torus controls the split centre by character extension.

`endoscopicOriginElliptic` proves `EndoscopicOriginEllipticStatement`. It supplies the ellipticity input to `endoscopicOrbital_of_parts`, in the setting of Labesse, *Stable twisted trace formula: elliptic terms* (2004), §§IV.3, V.1 and V.4. The proof uses the rational adjoint chart of the central form. The point defining that chart can be geometric in the underlying group.

## The split part of the marked torus

Write $j:T\to H$ for the marking. Every rational character of $T$ extends to $H$ by `MarkedCharacters.endoscopic_annihilator` and `MarkedCharacters.extends_of_maximalTorus`. Here ellipticity of the original torus enters through the first result.

In `central_of_extension`, let $A$ be a split component of $H$ and $B$ one of $T$. Centrality puts $A$ in the centralizer of $T$, hence in $T$ by maximality. Factor its inclusion through $f:A\to B$. The restriction of rational characters from $H$ to $A$ is injective. Every character of $B$ has a fixed nonzero multiple extending to $T$ by finite index, hence to $H$. Consequently two characters of $B$ agreeing on $A$ agree after multiplication by this index, so agree by torsion freeness. A monomorphism of split tori inducing an injection on characters is an isomorphism. Thus $B$ is central in $H$, as is the composite with $j$ of any homomorphism from a split torus to $T$.

## The geometric centralizer

Let $p$ be the linked point and $\varphi$ the chart automorphism, acting on geometric points by conjugation by $p$. The geometric adjoint automorphism at the unit is the inner automorphism defined by $p$. This identifies the full fixed groups after scalar extension. The identity component commutes with this extension, so the neutral part of the geometric centralizer lies in the base change of the rational stable centralizer $I$. The geometric stable group at $p$ is the product on points of its central and neutral parts by `StableGroupTransport.stable_points_product`. Hence a central split subtorus of $I$ commutes with this entire geometric stable group, as `central_commutes` shows.

## Transport to the marking

The link gives a group isomorphism $e$ from the marked group and a transporter $x$ with $x^{-1} p x=e(j(b))$, where $b$ is the conorm coordinate. The transported geometric maximal torus containing $p$ lies in a Borel subgroup. Conjugation by $p$ preserves both subgroups since $p$ belongs to both, proving quasi-semisimplicity.

For a central split torus of $I$ with composite inclusion $a$ into the ambient group, the defect $x\sigma(x)^{-1}$ commutes with every geometric value of $a$. Thus $x^{-1}a x$ descends to a rational morphism by `EllipticTransport.exists_conj_descent`. After applying $e^{-1}$, its geometric values centralize $j(T)$, since the marking lies in the geometric stable group at $j(b)$ and stable groups are carried to each other by conjugation and isomorphism. They therefore belong to the marking by `exists_incl_of_acts_one`. The geometric range criterion factors the morphism through $j$ over the ground field. The split-torus argument now gives ambient centrality, which is preserved on returning through $e$ and conjugation by $x$.

Finally take a split component of $I$. Its image is central and fixed by $\varphi$, hence lies in the twisted centre. Conversely every split subtorus of the twisted centre factors through $I$ and is central there, so it factors through that split component. This gives the required maximality in `IsTwistedSplitComponent`.
