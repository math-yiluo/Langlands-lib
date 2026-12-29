# Weyl representatives in a quasi-split fixed subgroup

`FixedWeylStatement` asks for a quasi-split closed subgroup of the ambient
group over the number field on which the twist acts trivially. For a given
endoscopic torus satisfying `Geometric`, the inverse image of its ambient
torus on geometric points must be a maximal torus of the subgroup. Every
member of `S.weyl` must be realized there by a geometric point inducing the
prescribed `Carries` relation. The choice can depend on the Weyl element.

`WeylLiftOfFixedStatement` says that this assertion implies
`WeylLiftStatement`. This is an internal reduction motivated by the
central decomposition of a connected reductive group. A central factor in
the subgroup lies in its maximal torus and so can be removed without
changing the action on the ambient torus. The derived factor can be
lifted to the simply connected cover.
