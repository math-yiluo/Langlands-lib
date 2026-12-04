# Constant module sheaves on the site of local homeomorphisms

Let `B` be a topological space, and let `topology B` be the Grothendieck
topology on the category `B.LocalHomeomorphOver` of local homeomorphisms
over `B` (module `Langlands.Topology.LocalHomeomorphSite`). Its covering
sieves are those whose arrows are jointly surjective. Let `R` be a
commutative ring.

## Locally constant functions

`locallyConstantPresheaf B R M` sends a local homeomorphism `U → B` to the
`R`-module of locally constant functions from its domain to `M`, with
restriction by composition.

`locallyConstantPresheaf_isSheaf` proves the sheaf condition, with sections
parametrized by an arbitrary module `E`. Given a covering sieve, choose over
each point of the domain an arrow of the sieve and a preimage point. The
compatibility of the family on pullbacks, evaluated at a point of the
pullback, shows that the value does not depend on these choices
(`value_on_arrow` in the proof). The glued function is locally constant
because a local homeomorphism maps open sets to open sets. It is linear in
the parameter because each component is linear.

`locallyConstantSheaf B R : ModuleCat R ⥤ Sheaf (topology B) (ModuleCat R)`
packages these sheaves, functorially in `M` by composing with module maps.

## Comparison with the constant sheaf

`constToLocallyConstant B R M` is the morphism from the constant presheaf with
value `M` to `locallyConstantPresheaf B R M`. It sends `m` to the constant
function `m`. It is locally injective, because a constant function on a
nonempty domain determines its value. It is locally surjective, because a
locally constant function is constant on an open neighbourhood of each point,
and the inclusion of that open is a local homeomorphism. The site has the
conservative family of points from `Langlands.Topology.LocalHomeomorphPoints`
(`isConservativeFamilyOfPoints`), and the morphism is bijective on each stalk.
Hence it becomes an isomorphism after sheafification.

`constantSheafLocallyConstantIso B R` is the resulting isomorphism of functors
`constantSheaf (topology B) (ModuleCat R) ≅ locallyConstantSheaf B R`. Each
component is the sheafified morphism followed by the sheafification counit.
Naturality in `M` follows from naturality of the counit.
