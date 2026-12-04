# Locally constant sections of a covering torsor

Throughout, `p : E → A` is a covering map and a group `G` acts on `E` by
homeomorphisms preserving the fibres. Any two points of a fibre are related
by a unique element of `G`, and `s : A → E` is a continuous section of `p`.
The coefficients are a representation `M : Action (ModuleCat R) G` of `G` on
an `R`-module.

`equivariantLocallyConstantSections R M` is the `R`-submodule of locally
constant functions `t : E → M.V` with `t (g • x) = M.ρ g (t x)`.

The deck coordinate of `x : E` is the unique group element carrying
`s (p x)` to `x`. It is locally constant. Near `x` with coordinate `g`, the
translated section `g • s` is a local homeomorphism onto an open set, because
`p ∘ (g • s)` is the identity and `p` is a local homeomorphism. On that open
set the coordinate is constantly `g`.

`equivariantLocallyConstantSectionsTrivialization` is the linear equivalence
with locally constant functions on `A` given by restriction along `s`. Its
inverse sends `v` to `x ↦ M.ρ g (v (p x))`, where `g` is the deck coordinate
of `x`. Equivariance of this inverse follows from the coordinate of `g • x`
being `g` times the coordinate of `x`.

If `A` is preconnected, `equivariantLocallyConstantSectionsEquiv` composes
this trivialization with evaluation at a point of `A`, which is an equivalence
because locally constant functions on a preconnected space are constant.
`equivariantLocallyConstantSectionsEquivAt` evaluates instead at an arbitrary
point `x : E`. It composes with the automorphism `M.ρ g` for the deck
coordinate `g` of `x`, and
`equivariantLocallyConstantSectionsEquivAt_apply` states that the result sends
`t` to `t x`.
