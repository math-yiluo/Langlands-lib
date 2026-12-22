# Existence and uniqueness of the rational quasi-semisimple part

`SemisimplePartStatement` is the first assertion of `JordanStatement`
(`Langlands.TraceFormula.GeometricKernel.Jordan`), stated over an arbitrary field of
characteristic zero instead of a number field.

It says: for every field `F : Type` of characteristic zero, every group scheme `G` over
`Spec F` with `IsConnectedReductive G`, every automorphism `θ : G ≅ G` and every rational point
`d : rationalPoints G`, there is exactly one rational point `s` with
`IsSemisimplePart θ d s`.

`IsSemisimplePart θ d s` (`Langlands.TraceFormula.GeometricKernel.Classes`) says that
`TwistedSemisimple θ s` holds, so that the twisted conjugation `x ↦ s θ(x) s⁻¹`
(`adjointAt θ s`) preserves a Borel pair after base change to an algebraic closure of `F`,
and that there is a unipotent rational point `u` (`IsUnipotentSection u`) with
`d = u * s` and `d = s * θ(u)`.

No instance hypotheses on `G` beyond `IsConnectedReductive G` appear: that predicate already
contains affineness and smoothness of `G`. No condition is put on the order of `θ`, on the
centre or elsewhere.

## Source

This is the rational Jordan decomposition in the twisted space of Labesse–Waldspurger,
*La formule des traces tordue*, `labesse-waldspurger-2012-friday-morning-seminar`, file
`1204.2888.tex`, lines 4445–4474, written in the left chart `d ↦ d δ₀` with
`θ = Ad(δ₀)`: the quasi-semisimple part of `d δ₀` is `s δ₀` and its unipotent part is `u`.
A number field is replaced by any field of characteristic zero because the argument uses
only characteristic zero.
