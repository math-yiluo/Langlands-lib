# Transport of quasi-semisimple parts

The transport identities work over a field in any universe and use the matrix tests in `Classes` for unipotence.

Module `Langlands.TraceFormula.GeometricKernel.SemisimplePartTransport`.

This module shows how the notions from `Langlands.TraceFormula.GeometricKernel.Classes` change
under two kinds of transformation of a rational point of `G` over a field `F`, with a fixed
automorphism `θ : G ≅ G`. The notions are twisted semisimplicity `TwistedSemisimple θ p`, unipotence
`IsUnipotentSection u` on every matrix representation, and the quasi-semisimple part
`IsSemisimplePart θ d s` (`d = u * s = s * θ(u)` with `u` unipotent and `s` twisted semisimple).
The two transformations are:

- twisted conjugation `p ↦ x⁻¹ * p * θ(x)` by a rational point `x`;
- applying an automorphism `e : G ≅ G` of the group scheme that commutes with `θ`
  (`e.hom ≫ θ.hom = θ.hom ≫ e.hom`).

These are the standard facts that the Jordan decomposition is compatible with conjugation and
with automorphisms. Here they are derived directly from the definitions in `Classes`.

## Declarations

- `twistedSemisimple_of_adjointAt_square`: let `e : G ≅ G` satisfy
  `e.hom ≫ (adjointAt θ q).hom = (adjointAt θ p).hom ≫ e.hom`, that is, `e` intertwines the
  twisted adjoint actions `adjointAt θ p = θ ≪≫ G.innerIso p` at `p` and at `q`. Then
  `TwistedSemisimple θ p` implies `TwistedSemisimple θ q`. The proof base changes the square to the
  algebraic closure. It composes the Borel pair `(i, j)` stabilised by the twisted adjoint action
  at `p` with the base change of `e`. The new pair is again a Borel pair
  (`IsBorelSubgroup.comp_iso`, `IsMaximalTorus.comp_iso`), and the same automorphisms of `B` and
  `T` show that it is stabilised by the twisted adjoint action at `q`. The argument follows the
  private lemma `twistedSemisimple_of_square` in
  `Langlands.Stabilization.Local.GeometricWeightsProof`.
- `TwistedSemisimple.twistedConj`: twisted semisimplicity of `p` gives that of
  `x⁻¹ * p * θ(x)`. The intertwiner is `(G.innerIso x).symm`, and the square is `adjointAt_conj`
  from `Langlands.Endoscopy.SimultaneousTransfer.StableCovariance`.
- `TwistedSemisimple.map_of_comm`: if `e` commutes with `θ`, twisted semisimplicity of `p` gives
  that of `e(p)`. The intertwiner is `e` itself; the square comes from `innerIso_hom_comp`
  (`e ≫ Int(e(p)) = Int(p) ≫ e`) and the commutation with `θ`.
- `isNilpotent_units_conj`: in a ring, the conjugate `u⁻¹ a u` of a nilpotent `a` by a unit `u`
  is nilpotent, since `(u⁻¹ a u)^k = u⁻¹ a^k u`.
- `IsUnipotentSection.conj`: unipotence of `u` gives that of `x⁻¹ * u * x`. For each matrix
  representation `ρ`, `ρ(x⁻¹ u x) - 1 = ρ(x)⁻¹ (ρ(u) - 1) ρ(x)`, so the previous lemma applies.
- `IsUnipotentSection.map`: unipotence is carried along any homomorphism `f : H ⟶ G` of group
  schemes. A representation `ρ` of `G` restricts to the representation `ρ.restrict f` of `H`, with
  the same matrices (`MatrixRepresentation.rationalMatrix_restrict`).
- `IsSemisimplePart.twistedConj`: if `s` is the quasi-semisimple part of `d`, then
  `x⁻¹ * s * θ(x)` is the quasi-semisimple part of `x⁻¹ * d * θ(x)`. The unipotent part becomes
  `x⁻¹ * u * x`, and both factorisations are checked by group rewriting.
- `IsSemisimplePart.map_of_comm`: if `e` commutes with `θ` and `s` is the quasi-semisimple part of
  `d`, then `e(s)` is the quasi-semisimple part of `e(d)`, with unipotent part `e(u)`. The second
  factorisation uses `θ(e(u)) = e(θ(u))`, read off from the commutation square on points.
