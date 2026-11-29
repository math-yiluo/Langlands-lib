# Automorphic occurrence of prescribed local division-unit factors

`divisionAutomorphicGlobalization` proves
`Langlands.TraceFormula.DivisionAutomorphicGlobalizationStatement`.
Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques* (1984), invoke prescribed occurrence with cuspidality at a place
outside the selected set in §B.1.g, printed p. 81. Their Appendix 3, printed
pp. 110–112, relates occurrence to limit multiplicities through a trace
identity on a sequence of quotients. The proof here takes a different route:
it uses a Poincaré series on the compact canonical quotient with the
prescribed finite-order scalar character, and projects the resulting vector
directly to an irreducible summand.

Choose normalized smooth matrix coefficients at the prescribed places.
On the complement, average a compactly supported bump against the inverse
of the complementary scalar character. The product of all these functions
has the desired adelic scalar character and compact support modulo
scalars. A scalar-invariant cutoff at an additional finite place then
leaves only the rational scalar class at the identity.

Periodize over rational scalar classes and descend to the canonical
automorphic quotient. The normalized function has value one at the
identity. Compactness gives a square-integrable continuous function,
and full support of the canonical measure makes its square-integrable
class nonzero. Vary one local coefficient vector at a time to obtain the
local linear maps. Right translation intertwines them because it acts on
precisely that coefficient vector. All of the maps contain the same
nonzero periodization vector in their ranges.

`canonicalCompactL2Decomposition` gives an irreducible summand with
nonzero projection of this vector via `exists_commonVectorSummand`.
Projection preserves the local intertwiners and the scalar eigenvalue
equations. Centrality and irreducibility propagate these equations to
the whole summand.
