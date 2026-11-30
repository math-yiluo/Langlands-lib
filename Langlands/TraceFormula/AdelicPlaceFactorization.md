# Isolating one place in an adelic factorization

`Langlands.TraceFormula.adelicPlaceDecomposition` splits the actual adelic
points of an affine group scheme over a number field as the product of its
points at a chosen place and the kernel of that projection. Inserting a
local point is continuous, and its image commutes with the kernel because
their nonidentity coordinates occur at disjoint places. The inverse takes
the local coordinate and removes its insertion from the original point.

`Langlands.TraceFormula.exists_factorization_atPlace` pulls a factored test
back through this decomposition. Its first factor is the specified local
function inside the set of distinguished places and the indicator of the
integral subgroup outside that set. In the second factor the product of
local functions and the outside integrality condition both omit the chosen
place.

This is the two-factor form of the adelic test decompositions in Arthur and
Clozel, *Simple algebras, base change, and the advanced theory of the trace
formula* (1989), Chapter 1, §4, printed pp. 43–44. It isolates the place whose
orbital integral vanishes in the off-norm part of the matching argument.
[Global matching](GeneralLinearBaseChangeGlobalMatchingStatement.md)
