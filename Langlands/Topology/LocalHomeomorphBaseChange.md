# Base change on local-homeomorphism sites

For a topological space \(T\), `T.LocalHomeomorphOver` is the category of
local homeomorphisms \(U \to T\) with the topology `topology T` of jointly
surjective families. For any continuous map \(f : S \to T\), base change
`pullbackSiteMap f` sends \(U \to T\) to the projection
\(U \times_T S \to S\), using actual pullbacks of topological spaces.

`pullbackSiteMap_continuous f` proves that this functor is continuous
from `topology T` to `topology S`, without assuming that \(f\) is a local
homeomorphism. It preserves pullbacks, because the forgetful functors to
the slice categories over \(T\) and over \(S\) preserve and reflect
pullbacks and commute with base change. It preserves covering families: a
point of \(U \times_T S\) is a pair \((u, s)\) with the same image in \(T\).
Lift \(u\) along some member \(V \to U\) of the given jointly surjective
family to \(v \in V\). Then \((v, s)\) is a point of \(V \times_T S\) mapping
to \((u, s)\). These two properties give continuity.

`sitePushforward f R` is the resulting direct image of sheaves of
\(R\)-modules, from `topology S` to `topology T`, given by precomposition
with `pullbackSiteMap f`.
