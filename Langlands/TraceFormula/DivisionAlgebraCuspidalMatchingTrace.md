# Matching cuspidal restricted tests in the canonical quotient

`IsCuspidalMatchingTestPair` expresses the local conditions at the first
division place. `DivisionAlgebraTraceData.HasCuspidalMatchingTraces` applies
the full trace comparison to the restricted tests built from the data's
charts and subgroups. The remaining place supplies regular support, and the
split operator has cuspidal image.

`exists_cuspidalDivisionAlgebraTraceData` specializes the restricted product
comparison to these tests. At the two division places it checks the
pullbacks by the completed algebra charts. At a split place it checks
that the division factor is the matrix test in the split chart. The
restricted product equalities for both groups follow from
`isAdelicInfiniteFactorization_generalLinear` and
`isAdelicInfiniteFactorization_division`.
