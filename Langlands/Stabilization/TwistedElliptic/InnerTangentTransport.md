# Tangent matrices after geometric transport

Let \(J\) be a group over an intermediate ring \(K\) with a homomorphism
to \(B_K\). For a further algebra \(S\), `ambientPoint` maps a point
of \(J(S)\) into \(B(S)\) by applying the homomorphism and forgetting
base change. It applies `Langlands.Ngo.Cameral.ambientPoint` to \(S\) and
then to the homomorphism. `ambientPoint_matrix` evaluates a representation
on this point by pulling it back and restricting to \(J\).

Suppose \(B\) is connected reductive over \(F\) and is identified
geometrically with \(H\). Fix a homomorphism \(I\to H\) and two
representations of \(B,H\) that intertwine on geometric points.
`intertwine_tangent` works over a common coefficient algebra \(E\) of
\(K\) and the algebraic closure of \(F\). It allows a further fixed
conjugation by an \(H\)-point over the dual numbers of \(E\). A single
invertible matrix over \(E\) then conjugates the tangent matrices
for every pair of Lie vectors of \(J,I\) whose ambient dual-number
points correspond by this transport and conjugation.

The proof applies `intertwine_algebra` over the dual numbers. Multiplying
the resulting intertwiner on the left by the matrix of the conjugating
point gives a conjugator for the two matrices \(1+\varepsilon X\)
and \(1+\varepsilon Y\). By `conjugate_matrixUnit` only the reduction
of the conjugator modulo \(\varepsilon\) matters. Indeed, the quotient
by its constant lift is itself of the form \(1+\varepsilon Z\), and
all such matrices commute since their multiplication adds the
coefficients of \(\varepsilon\). The constant lift acts by ordinary
conjugation on these coefficients. Extracting them gives the result.
