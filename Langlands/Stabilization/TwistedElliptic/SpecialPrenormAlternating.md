# Quasi-splitness for the alternating form

Pull back the Borel from `upper_borel` along the geometric chart. If a point
has upper triangular matrix $X$, its inverse belongs to the same subgroup.
Write $Y$ for the matrix of its Galois conjugate. The alternating descent
equation gives
\[
Y=J\,{}^t\!\overline{X^{-1}}\,(-J).
\]
The inverse transpose is lower triangular, and conjugating it by the signed
antidiagonal matrix $J$ reverses the order of rows and columns. The proof
checks the six vanishing entries explicitly. This proves invariance for the
nonidentity Galois element, so `quasiSplit_of_points` gives quasi-splitness.
