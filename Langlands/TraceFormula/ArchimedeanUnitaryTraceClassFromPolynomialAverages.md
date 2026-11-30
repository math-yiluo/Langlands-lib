# Hilbert–Schmidt smoothing from compact polynomial averages

`HasRapidCompactPolynomialApproximation` bounds the difference between the integrated test operator and its left composition with compact polynomial averages. For each exponent the polynomial degrees grow at most linearly in the approximation index, and the operator-norm error decays at the prescribed power of one plus that index.

Under `HasCompactPolynomialRankBound`, the difference of consecutive approximants factors through the range of the compact average of the polynomial difference. Its rank is bounded by a polynomial of the same exponent as the original rank bound. Taking the error exponent two larger than that exponent makes the rank-weighted norms summable. The differences telescope to the desired operator less the initial finite-rank term. The Hilbert–Schmidt finite-rank series criterion applies to that sum, and adding the initial term gives the Hilbert–Schmidt operator.
