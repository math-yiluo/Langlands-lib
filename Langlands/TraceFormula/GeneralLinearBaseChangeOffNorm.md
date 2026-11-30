# Vanishing of the averaged orbital integral outside the norm image

`averagedOrbitalIntegral_eq_zero_of_not_rationalNorm` first writes the
given ordinary rational point in matrix coordinates. Regular ellipticity
descends from its finite place. A rational matrix norm would give a
rational norm-one adelic witness by `exists_relation_of_isNorm`, so
the hypothesis on the adelic norm relation excludes it.
`GeneralLinearLocalGlobalNormStatement` then supplies a place where
the local regular semisimple matrix is outside the local norm image.
This uses the contrapositive of the regular elliptic case of
Arthur–Clozel, I.1, Lemma 1.2.

For each ordinary positive translate by `a`, choose `b` with `b^l = a`
by `powHomeomorph`. The concordance of the translated factors at `S`
and of the unit factors outside `S` gives `VanishesOffNorms` at the
chosen place. `adelicOrbitalIntegral_eq_zero_of_place_offNorm` splits
off that coordinate, making the corresponding full orbital integral
zero. It uses the compatible full quotient obtained from the positive
factor and the norm-one data. The fixed-factor identity gives zero
on each norm-one slice, and Fubini gives zero for the average.
[Local-global norms](GeneralLinearLocalGlobalNormProof.md)
[Single-place vanishing](AdelicOffNormAtPlace.md)
