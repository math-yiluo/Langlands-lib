# Descent of the parity test

Let $T$ be an ambient torus, $A$ the slice torus and $R=\delta(T)$ the image of the displacement in `SliceFull`. The hypothesis `Matches` says that the ambient product character of `RootParity` restricts to the slice product character of `SliceSpectrum` and is trivial on $R$. These two identities suffice to compare the tests in `WeylDisplacement.even` and `SliceSpectrum.even`.

Suppose first that the ambient character is trivial on the two-torsion of $T$. For $v\in A$ with $v^2\in R$, take a square root $y$ of $v^2$ in $R$ by taking a square root before applying the displacement. Then $v/y$ has square one. Thus the character is trivial at $v$. In particular the slice passes its own two-torsion test.

Conversely, write an ambient two-torsion point as $yw$ with $y\in R$ and $w\in A$ using `RegularSlice.decompose`. Then $w^2=y^{-2}\in R$, so triviality on the indicated slice points implies triviality on the ambient two-torsion. Finally `parity_equal` shows that the value of the slice character at a square root is independent of the chosen square root whenever the slice passes its two-torsion test.
