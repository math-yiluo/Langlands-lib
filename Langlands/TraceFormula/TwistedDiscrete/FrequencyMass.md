# A common integrable majorant for the frequency operators

This construction separates two estimates for the Fourier coefficient in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206. The frequency estimate comes from the test alone. The summation over spectral labels also needs a comparison of rows in spectral bases.

For the compatible zero-height measure $\nu$ of a `Slice` and the normalized split test $F$, `Slice.frequencyMass` is

$$m_f(p)=\int |\widehat F(g,p)|\,d\nu(g).$$

There is one central determinant in $F$. Fubini gives integrability of $m_f$ from `FourierRegular`. For every isometric action trivial on the height lift, `Slice.integrated_eq` rewrites the operator at $p$ as integration of that action against the partial Fourier transform. The norm inequality for integrals gives $\|T_f(p)y\|\le m_f(p)\|y\|$. Precomposition by a unitary twist and orthogonal compression preserve the bound. The vector-valued integrability theorem for height-twisted operators also gives integrability of the diagonal entries.

`SpectralRows.Comparison` bounds the absolute value of each matrix row of a family by its weight times the absolute value of the corresponding row for an auxiliary family, tested on every vector. For two adelic tests $f,k$ satisfying that comparison, `Slice.traceNormEstimate_of_rows` uses $m_k$ as the common integrable frequency factor. The comparison can include rows that vanish identically. The weights must be summable within each label and across labels.

`main_traceNormEstimate_of_rows` and `proper_traceNormEstimate_of_rows` apply this argument to the actual compressions for smooth compactly supported adelic tests, using `Slice.fourierRegular_of_adelicSmooth` for each test. For the main component one assumes preservation of the positive split centre by the twist. For a proper regular class one assumes triviality of the induced action on the height lift. The spectral bases, summable weights and row comparison are hypotheses in both applications.
