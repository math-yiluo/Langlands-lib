# Polynomial terms in a radial eigenvalue equation

`HasEllipticImage` expresses the weak action of the identity minus a sum of squares on a smooth row. It requires smooth matrix coefficients at frequency zero and specifies the elliptic value of each coefficient by an inner product with an image vector. Write \(A x=z\) for this relation. `HasEllipticImage.pairing` proves \(\langle Ax,y\rangle=\langle x,Ay\rangle\) when the representation preserves norms. The argument reflects the two matrix coefficients by inversion and conjugation and uses `orbitD_twice_star` in each direction.

## The recurrence

For a real spectral value \(s\) and a complex rate \(r\) with \(\Re r>0\), consider the formal mode
\[
 f(t)=e^{-rt}\sum_{j\ge0} b_j t^j/j!
\]
with eventually zero coefficients. Comparing coefficients in \(Af=s f+f''\) motivates `HasRadialEigenchain`. This predicate assumes the coefficient equations
\[
  A b_j=(s+r^2)b_j-2r b_{j+1}+b_{j+2}.
\]
The results apply to any such sequence in a norm-preserving adelic representation. Identifying a radial equation for an automorphic function is a separate problem.

## Elimination of positive degrees

`HasEllipticImage.no_chain` shows that if \(Ax=a x-c y\), \(Ay=a y\), and \(c\ne0\), then \(y=0\). Otherwise `SmoothEigenrow.real` forces the scalar \(a\) to be real, and symmetry gives \(\overline c\langle y,y\rangle=0\). Applied with \(x=b_j\), \(y=b_{j+1}\), and \(c=2r\), this lowers the vanishing cutoff whenever \(b_l=0\) for \(l\ge j+2\). Induction gives `HasRadialEigenchain.vanish` for every positive degree.

The remaining coefficient is an eigenvector with image \((s+r^2)b_0\). If it is nonzero, reality of the eigenvalue forces \((\Re r)(\Im r)=0\), hence \(\Im r=0\). `eigenrow` and `sum_eq` give the real threshold \(s+(\Re r)^2\) and the pure exponential \(e^{-(\Re r)t} b_0\) for every truncation of the series containing its constant term. Both conclusions also hold for the zero sequence.
