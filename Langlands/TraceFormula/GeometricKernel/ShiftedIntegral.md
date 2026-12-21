# Shifted cutoffs on the canonical quotient

The function `shifted` evaluates `Adelic.shiftedDiagonal` at a chosen
representative in the quotient by the positive split centre and the
rational points. `shiftedIntegral` is its integral for `canonicalMeasure`.
They use the truncation data $D$, the based action, the character $\omega$,
a rational selection $s$, an adelic test $f$ and a conjugator $z$.
For $z$ in the Iwasawa compact the cutoff does not change, so this integral
equals `integrated` for every parameter.

The following results assume `D.HasExpansion b ω d` for the unshifted
kernel. The selection is the whole group or a single coarse class. These
are deductions from `GeometricKernel.Conjugation` and `TruncationPolynomial`.

* For $z$ in a compact set $U$ and $f$ supported in a fixed compact set
  $\Omega$, the tests $f^z$ are all supported in the image of
  $U\times\Omega$ by $(z,y)\mapsto z^{-1}y\theta(z)$. Apply the expansion
  hypothesis to this compact set to get one threshold. Beyond it the
  quotient diagonal for $f^z$ evaluated at $qz$ is $\omega(z)$ times
  the shifted diagonal for $f$ at any representative of $q$. Cancellation
  of this nonzero scalar proves independence of the representative.
  Right translation on the quotient preserves the canonical measure.
  It therefore transfers integrability and gives the integral identity
  $$
    J^T_s(f^z)=\omega(z)\,J^T_{s,\mathrm{shift}}(f,z).
  $$
* `shifted_continues` gives the polynomial continuation of the shifted
  integral by dividing the continuation for $f^z$ by $\omega(z)$.
  The identity for the resulting evaluations holds for every parameter.
  In particular `evaluation_conjugation` proves that conjugating a test
  by an element of the Iwasawa compact multiplies the evaluation by
  $\omega(z)$.
* `evaluation_conjugation_sum` takes a finite expansion of the shifted
  integral valid deep in the chamber, with continuations of all summands
  of degree at most $d$. Uniqueness continues this expansion to every
  parameter, retaining the factor $\omega(z)$ for the conjugated test.
  This criterion leaves the identification of the summands with Levi
  integrals as a separate mathematical input.
