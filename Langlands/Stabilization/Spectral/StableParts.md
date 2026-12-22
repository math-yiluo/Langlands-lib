# Stability at fixed spectral labels

`StablePartsStatement` is the separation argument in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, volume II, X.5.5,
p. 1213, Corollary (i), with explicit local inputs. It also gives the
converse at a fixed set of places by summing the parts.

Suppose $V$ contains the ramified set and the combination is unramified
off $V$. Under the following hypotheses a stable semi-finite combination
has stable traces at $V$ after projection to each $(\nu,c^V)$.

* `DetectedBy` says that vanishing of all the given local functionals on
  a displayed factor of a nonzero product test is equivalent to the local
  stable orbital vanishing condition. The intended infinite-place input is
  spectral detection as used in X.5.5 via [IV] 2.3. At finite places one
  may use the stable integrals when convergence holds.
* `RowPeaks` requires separating multipliers on the real-bounded Hermitian
  parameters, realized on the integrated test operators. On a nonzero
  product test the multiplied vector of irreducible character values must
  lie in the finite linear span of the vectors for transformed products.
  Each such product has unchanged finite factors and local transformations
  at infinity acting by scalars on every detecting functional. This is a
  sufficient product version of the multiplier compatibility in X.5.5.
* `OutsideInsertion` requires the operator action of an outside Hecke
  element on a nonzero product at $V$ to be realized by a test whose
  character vector is a finite linear combination of product vectors at
  enlarged sets, with the original factors at $V$ unchanged. The input
  is required only on the original products, once per Hecke element.

The spans concern all coordinates of the given spectrum simultaneously.
They allow a transform to produce several products. The local inputs are
hypotheses, including realization of the peaking multipliers and outside
operators. For zero products the trace vanishes directly. Conversely, if
a semi-finite combination has stable traces of every part at $V$, its full
trace is stable at $V$ without any of the three local hypotheses. Here all
stability tests are those of `AdelicStability`, before passage to the
invariant quotient.
