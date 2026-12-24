# Estimates for induction from the discrete spectrum

`ProperLevi.InducingParabolic.InducingTraceStatement` transfers one analytic
hypothesis from the Levi $M$ to its normalized induced Hilbert space at
parameter zero. The hypothesis `CanonicalDiscreteTraceClass` says that every
smooth compactly supported adelic test on $M$ acts by a trace-class operator on
its canonical discrete spectrum.

For every realization of the right action on the inducing space, every smooth
compactly supported adelic test on $G$ acts by a Hilbert–Schmidt operator and
by a trace-class operator, in each case with the vectorwise Haar integral as
its action. There also exists a `CountedDiscreteSpectrum` for the inducing
action at the smooth dimension of the induction data. These conclusions
concern the full inducing space before selection by spectral labels.

This is an analytic reduction for the proper terms in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206.
Its input is exactly the untwisted discrete trace condition in `ResidualTraceClass`.
No trace-class condition on the ambient group is needed for this transfer.
