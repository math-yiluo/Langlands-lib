# Comparison of weights on the image of a test

This is an operator criterion for using local weights adapted to one test in the calculation of the weighted characters in Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–49, (3.14)–(3.15).

`WeightedOperators.AgreesAt T U f c` asks for a unitary identification $e$ carrying the action of $f$ for $T$ to the action for $U$ up to a scalar, in the convention $U(f)e=ceT(f)$. The weights must intertwine by $e$ on the range of $T(f)$. Thus the two weighted actions are conjugate up to the scalar $c$, even when $c=0$. The trace-class hypothesis on the test action and invariance under unitary conjugacy give `AgreesAt.trace`.

`OutsideData.LocalSpectrum.compatible` applies this criterion to a relative chamber family and fixed spectral operators on the full twist axis. It assumes agreement for almost every relative twist and then almost every ambient twist, with scalar given by the Fourier transform of an ambient height bump. `fibre_of_agreesAt` integrates the scalar to one. The full-axis decomposition and the relative integral formula for the chamber family then give equality for the chosen test at each class of the inducing spectrum. On the diagonal the proof uses equality of the ordinary level measures and the ordinary trace formula. The two constructions may use different height bumps.
