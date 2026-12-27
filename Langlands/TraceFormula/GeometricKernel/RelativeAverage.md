# The lower constant term of a relative kernel

For each ordinary standard parabolic \(Q\), `Adelic.siegelRelative` multiplies
the signed relative sum of `KernelFamily` by the projected Siegel indicator
of \(Q\). This is the full summand before summing over rational translates.
It gives a common expression for comparing `kernel` with the auxiliary
periodization `rationalKernel` of `RegularKernel`.

`constantTerm_siegelRelative` assumes the indicator is invariant under
\(N_Q(\mathbb A)\), as provided in the deep chamber by `SiegelRadical`.
It takes the constant term through the finite sum. For a twisted parabolic
\(P\) containing \(Q\), the height factor is constant along the radical,
and continuity and diagonal rational parabolic invariance give integrability
on the compact radical quotient. For every other index the coefficient
vanishes. Thus the calculation needs no integrability hypothesis for
the individual terms on the full automorphic quotient.

On a regular class, `lower_average_regular` identifies the two constant
terms for each contributing index. The parabolic kernel on the diagonal is
the \(N_P\) average of the rational one by `kernel_regularClass`.
The rational kernel is continuous by local finiteness, and invariant on
the diagonal under \(N_Q(F)\). Since \(N_P\) is normal in \(N_Q\),
transitivity removes the inner average.
`constantTerm_siegelRelative_regular` combines these identities using the
stability of the coarse class. It proves equality after averaging, with
no assertion identifying the auxiliary periodization with a fine orbital
expansion.
