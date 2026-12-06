# Global nonzero cuspidal tests with inert cyclic-induction factors

`CyclicInductionAuxiliaryGlobalTestStatement` formalizes the choice of
auxiliary factors for the upper cuspidal trace in Henniart–Herb, §§8.3–8.4.
It takes a distinguished upper test with an open nonvanishing orbital
window, a cyclic extension and its transfer data, a supply of inert places,
and Haar measures at the finite completions. It returns a global tensor test
using the distinguished factor and two upper factors from compact matching
pairs. The two auxiliary places downstairs are distinct and avoid a prescribed
finite set and the distinguished place. The global operator on the quotient
by the positive scalar torus has cuspidal image and a nonzero trace.

The proof excludes the finite set of ramified places when choosing each
prime. Primality of the extended ideal implies uniqueness of the upper place
by maximality of nonzero prime ideals of the ring of integers. Apply
`cyclicInductionInertAuxiliaryCompletionTest` at each of the two places
and prescribe the resulting upper factors with the distinguished test in
`exists_globalTest_trace_ne_zero`. The latter keeps the three local factors
unchanged when it constructs the global tensor test. The matching conditions
of the two auxiliary factors therefore hold for the resulting tensor.
