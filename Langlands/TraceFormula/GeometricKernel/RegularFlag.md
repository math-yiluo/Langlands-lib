# Regular terms as rational centralizer integrals

`Ordinary.Truncation.Data.regularFlag` is the function of the truncation
parameter given by `Adelic.flagIntegral` at the rational point of a
regular class. The signed incidence weight uses the same truncation data
as the original modified diagonal.

`integrated_regularFlag` gives a single deep chamber for all regular
classes, admissible characters and tests for the fixed datum and based
action. The integrand on the rational stabilizer quotient has compact
support and is absolutely integrable. The sum of the norms in its
periodization also has finite integral on the rational fundamental
domain. The geometric integral of the regular class equals the flag
integral in this chamber.

The proof takes the larger of the thresholds for `exists_flagReduction`
and `integrated_regular`. The first gives convergence and unfolding for
the weighted summand. The second replaces the original integral by the
one with a rational summation kernel. Transport its canonical quotient
measure to the norm-one rational quotient and use the fundamental
domain formula. Descent for the rational diagonal and the pointwise
identity `rationalDiagonal_regular` identify the integrand there with the
periodization. Its unfolding yields the desired equality.

`regularFlag_continues` combines this equality with the polynomiality of
the original geometric integral. The latter is the polynomial continuation
of the flag integral, of degree at most the number of orbits of the simple
roots under the based action. The raw flag integral is only compared in
the deep chamber. The weight here still sums over rational flags, before
comparison with a fine Levi expansion.
