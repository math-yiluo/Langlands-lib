# Comparing the two restricted transfers

`leviTranslation` proves [LeviTranslationStatement](LeviTranslation.md)
for the two orientations of the shift in Arthur, *A stable trace formula I*,
Lemma 9.2.

For a matching pair `ShiftPair.factor` first chooses exceptional places
for the original datum. It then chooses exceptional places for the
translated datum including the original ones outside $V$. Completeness
for the first datum persists on enlargement, so
[canonicalProduct](CanonicalProductProof.md) applies twice with the same
cutoff. Each corrected numerator is the corresponding Levi term, hence
the numerator functions agree. With this common numerator the local,
outside and adelic comparisons are exactly the inputs to
[factorProduct](FactorProductProof.md). Passing to the values of units
gives the comparison with inverse multiplier for the forward shift.

On nonmatching pairs both factors vanish by
[Restriction.support](LeviRestrictionProof.md). `Shift.transforms` now
uses `Restriction.transfer_eq` to obtain equality on tests.
Applying this argument to the inverse shift, each local character
inverts, so the resulting scalar is the product of the original
character values.
