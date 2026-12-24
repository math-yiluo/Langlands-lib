# From matching to local transport

`leviRestriction` proves
[LeviRestrictionStatement](LeviRestriction.md), the support and
linearity steps for (9.4) of Arthur, *A stable trace formula I*.

The auxiliary change character is nonzero. Thus `support` reduces
nonvanishing of the product to nonvanishing of each normalized local
factor. The `LocalLocus.Factors.support` law and the image relation
of `LeviTarget` give exactly the simultaneous matching condition.
On this locus `factor_eq` takes the product of units to its value in
the complex numbers by the inclusion homomorphism.

If every factor were zero then the defining finite sums for all rows
would be zero. Hence a nonzero transferred test supplies a matching
tuple. At each place the tuple gives a strongly regular image in the
Levi and a witness of stable conjugacy. Local descent applied to these
witnesses gives `corresponds`.

`transfer_eq` evaluates on an arbitrary test and row, distributes scalar
multiplication over the finite sum and uses associativity of the scalar
action. The resulting equality of row functions lifts to the given
subspace by subtype extensionality. Applying the linear form there
proves the last claim.
