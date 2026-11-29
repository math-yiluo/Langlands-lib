# Completion coordinates for cyclic finite-place algebras

`localCyclicProductCompletionCoordinates` compares the cyclic product chart of
`LocalCyclicProductCoordinates` with the completed tensor product chart given
by `finiteTensorMap`. It gives a bijection between the cyclic indices and the
places above the given finite place. At each index, the cyclic coordinate is
the actual completion coordinate followed by a base-completion algebra
isomorphism to the chosen common field.

An algebra isomorphism between products of fields has this form because a
field-valued coordinate selects exactly one of the primitive idempotents.
Applying injectivity and surjectivity to the coordinate idempotents proves
that this assignment is a bijection. Applying this comparison to the two
charts gives the completed tensor statement and retains its cyclic shift,
wrap and integral order properties.
