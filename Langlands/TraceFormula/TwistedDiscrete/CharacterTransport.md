# Infinitesimal characters and smooth embeddings

`character_of_embedding` compares the Harish-Chandra module of a Hilbert
representation with smooth vectors in another Hilbert space. The inclusion of
representations is along a smooth group homomorphism whose tangent map is
bijective. If the images of the Harish-Chandra vectors are smooth and have
one infinitesimal character, then the Harish-Chandra module has an
infinitesimal character too.

This internal comparison uses the exponential chart identification of the
real Lie algebra and the Lie algebra isomorphism given by the tangent map.
To check compatibility of actions on real generators, `differential_compat`
pairs with an arbitrary Hilbert vector. The derivative of the resulting
scalar orbit coefficient can be computed along the exponential curve, or by
pulling back the corresponding smooth coefficient in the ambient group.
The two calculations agree by intertwining. Tensor induction extends the
comparison to the complexified Lie algebra. Induction in the universal
enveloping algebra extends it to all operators. Restricting the resulting
algebra isomorphism to the center pulls the character back, and injectivity
of the embedding gives the claimed scalar action.
