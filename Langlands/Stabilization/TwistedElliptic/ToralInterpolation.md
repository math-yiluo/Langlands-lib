# Interpolating finite changes of adelic cochains

`cochain_glue` interpolates equivariant, locally constant families indexed by the places and the absolute Galois group. At almost every finite place the prescribed family must agree, at all conjugate projections and for all cochain arguments, with one locally constant adelic cochain. The output agrees with the entire family.

For scalars, finite changes of a locally constant family preserve local constancy into the full product. Indeed, at each argument intersect a neighborhood on which the original family is constant with neighborhoods for the exceptional components, including the finitely many infinite places. A single finite Galois level thus suffices to factor all the conjugate data and contain the reference scalar. The descended family remains equivariant and is integral almost everywhere by `eventually_atPlace`. Interpolate it by `atPlace_glue` and pass back to absolute projections.

Apply scalar interpolation separately to each element of the affine coordinate algebra. Separation by all projections forces the results to form an algebra homomorphism and hence a point. Finally the finite-change argument in the cochain variable and separation of points give local constancy of the interpolated cochain.
