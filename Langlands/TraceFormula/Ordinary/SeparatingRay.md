# A common truncation ray for varying labels

`IsSeparatingRay` specifies a direction in the open positive chamber.
For each member of a family and each proper standard parabolic, take any
two of that member's labels, allowing repetition. The exponential of their
mixed truncation exponent on the direction must differ from one. There
is no separation requirement between different members.

`exists_separatingRay` derives this condition for a countable family from
`StrictStepLabel` for every label at every proper parabolic. It uses the
reflection, Iwasawa and restriction data of `StrictStepLabel.mixed_negative`.
For each proper parabolic choose an omitted simple root. At the height of
its step the real part of each mixed exponent is negative. This makes its
kernel a proper real hyperplane. There are only countably many such kernels
because both the set of standard parabolics and each list of labels are
finite.

The auxiliary theorem `exists_positive_avoiding` uses coordinates in a
finite-dimensional real vector space. Each kernel is closed in those
coordinates. It has empty interior since a submodule with nonempty interior
is the whole space. The Baire category theorem gives a dense intersection
of the open complements. The chamber is open by finiteness of the set of
simple roots and contains the vector of the generic cocharacter. Choosing
a point of the dense intersection in this chamber gives the result, since
a complex exponential of modulus one has zero real part in its exponent.
