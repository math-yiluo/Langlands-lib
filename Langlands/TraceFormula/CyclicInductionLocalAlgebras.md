# Local algebras for cyclic induction

`CyclicInductionLocalAlgebrasStatement` treats a prime-degree cyclic extension
of number fields in independent universes. At a finite place the completed
tensor either has split cyclic coordinates and all completed extensions have
degree one, or there is one upper place whose completed extension has the
full degree. At infinity, unramifiedness gives split cyclic coordinates.

Scalar extension preserves the cyclic structure. The completed tensor
comparison and `exists_cyclicProductFieldCoordinates` identify the resulting
algebra with a product of copies of one completed field, with the cyclic
generator rotating the factors and acting on the last coordinate. At finite
places, the degree of the field factor divides the prime degree. For degree
one the action on the last coordinate is trivial. For full degree the tensor
is a field, so the upper place is unique. At the unramified infinite places
the degree of the field factor is one. This gives the splitting used to
choose local tests and transfer factors.
