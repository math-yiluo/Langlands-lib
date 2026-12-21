# Smoothness into the archimedean group

`MatrixRealization.contMDiff_toInfinite` proves that a continuous homomorphism
from a finite-dimensional real Lie group to the archimedean adelic group is
smooth in the atlas from the infinite places. The proof uses the Library's
criterion `contMDiff_iff_places`. At each place take a closed matrix realization
of the base change, which is connected reductive. Its homomorphism on points
is continuous by closed embedding and the homeomorphism for base change.
The composite matrix homomorphism is smooth by automatic smoothness into the
units of a finite-dimensional real algebra. Matrix entries are linear functions
on the algebra, so the matrix criterion `contMDiff_iff_realizationMatrix`
proves smoothness at this place.
