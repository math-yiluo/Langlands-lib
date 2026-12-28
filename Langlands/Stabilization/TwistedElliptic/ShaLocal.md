# Evaluation of a geometric adelic coboundary

For a smooth affine group \(G\) over a number field \(F\), `ShaOne.toHasse`
embeds the kernel defined by triviality over the geometric adeles into
`NumberFieldHasseKernel F G`. This comparison follows by specialization
and the Galois description of the torsor kernel.

Take a projection \(\pi:\mathbb A_F\to L\) and an embedding
\(j:\bar F\to\bar L\) over \(F\). `ShaOne.evaluation` is the map
\[
 \bar F\otimes_F\mathbb A_F\longrightarrow\bar L,\qquad
 b\otimes a\longmapsto j(b)\pi(a).
\]
It restricts to \(j\) on the left factor. For \(\sigma\in\Gamma_L\)
it intertwines the action of the image of \(\sigma\) under the
decomposition homomorphism with the action of \(\sigma\). The proof
checks the two factors separately. The right factor is fixed because
its image lies in \(L\).

Thus evaluation of a witness \(x\) for the diagonal cocycle equation
\(z_\tau=x\,\tau(x)^{-1}\) gives a local coboundary. Apply this at
every finite and real place with the standard embeddings. Forgetting
local constancy is injective on cohomology because the equivalence
relation on locally constant cocycles is induced from the unrestricted
one. `numberFieldHasseKernelGalois` then identifies the resulting
classes with elements of the torsor Hasse kernel.
`ShaOne.galoisClass_toHasse` records the underlying cohomology class.

Finiteness and the subsingleton property each pass from the torsor
kernel to `ShaOne`. The embedding alone does not supply an adelic
witness for a family of local trivializations.
