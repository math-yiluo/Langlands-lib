# The action of a twist-invariant normalizer class

`EndoscopicTorus.carries_of_normalizer_class` concerns the image \(A\) of
the full geometric torus of a model satisfying `Geometric`. If \(n\)
normalizes \(A\) and \(n^{-1}\theta(n)\in A\), conjugation by \(n\)
induces an automorphism of the conorm target satisfying `Carries`.

The proof pulls conjugation back through the injective inclusion.
The two directions of normalization give a bijection. Since
\(\theta(n)=nb\) for \(b\in A\) and \(A\) is commutative, that bijection
commutes with the twist. The same holds for its inverse. Both therefore
preserve the conorm kernel, whose points have the form
\(a\theta(a)^{-1}\) by `conorm_one_iff`.

The auxiliary `induced_equiv` uses the quotient by the kernel of a
surjective homomorphism. It factors the composite through that quotient,
proves injectivity by the kernel criterion, and obtains surjectivity from
the original bijection. Applying it to the conorm gives the automorphism.
The forward and inverse bijections witness both parts of `Carries`.
