# Statement: self-centralizing tori of the centralizer of a semisimple element

The module `Langlands.Stabilization.StandardModel.SemisimpleCentralizerTorusStatement`
defines the proposition
`Langlands.Stabilization.StandardModel.SemisimpleCentralizerTorusCentralizerStatement`.
It states the theorem and does not prove it.

## The statement

Let `G ⊆ GL_n(ℂ)` be a subgroup that is Zariski closed (`Algebraic G`) and connected in the
classical topology. Let `s ∈ G` be semisimple, in the sense that the endomorphism
`Matrix.toLin' s` of `ℂ^n` is semisimple, and let

`H = connectedComponentIn {g | g ∈ G ∧ s * g = g * s} 1`

be the identity component of the centralizer `Z_G(s)` of `s` in `G`. Let `T` be a matrix
torus (`IsMatrixTorus T`: after a fixed conjugation, the image of a diagonal algebraic
homomorphism `(ℂˣ)^r → GL_n(ℂ)`) contained in `H` and equal to its own centralizer in `H`:
every `g ∈ H` commuting with all of `T` lies in `T`. Then `T` is its own centralizer in `G`:
every `g ∈ G` commuting with all of `T` lies in `T`.

For a Zariski-closed subgroup of `GL_n(ℂ)` the identity component in the classical
topology is the identity component in the Zariski topology, so `H` is the group
`Z_G(s)°` of the literature, and connectedness of `G` in the classical topology is
connectedness of the algebraic group `G`.

## Source

J. S. Milne, *Algebraic Groups* (2017), registered as `milne-2017-algebraic-groups`
(SHA-256 `899b0f44f3c3ccfbaf5ed1cf9c180be7a8016b1c0e9709ca0c206304e5bd1cd0`). Printed
page numbers are given; the PDF page is the printed page plus 16. Chapter 17 works with a
connected group variety `G` over an algebraically closed field.

- Theorem 17.10, printed p. 354: "Any two maximal tori in G are conjugate by an element
  of G(k)."
- Corollary 17.36, printed p. 363: "Every semisimple element s of G(k) lies in a maximal
  torus."
- Theorem 17.38, printed p. 363: "Let T be a torus in a connected group variety G. Then
  C_G(T) is connected."

The statement follows from these facts. By 17.36, `s` lies in a maximal torus `T₀` of `G`;
`T₀` is connected and commutes with `s`, so `T₀ ⊆ H`, and `T₀` is a maximal torus of `H`. A
torus of `H` containing `T` centralizes `T`, hence lies in `T`, so `T` is a maximal torus
of `H`, conjugate in `H` to `T₀` by 17.10; hence `T` is a maximal torus of `G`. The element
`s` lies in `H` and is central in `H`; it lies in the maximal torus `T₀` of `H`, hence, by
17.10, in every maximal torus of `H`, in particular in `T`. Therefore the centralizer
`C_G(T)` is contained in `Z_G(s)`; it is connected by 17.38 and contains `1`, so
`C_G(T) ⊆ H`, and `C_G(T) = C_H(T) = T`.
