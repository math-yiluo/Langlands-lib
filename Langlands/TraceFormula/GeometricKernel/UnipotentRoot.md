# Unipotent roots of unipotent rational points

The field in `existsUnique_unipotent_root` can lie in any universe. The matrix root calculation uses finite indices independent of the field universe.

This module proves `existsUnique_unipotent_root`: over a field `F` of characteristic zero, let
`G` be an affine group scheme of finite type over `Spec F` (`IsAffineHom G.X.hom`,
`LocallyOfFiniteType G.X.hom`) and `x` a unipotent rational point (`IsUnipotentSection x`:
`ρ(x) - 1` is nilpotent in every matrix representation `ρ`). Then for every `N > 0` there
is exactly one unipotent rational point `v` with `v ^ N = x`.

Classically `v = exp(log(x) / N)`. The proof avoids the exponential: it uses the polynomial
family `t ↦ x ^ t` of a unipotent element and specializes it at `t = 1 / N`.

## Matrix lemmas

Let `κ` be a finite type.

- `matrix_eq_of_eval_natCast`: two matrices of polynomials over `F` that agree at every
  natural number are equal (`UnipotentMatrix.polynomial_eq_zero_of_eval_natCast`, which uses
  characteristic zero).
- `isNilpotent_pow_sub_one`: if `M - 1` is nilpotent, so is `M ^ k - 1`, because
  `M ^ k - 1 = (M - 1) * (1 + M + ⋯ + M ^ (k-1))` and the factors commute.
- `mapMatrix_aeval_comp`: evaluating the substitution `t ↦ c t` at `b` is evaluating at `c b`.
- `matrix_pow_card_eq_zero`: a nilpotent square matrix over a field vanishes in the power
  `Fintype.card κ` (Cayley–Hamilton with characteristic polynomial `X ^ card κ`).
- `isNilpotent_eval_sub_one`: if every integral specialization of a polynomial matrix `Φ` is
  unipotent, then `(Φ - 1) ^ card κ` vanishes at every natural number, hence is zero, so every
  specialization is unipotent.
- `exists_powerFamily`: a unipotent matrix `U` has an invertible polynomial matrix `Ψ` with
  `Ψ(k) = U ^ k` for all natural `k` and `Ψ(1) = U`
  (`JordanComponents.exists_polynomial_unipotent_family`).
- `powerFamily_pow`: if `Ψ(k) = A ^ k` for all natural `k`, then `Ψ(c) ^ N = Ψ(N c)`. Both
  sides are polynomial in `c` and agree at the natural numbers.
- `powerFamily_eval_inv`: if `W` is unipotent and `Ψ(k) = (W ^ N) ^ k` for all natural `k`,
  then `Ψ(1 / N) = W`. The power family `Φ` of `W` satisfies `Φ(N t) = Ψ(t)` at natural
  numbers, hence identically, and `Φ(1) = W`.

## The proof of `existsUnique_unipotent_root`

Take a closed embedding `ρ : G → GL_n` (`affineLinearEmbeddingStatement`); its matrix map
on rational points is injective. Let `Ψ` be the power family of `ρ(x)`. Its specializations
at natural numbers are the points `x ^ k` of `G`, so `exists_affinePoint_of_specializations`
gives an `F[t]`-point `y` of `G` with `ρ(y) = Ψ` and `specialize k y = x ^ k`. Put
`v = specialize (1 / N) y`.

- *`v` is unipotent.* In any representation `ρ'`, `ρ'(y)` is a polynomial matrix whose
  natural specializations `ρ'(x) ^ k` are unipotent; `isNilpotent_eval_sub_one` applies.
- *`v ^ N = x`.* `ρ(v) ^ N = Ψ(1 / N) ^ N = Ψ(1) = ρ(x)` by `powerFamily_pow`.
- *Uniqueness.* If `v'` is unipotent with `v' ^ N = x`, then `Ψ(k) = (ρ(v') ^ N) ^ k`, so
  `powerFamily_eval_inv` gives `ρ(v') = Ψ(1 / N) = ρ(v)`.
