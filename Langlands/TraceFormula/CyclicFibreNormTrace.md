# Equal local traces on norm determinants in a cyclic base change fibre

Module `Langlands.TraceFormula.CyclicFibreNormTrace` combines the fibre theorem
for cyclic base change with the invariance of local traces under norm-trivial
determinant twists.

## Statements

`CyclicFibreNormTraceStatement` (universes `u`, `uV`, `uW`): let `K` and `L` be
number fields in universe `u` with `L/K` Galois with cyclic Galois group, the
adele quotient of `K` compact, `S` and `T` cuspidal operator realizations of
`GL_{r+1}` over `K` with spectral presentations `D` and `P`. Suppose the
spectral systems of `D` and `P` have the same residue-degree powers for `L`
(`Unramified.SpectralSystem.SameResidueDegreePowers L`: at almost every finite
place `p` both are defined, and for every place `w` of `L` above `p`, `w` has
ramification index one and the spectra of `D` and `P` at `p` raised to the
residue degree of `w` agree). Then at every finite place `v` at which both local
components are irreducible and admissible, for every Haar measure `μ` on
`GL_{r+1}(K_v)` and every Schwartz–Bruhat function `f` such that `det g` is a
norm from `(K_v ⊗_K L)ˣ` whenever `f g ≠ 0`, the characters of the two local
components agree on `f`. `cyclicFibreNormTrace` proves it.

`sameResidueDegreePowers_of_comp_eq` gives the hypothesis from spherical
characters: let `s` be a finite set of finite places of `K`, and for every
`p ∉ s` and every place `q` of `L` above `p` let `b p q` be an unramified base
change homomorphism (`IsUnramifiedBaseChangeHom`) of degree the residue degree
of `q`, from the spherical Hecke algebra of `GL_{r+1}(L_q)` to that of
`GL_{r+1}(K_p)`, with `q` of ramification index one. If, for almost every
finite place `p` (in each case `p ∉ s` and `p` outside the exceptional set),
`χD p` and `χP p` are the Satake characters of the spectra of `D` and `P` at
`p`, and `χD p ∘ b p q = χP p ∘ b p q` for all `p ∉ s` and `q | p`, then
the spectral systems of `D` and `P` have the same residue-degree powers for `L`.

`mem_range_tensorNorm_of_unramified`: if every place of `L` above the finite
place `v` has ramification index one, every unit of `K_v` of valuation one is
the norm of a unit of `K_v ⊗_K L`. `det_mem_range_tensorNorm_of_unramified`:
then the determinant of every element of the integral subgroup `GL_n(O_v)`
(`FiniteAdelicGL.localIntegral`) is such a norm; so the indicator of the
integral subgroup is supported on norm determinants.

`mem_range_tensorNorm_of_bijective`: if some place `q₀` of `L` above `v` has
bijective completed embedding `K_v → L_{q₀}` (as at a place that splits with
the cyclic shift action), every unit of `K_v` is the norm of a unit of
`K_v ⊗_K L`.

## Proofs

`cyclicFibreNormTrace`: the classes of `S` and `T` have the spectral systems of
`D` and `P`, so the fibre theorem `Langlands.Automorphic.Unramified.cyclicCuspidalFiber`
gives a Hecke character `χ` of `K` trivial on the norms from `L` such that the
class of `T` is the determinant twist of the class of `S` by `χ`.
`distribution_eq_of_normTrivialDeterminantTwist` then gives the equality of
local characters on test functions supported on norm determinants.

`sameResidueDegreePowers_of_comp_eq`: at a place `p` where both Satake
clauses hold, let `χ'` be the Satake character of the spectrum of `P` at `p` raised to the
residue degree `d` of `w` (`satakeCharacter`). Since `b p w` is an unramified
base change homomorphism of degree `d`, `χP p ∘ b p w = χ'`, hence also
`χD p ∘ b p w = χ'`, and `IsUnramifiedBaseChangeHom.comp_satake_eq_iff`
identifies the parameter of `χ'` with the spectrum of `D` at `p` raised to `d`.

`mem_range_tensorNorm_of_unramified`: choose a place `q₀` above `v`
(`nonempty_finitePlacesAbove`). By local class field theory for unramified
extensions (`FiniteExtension.exists_localNorm_eq_of_ramificationIdx_eq_one`),
`u` is the local norm of a unit `c` of `L_{q₀}`. Under the isomorphism
`K_v ⊗_K L ≅ ∏_{q | v} L_q` (`finiteTensorMap`, `completedTensorComparison`)
the norm is the product of the local norms (`norm_pi`), so the unit with
component `c` at `q₀` and `1` elsewhere has norm `u`.
`det_mem_range_tensorNorm_of_unramified`: an integral matrix with integral
inverse has a determinant of valuation one. `mem_range_tensorNorm_of_bijective`:
the image `c` of `u` in `L_{q₀}` has local norm `u^{[L_{q₀}:K_v]} = u`
(`FiniteExtension.localNorm_algebraMap`), and the unit with component `c` at
`q₀` and `1` elsewhere has norm `u`.

## Origin

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (Annals of Mathematics Studies 120, 1989), Chapter I, §6.3
(printed pp. 54–55): by Theorem III.3.1, the representations of `G(A)` on the
right-hand side of (6.2), those with the Hecke eigenvalues of `π` after
composition with the norm maps of Hecke algebras, are the twists `π ⊗ χ` by
characters `χ` of `K^× N(A_L^×) \ A_K^×`. Such a twist has the same trace as `π`
on functions supported on norm determinants. This module records these two
steps; it is derived content of the Library's formulation.
