# Rational local components and regular support

For a rational general linear element, localization of the adelic comparison gives the
matrix obtained by applying the completion map entrywise. On the Weil restriction,
`weilLocalComponent_of_rational` uses `generalLinearWeilAdelicLocalization` and identifies
the induced ring map on rational coefficients with their inclusion into \(K_i\otimes_K L\).
On the general linear group, `glLocalComponent_of_rational` uses the ordinary adelic projection.

The two vanishing lemmas isolate the retained finite-place factor of the factored test.
Positive points have trivial finite projection. For the Weil restriction this is used
after applying the induction map, which carries the positive points to those of the target
general linear group. A nonzero local factor therefore implies regular semisimplicity of a
local conjugate of the corresponding rational image. Conjugation preserves the
characteristic polynomial, and separability descends along the completion map. Hence a
nonregular rational image gives a zero integrand throughout the positive average.

These are the support and localization steps used in the global matching argument of
Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)*,
Duke Mathematical Journal 78 (1995), §7.7.
