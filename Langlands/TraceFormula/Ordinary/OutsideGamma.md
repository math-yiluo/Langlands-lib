# Finite order of the reciprocal Gamma factors

Passing from a completed $L$-function to an outside product in the setting of Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.10), involves the reciprocals of the factors at infinity. The following global growth estimate uses Euler's limit formula for the Gamma function as proved in Mathlib.

Squaring and using $1+x\le e^x$ gives $|1+w|\le\exp(\Re w+|w|^2)$. For the reciprocal of Euler's $n$th approximant, factor the numerator as $z\,n!\prod_{j=1}^n(1+z/j)$ and cancel $n!$. For $n\ge1$ the resulting bound is

$$
|z|\exp\left((\Re z)(H_n-\log n)+|z|^2\sum_{j=1}^n j^{-2}\right).
$$

The difference $H_n-\log n$ lies in $[0,1]$. Bounding the sum by its convergent series and $|z|$ by $\exp(|z|)$ gives a uniform bound $\exp((2+\sum_{j\ge1}j^{-2})(1+|z|)^2)$. This is `reciprocalGammaBound`. To obtain `norm_invGamma_le`, pass to the limit wherever $\Gamma(z)$ is nonzero. At the other points the reciprocal is zero, and Mathlib gives its holomorphy everywhere.

`EntireOfFiniteOrder.invGammaReal` and `invGammaComplex` combine this estimate with affine changes of variable and exponentials. `gammaBlocks` gives the result for the denominator of any finite list of shifted real and complex Gamma factors. `realCharacter` and `complexCharacter` apply the corresponding shifts for Tate factors of archimedean characters.
