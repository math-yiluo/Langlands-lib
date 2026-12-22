# Grouping the discrete spectrum by simple data

`FamilyTracesStatement` constructs the ordinary pieces in Arthur, *The
Endoscopic Classification of Representations*, §5.2, pp. 264 and 267,
(5.2.7) and (5.2.11), and in Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, arXiv v5, §6.2,
pp. 161–163, (6.2.2) and the proof of (6.2.10). It keeps the coefficient
of the simple datum in both cases. Mok's display (6.2.10) omits that
coefficient from the simple sum, while the proof on p. 163 uses $1/2$.
The convention here agrees with the proof and `MokSummed.GlobalFamilies`.

## Inputs and construction

Take a `HeckeSystem.SimpleFamily` $J$ at a label $(t,c)$ and a finite set
$U$ of simple data. `Covers` requires an empty isotypic fibre at every
simple datum outside $U$. The ambient set of data can be infinite. Assume
admissibility, symmetric transfer, trace class of the selected operators,
and uniform finite support of characters on each Hecke bound. The Hecke
family and character expansion theorems and their prerequisites are
explicit implication hypotheses.

The projection onto any member whose orbital image lifts is surjective.
This conclusion applies separately to an ordinary member and a companion
member. There are models of all selected isotypic summands. Fix such
models, a member with surjective projection, and `ComponentForms` $X$
on that member's symmetric test space. The following construction works
for both series.

* `families` uses exactly the compatible families of $J$ and the indicated
  projection. Its simple indices are the elements of $U$. The unweighted
  `trace` is the trace of the operator on the selected discrete subspace,
  evaluated on the representative of the test at the simple datum. The
  weight is the Hecke comparison coefficient $\iota$.
* `expansion` groups the isotypic summands by `part`, their own simple
  datum. The coefficients are the nonnegative weights of the Hecke
  character expansion, including multiplicity. Finite multiplicity
  implies strict positivity for every summand.

The spectral side embeds the distinguished test space in the sense that
every test occurs. Its presentation by weighted characters is bounded
on family bounds. Each piece equals `J.traced` there, and the finite
sum equals the sum of `J.traced` over **all** ambient data. This gives
the spectral input before local classification in the same degree.
The comparison with the component sum, the extra companion term, and
supplementary vanishing require further results.
