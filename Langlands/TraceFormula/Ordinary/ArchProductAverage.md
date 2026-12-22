# Differentiating two-sided compact averages on a product of two real groups

The module `Langlands.TraceFormula.Ordinary.ArchProductAverage` shows that mixed
invariant derivatives on `G × H` commute with averages over a compact parameter space.
Here `G` and `H` carry the real reductive structures `R` and `T`. The main case is the
two-sided average

  `biAverage μ j a f (x₁, x₂) = ∫ a(m) · f(g₁ x₁ g₂, h₁ x₂ h₂) dμ(m)`,
  where `j(m) = ((g₁, g₂), (h₁, h₂))`,

for a finite Borel measure `μ` on a compact space `X`, a continuous weight
`a : C(X, ℂ)` and a continuous parameter map `j : C(X, (G × G) × (H × H))`. The module
`Langlands.TraceFormula.Ordinary.ArchProductCompactApproximation` uses this to
approximate product tests by two-factor Hecke tests. The approximation averages over
the maximal compact subgroups against weights of finite translation type, so the
derivatives of the averages must be controlled, and this module supplies that control.

All declarations live in the namespace `Langlands.TraceFormula.Ordinary.ArchProduct`.
`G` and `H` are manifolds through `R.expChartedSpace` and `T.expChartedSpace`, and Lie
groups through `R.lieGroup` and `T.lieGroup`. These are local instances, as in
`Langlands.TraceFormula.Ordinary.ArchProduct`.

## Contents

**Curves.** `contMDiff_curveDeriv`: if `f` is smooth on a manifold `P` and
`q : P × ℝ → P` is smooth, then `x ↦ d/ds f(q(x, s))|_{s=0}` is smooth.
`contMDiff_exp_smul`: `z ↦ R.exp (v z • X)` is smooth for smooth real `v`.

**Invariant derivatives as operators.** `leftFst R X`, `rightFst R X`, `leftSnd T Y` and
`rightSnd T Y` are the operators on all functions `G × H → ℂ` given by differentiating
at `s = 0` along `x₁ · exp(sX)`, `exp(sX) · x₁`, `x₂ · exp(sY)` and `exp(sY) · x₂`.
`opFst R p` and `opSnd T q` compose them along the words `p` and `q`, in the order used
by `Arch.mixed`. `first_val` and `mixed_val` identify the derivatives of the smooth
space: `(mixed R T p q F).val = opFst R p (opSnd T q F.val)`. The proof inducts on the
words and uses `opFst_swap` to move between the two factors.

**Smooth families.** For a manifold `N` modelled on a normed space,
`fam D h (x, n) = D (fun y => h (y, n)) x` applies an operator to each member of a family
`h : (G × H) × N → ℂ`. The lemmas `contMDiff_fam_leftFst`, …, `contMDiff_fam_opSnd` show
that a smooth family stays smooth under every such derivative. Each step is
`contMDiff_curveDeriv` for a curve of the form `((x₁ exp(sX), x₂), n)`.

**Averages of families.** `avg μ a j h x = ∫ a(m) h(x, j(m)) dμ(m)`. By
`Langlands.Analysis.compactManifoldVectorIntegral`, `contMDiff_avg` shows that the
average of a smooth family is smooth. `deriv_avg` computes its derivative along a smooth
curve as the average of the derivatives of the family members. From these,
`leftFst_avg`, `rightFst_avg`, `leftSnd_avg`, `rightSnd_avg`, and by induction on the
words `opFst_avg` and `opSnd_avg`, show that each derivative operator passes inside the
average: `opFst R p (avg μ a j h) = avg μ a j (fam (opFst R p) h)`.

**Two-sided averages.** `biTranslate f ((x₁, x₂), ((g₁, g₂), (h₁, h₂))) = f (g₁ x₁ g₂, h₁ x₂ h₂)`.
For smooth `f`, this is smooth on `(G × H) × ((G × G) × (H × H))`
(`contMDiff_biTranslate`). Here the products are given their product charts, and
`isManifold_self_prod` matches the product model with corners to the model of the
product vector space. The main result is `biAverage_calculus`. For a smooth `F` and a
continuous `j`:

1. for all words `p`, `q`, the kernel
   `(m, x) ↦ fam (opFst R p ∘ opSnd T q) (biTranslate F.val) (x, j m)` is jointly
   continuous;
2. for every weight `a`, the average `biAverage μ j a F.val` is smooth, and its mixed
   derivative along `p`, `q` is `x ↦ ∫ a(m) · kernel(m, x) dμ(m)`.

`fam_biTranslate_one` evaluates the kernel at the identity parameter
`((1, 1), (1, 1))`. There it is the mixed derivative `(mixed R T p q F).val` itself.
