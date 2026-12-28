# Translating a transporter by the connected stable group

This module works in the abstract frame `TransporterAlgebra.Frame` of
`TransporterClassAlgebra`. It shows that left translation by an element of the
connected stable group does not change the class represented by a factorization.
This is the step behind constancy of the class of Labesse, *Stable twisted trace
formula: elliptic terms*, §IV.2, pp. 513–514, on cosets \(I_1^*(B)\,x\).

## Frame-level operations

* `Frame.Sd s` is the endomorphism \(a\mapsto b\) of the simply connected stable cover
  \(I_{\rm sc}\) determined by lifted conjugation by \(t(s)\) for \(s\) in the stable
  torus. It exists by `LS_exists` and is unique by `LS_unique`. `Sd_mul`, `Sd_sS`,
  `Sd_act`, `Sd_inner`, `ι_Sd` and `lift_Sd` record how it is
  multiplicative in \(s\), trivial on \(S_{\rm sc}\), and Galois equivariant, and it
  matches conjugation by \(t(s)\) in the enlarged group and in the ambient cover.
* `Frame.Shift` packages a Galois action on the stable torus compatible with
  \(s_T\), a point \(k_0\) of \(I_{\rm sc}\) and a point \(s_0\) of \(S_1\) with
  locally constant orbit map. Its element is
  \(e=\iota(k_0)\,t_H(s_T(s_0))\) (`Shift.elem`).

## The translated factorization

Given a factorization `A` of a transporter \(x\), `Fact.shift` builds a factorization
of \(e\,x\). It keeps the geometric data \(U,z,b\) and replaces the ambient data by
\(X'=\mathrm{lift}(k_0)\,\mathrm{Ad}(t(s_0))(X)\) and \(t'=s_T(s_0)\,t\). The stable
cochains become
\[
  s'_\sigma=s_0\,s_\sigma\,\sigma(s_0)^{-1},\qquad
  k'_\sigma=k_0\,\mathrm{Sd}_{s_0}(k_\sigma)\,
    \mathrm{Sd}_{s'_\sigma}\bigl(\sigma(k_0)^{-1}\bigr)
\]
(`Fact.shiftS`, `Fact.shiftK`). `shift_point_eq` and `shift_discrepancy_eq` verify the
two defining equations of a factorization. Local constancy of the new cochains
(`shiftS_lc`, `shiftK_lc`) follows from that of the old ones and of
\(\sigma\mapsto\sigma(s_0)\).

## The same defect cochains

`shift_stable` and `shift_ambient` show that the defect cochains \((d,w)\) solving the
stable and ambient defect equations of `A` also solve those of `A.shift E`.
`shift_triple` shows that the resulting triple is unchanged. Thus
`shift_represents` proves that every class represented by `A` is represented
by `A.shift E`, using the very same cocycle.
