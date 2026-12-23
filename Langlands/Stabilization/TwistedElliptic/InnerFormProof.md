# Proof of the twisted inner form statement

`Langlands.Stabilization.TwistedElliptic.twistedInnerForm` proves
[`TwistedInnerFormStatement`](InnerForm.md) at an arbitrary universe `u`. The
statement is the rational-chart case of Labesse, *Stable twisted trace formula:
elliptic terms* (2004), §III.2, pp. 498–499, Lemmas III.2.1 and III.2.2. The
module itself contains only the final assembly. The mathematics is in four
supporting modules:

- [`InnerFormTransport`](InnerFormTransport.md): `twistedInnerForm_forall`, the
  clause about every quasi-split chart \(L\) and every twisted inner form \(D\):
  bijectivity on geometric points, the two intertwining identities and the
  descent criterion (Lemma III.2.2).
- [`InnerFormCochain`](InnerFormCochain.md): `exists_closure_cochain`, the
  quasi-split inner form with its cochain, and
  `nonempty_twistedInnerForm_of_pinned`, which builds a `TwistedInnerForm` once
  the twisting automorphism and the chart origin are given.
- [`PinnedTwist`](PinnedTwist.md) and [`InnerFormPinning`](InnerFormPinning.md):
  `exists_pinnedTwist`, which chooses the twisting automorphism of the
  quasi-split group so that it preserves an \(F\)-splitting, and the chart origin.

## Notation

\(G\) is connected reductive over a field \(F\) of characteristic zero,
\(\theta\) is an automorphism of \(G\), and \(\Gamma=\operatorname{Gal}(\bar F/F)\)
with \(\bar F\) = `AlgebraicClosure F`. In the Lean names below, `H` is the
quasi-split group \(G^*\), `e : overClosure G ≅ overClosure H` is the geometric
isomorphism written \(\psi\) on the statement's page, and `ψ : H ≅ H` is the
automorphism written \(\theta^*\) there.

## The proof

After introducing \(F\), \(G\), the hypothesis `hG : IsConnectedReductive G`
and \(\theta\), the statement is a conjunction.

1. The second conjunct, for every quasi-split chart `L` and every
   `D : TwistedInnerForm θ L`, is `twistedInnerForm_forall hG θ L D`.
2. For the first conjunct, `InnerFormCochain.exists_closure_cochain hG` gives a
   quasi-split group `H` (`hH : IsQuasiSplit H`), an isomorphism `e` over
   \(\bar F\) and a locally constant `u : Gal F → Geom H` with
   \(e(\sigma g)=u_\sigma\,\sigma(e(g))\,u_\sigma^{-1}\) on geometric points.
3. `exists_pinnedTwist hH θ e u hu` gives `ψ : H ≅ H`, a point `r : Geom H`, a
   Galois-compatible pinning `d` of `H` and a pinned self-isomorphism `i` of
   `d.pinning` whose group isomorphism is the base change of `ψ`, with
   \[
     e\circ\theta_{\bar F}=\operatorname{Int}(r)\circ\psi_{\bar F}\circ e .
   \]
4. The chart is `⟨H, hH, ψ, ⟨d, i, hi⟩⟩`, and
   `InnerFormCochain.nonempty_twistedInnerForm_of_pinned` applied to
   `hH θ e u hu_cont hu ψ r ⟨d, i, hi⟩ hc` gives a twisted inner form of
   \(\theta\) for it, with origin `r` and central cochain
   \(z_\sigma=u_\sigma\,\sigma(r)\,\psi(u_\sigma)^{-1}r^{-1}\).

The proof uses no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
