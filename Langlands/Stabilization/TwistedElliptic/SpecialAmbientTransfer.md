# Inner abelianization and transfer of cocycles

`Alignment.exists_conjugator` applies the target inner laws to lift $j(A.k)y^{-1}$ modulo the center. The central factor cancels in conjugation, giving the hypothesis used by `SpecialAmbientGeometry`.

For `Alignment.Induces.inner_ab`, start from a representative $(X,t,w,U)$ in `HasInnerAb` and a homomorphism $c$ of the two simply connected covers over the ambient group. Use $cU$ as lift of the inner twisting cochain on the target. With the shift $b$ of `SpecialAmbientShift`, the new decomposition has components $c(X)b$ and $A.t(t)$. Apply `exists_cycle_of_lift` to this decomposition. The resulting class equals the given target class by `hasInnerAb_unique`. For each $\sigma$, `shift_lift` gives another lift equation with the same inputs. Uniqueness of the conjugate, cancellation and injectivity of the covering torus inclusion show that the resulting cochain is

$$
 w'_\sigma=A.b(w_\sigma)\delta_\sigma(\sigma t).
$$

`Alignment.Induces.ambient_cycle` compares the images of these cycles in the relative complexes with adelic-class coefficients. Use `toralCorrection` to extend the first correction to classes of the ambient torus. For `ToralExtension.Matches` take the stable toral cochain to be trivial. Its toral equation is the original cycle equation $\sigma t=r_R(w_\sigma)t$ projected to classes. The stable component is trivial on both sides. The displayed cochain formula gives the ambient component using `delta_wide`, and the aligned quotient square gives the last component. `Matches.onH0` now identifies the two classes under transport.
