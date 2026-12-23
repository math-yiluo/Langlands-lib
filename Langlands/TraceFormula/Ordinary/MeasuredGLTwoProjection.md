# The two central averages for rational GL₂

Let \(D\) be an ordinary discrete component with central character \(\zeta\).
For \(g\) on the norm-one subgroup and an unweighted trace term \(T\),
`DiscreteComponent.projectTerm` uses the classes of radius \(t\) and the
measures of \(D\) to form
\[
  P_t(T,g)=\int_{\Gamma\backslash Z^1}
      \operatorname{tr}_T(s_t,dg_D,g_z)\,\zeta(z)\,dq_D(z),
  \qquad g_z(x)=g(zx).
\]
Here \(Z^1\) denotes the kernel of the central height in the component,
\(\Gamma\) its principal subgroup, and \(dq_D\) the right invariant probability
measure. The character in this formula is restricted to the kernel.

Under `D.Estimated t g`, `projectTerm_expansion` gives integrability and the
character expansion of each term of the family. `projectTerm_congr` proves
equality term by term for two estimated lifts with equal central projections.
Indeed the characters with the prescribed central character agree on the two
lifts by quotient compatibility. Uniqueness of the sum then gives equality of
the averages. `projected_eq_terms` applies `TraceFamily.projected_eq_sum` and
splits the index into the ambient term and the pairs consisting of a proper
Levi index and a regular class.

For \(\mathrm{GL}_2/\mathbb Q\), assume `GLTwoFamilyStatement`,
`LeviHeightActionStatement`, `GLTwoCoefficientStatement`, height coordinates,
a Cartan frame, and a component whose data equal `MeasuredGLTwo.data` with
these inputs. `MeasuredGLTwo.projected` specializes the preceding sum by
`MeasuredGLTwo.proper_sum`. With \(T_G\) the main term and \(T_w\) the
proper term at `exchangeIndex`, the result is
\[
  D.\mathrm{projected}(t,g)= P_t(T_G,g)+\tfrac14 P_t(T_w,g).
\]
`MeasuredGLTwo.discreteAt` applies this to the chosen level lift of a test.
`MeasuredGLTwo.discreteAt_lift` uses `DiscreteComponent.discreteAt_eq` for
any lift with the same adelic extension. Both the chosen and replacement
lifts must satisfy the translate estimates in the latter identity. These
formulas concern the component contribution to the distribution.
