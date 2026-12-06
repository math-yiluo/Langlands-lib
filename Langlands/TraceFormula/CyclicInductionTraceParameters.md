# Global and local parameters for the cyclic induction trace comparison

Let \(E/F\) be a cyclic extension of number fields, with generator \(\sigma\)
and degree \(l\). For a norm-kernel Hecke character \(\chi\) of \(F\),
`normKernelFinitePlaceCircle` takes the finite component \(\chi_v\) with values
in the unit circle. It uses that \(\chi^l=1\) and retains the original values
in \(\mathbb C^\times\). At a finite place \(w\) above \(v\), local norm
compatibility identifies the kernel with the image of
\(N_{E_w/F_v}\colon E_w^\times\to F_v^\times\). Restricting the adelic
determinant weight to the local group gives the composition of this circle
character with the determinant in matrix coordinates.

With the extension unramified at infinity,
`CyclicInductionTraceParametersStatement` supplies such a \(\chi\) with trivial
archimedean component and a finite set outside which \(\chi\) is unramified.
It also supplies an \(F\)-basis of \(E\) indexed by \(\mathrm{Fin}(l)\) and a
nonzero \(e_0\in E\) for which \(\sigma(e_0)=(-1)^{n(l-1)}e_0\) at the given
rank \(n\). At each unique place \(w\) above \(v\), the completed image of
\(e_0\) is nonzero and satisfies the same equation for the completed
automorphism.

The proof uses cyclic norm character existence, surjectivity of the
archimedean norm, and finite ramification of Hecke characters. It reindexes
the finite basis by the degree equality and maps the rational sign-eigenvector
equation to each completion. These are the norm-character and sign parameters
in the transfer factors of Henniart–Herb, *Automorphic induction for GL(n)
(over local non-archimedean fields)*, §§7.4 and 8.2.
