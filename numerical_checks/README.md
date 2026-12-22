# Numerical checks (exact integer arithmetic, Python 3)

Comments and messages in the scripts are in Italian. Run each script from this folder with
`python <name>.py`.

In the first two scripts every line that starts with `OK` is a passed check, and `FALSO` marks a failed
one. `confronto_tabella3.py` stops with an error if a check fails; its last line gives the number of
values that agree with Table 3 (44 of 44).

- `controlli.py`, six checks: the Harding cut τ(n) is the power of 2 in [n/3, 2n/3), for 2 ≤ n ≤ 10^6;
  the smaller and the larger part of the Harding split are non-decreasing in n, for n < 10^6;
  the trichotomy, for 1 ≤ a ≤ b < 600; the strict order polynomial O_T is the binomial transform
  of the history profile s_T, for the cut shapes with n < 16; the cut inequality, for n ≤ 45;
  the Harding exchange in the class Q, for 1 ≤ a ≤ b ≤ 22 (253 pairs).
- `controlli_identita.py`, six checks: the algebraic identities used in the proof (decomposition
  and product identity for the operator M, the identity behind the Harding lemma, the rotation
  identity), on random integer functions; τ(n+1) = τ(n), or n = 3τ(n) and τ(n+1) = 2τ(n), for
  4 ≤ n < 10^6; the dyadic decomposition, for k ≤ 16. It loads `controlli.py`, so it must be run
  from this folder.
- `confronto_tabella3.py`: histories counted from the definition by brute force agree with the
  recurrence for n ≤ 7; for 2 ≤ n ≤ 12 the maximum over all shapes is attained by the Harding tree,
  and for ⌈log2 n⌉ ≤ z ≤ n − 1 the 44 maxima coincide with Table 3 of Dickey and Rosenberg
  (Discrete Applied Mathematics 391 (2026) 192–203).
