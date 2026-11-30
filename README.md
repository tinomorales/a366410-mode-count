# A366410 in Lean 4

For a cubical board of side `3*n-1`, A366410 counts the dimension over the rationals of the fillings in which each cell equals the sum of its neighbours. This project formalizes parts of the dimension calculation.

| Lean theorem | Result |
| --- | --- |
| `A366410.dimension_eq_mode_count` | The dimension equals the number of ordered triples of path modes with eigenvalue product two. |
| `A366410.mode_order_patterns_refined` | Up to permutation, the normalized 2-adic weights are (1,0,0) or (1/2,1/4,1/4). Two twelfth-order roots cannot occur. |
| `A366410.reciprocal_modes_iff` | Two path eigenvalues multiply to one exactly at normalized one-based frequencies (1/2,1/2), (1/5,3/5), or (3/5,1/5). |
| `A366410.full_weight_mode_count` | For every positive n, triples containing an order-six root contribute exactly 3 if n is even plus 6 if n is divisible by 5. Both contributions apply at multiples of 10. |

For the last row, the one-based triples are all distinct permutations of (n,3n/2,3n/2) when n is even and (n,3n/5,9n/5) when 5 divides n. The remaining branch for the full dimension formula has orders 12, 24, 24.

## Reproduce

The project uses Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. With elan installed, run the following commands in the repository root.

```sh
lake update
lake exe cache get
lake build ModeCount OrderPatterns OrderTwelve ReciprocalModes
```

The source files print the axioms of the checked results. GitHub Actions compiles the Lean files and saves the proof sources and logs as a downloadable artifact.

## Credits

The upstream problem statement is by Sudharsan Rajendiran. The path diagonalization, cyclotomic realization and bounds on reciprocal algebraic integers are adapted from NOELOO6's Apache-2.0 proof at revision 4dd0a70. The original upstream conjecture retains its placeholder. The theorems above have their own axiom checks. [Upstream proof](https://github.com/NOELOO6/open-math-agents/blob/4dd0a70bd2810222bd907403d671da786195a470/proofs/oeis-a366410.lean) · [Left to Solve problem](https://lefttosolve.com/p/oeis-a366410)
