# A366410: dimension equals the number of ordered sine modes

`ModeCount.lean` relates the rational nullity in the Left to Solve statement to the number of ordered triples of genuine path frequencies with product two. This is the spectral counting step, preceding the cyclotomic classification.

The checker compiles with Lean v4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The upstream statement (including its original conjecture) is by Sudharsan Rajendiran. The sine basis, matrix identities and the diagonalization calculation are adapted from NOELOO6's [Apache-2.0 proof at revision 4dd0a70](https://github.com/NOELOO6/open-math-agents/blob/4dd0a70bd2810222bd907403d671da786195a470/proofs/oeis-a366410.lean). The workflow prints the axioms of the new theorem to check its independence from the unproved upstream conjecture.

With elan and sufficient disk space, reproduce locally with `lake update`, `lake exe cache get`, and `lake build ModeCount`.

## Order patterns

OrderPatterns.lean proves A366410.mode_order_patterns for three genuine path modes with eigenvalue product two. Up to permutation their normalized 2-adic weights have the values (1,0,0), (1/2,1/2,0), or (1/2,1/4,1/4). This necessary condition is one step toward the exact dimension formula.

Build both results with `lake update`, `lake exe cache get`, and `lake build ModeCount OrderPatterns`. Each theorem has a corresponding `#print axioms` in its source. Both use propext, Classical.choice and Quot.sound. The upstream conjecture in OMAStatements retains its original placeholder.

Lean source revision: f803c49ad26366824a084bfe7f1477f2afbf3b4e.
