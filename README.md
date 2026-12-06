# mathoverflow-481312

Lean 4 formalization answering
[MathOverflow question 481312](https://mathoverflow.net/questions/481312)
(posed by Dominik Kwietniak, October 2024) in the affirmative: there exists a
minimal topological dynamical system `(X, T)` on a compact metric space and a
`T`-invariant Borel probability measure `mu` whose set of Birkhoff-generic
points `Gen(T, mu)` is a true `F_sigma` set (an `F_sigma` set that is not
`G_delta`).

## Main Results

All declarations reside in namespace `Mathoverflow481312` in
[`Mathoverflow481312.lean`](Mathoverflow481312.lean) (52 public definitions,
abbreviations, and inductive types together with 38 exported theorems on lines
14--9327, using 4 Mathlib imports):

1. **General Borel classification, Oxtoby-Baire dichotomy, and pointwise ergodicity**:
   - [`genericPoints_shift_iff`](Mathoverflow481312.lean#L104),
     [`genericPoints_isFSigmaDelta`](Mathoverflow481312.lean#L352),
     [`genericPoints_isGDelta_iff`](Mathoverflow481312.lean#L402),
     [`genericPoints_low_borel_and_uniqueErgodicity`](Mathoverflow481312.lean#L500),
     and
     [`genericPoints_isFSigma_not_isGDelta_structure`](Mathoverflow481312.lean#L672):
     complete shift invariance, universal `F_sigma_delta` (`Pi^0_3`) upper
     bound, the Oxtoby-Baire `G_delta` dichotomy in minimal systems
     (`Gen(T, mu)` is `G_delta` if and only if it is empty or all of `X`),
     equivalence of closedness, openness, and unique ergodicity on nonempty
     `Gen(T, mu)`, and first-category boundary structure of every true
     `F_sigma` generic set.
   - [`ergodic_ae_mem_genericPoints`](Mathoverflow481312.lean#L1246):
     self-contained proof of Birkhoff's pointwise ergodic theorem
     (`mu(Gen(T, mu)) = 1` for ergodic `mu`) via Garsia's maximal ergodic
     lemma.
2. **Four-block minimal Cantor subshift and three-branch true-`F_sigma` generic set**:
   - [`shiftMap_isMinimal`](Mathoverflow481312.lean#L2046),
     [`alphaInf_properties`](Mathoverflow481312.lean#L3047),
     [`convexMix_invariant_and_oneObs`](Mathoverflow481312.lean#L3383), and
     [`omegaPoint_mem_genericPoints_mu`](Mathoverflow481312.lean#L3725):
     four-block substitution over `{A, B, C, D}` with scale multiplier
     `m_k = 4^(k + 2)` and block length `p_k = 2^(k^2 + 4*k + 1)`, minimality
     of `(Subshift, shiftMap)`, exact density limit
     `1 - 2 * alphaInf = prod_{j >= 0} (1 - 3 / (2 * m_j))` with
     `3 / 64 < alphaInf < 1 / 16`, invariant probability family
     `convexMix t = (1 - t) * muA + t * muB` (`mu = convexMix (1 / 2)`), and
     genericity of `omegaPoint` for `mu`.
   - [`genericPoints_mu_exact`](Mathoverflow481312.lean#L5193),
     [`genericPoints_mu_fsigma_not_gdelta`](Mathoverflow481312.lean#L5435), and
     [`exists_minimal_genericPoints_isFSigma_not_isGDelta`](Mathoverflow481312.lean#L5484):
     multiscale three-block alignment and five-rule `(2 / 5, 3 / 5)` escape
     theorem proving `genericPoints shiftMap mu = grandOrbit omegaPoint` (three
     pairwise disjoint injective countable rays with
     `T^(-1){omegaPoint} = {branchPointA 1, branchPointB 1}`), yielding an
     affirmative answer to MathOverflow 481312 with `mu(Gen(T, mu)) = 0` and
     non-ergodic `mu`.
3. **Single-observable spectrum and full Choquet simplex**:
   - [`birkhoff_oneObs_spectrum_and_genericPoints`](Mathoverflow481312.lean#L6175)
     and
     [`choquet_simplex_and_genericPoints_dichotomy`](Mathoverflow481312.lean#L6596):
     exact three-point convergence spectrum `{alphaInf, 1 / 2, 1 - alphaInf}`
     of the zero-coordinate observable `oneObs`, identification of the full
     invariant simplex as `{convexMix t : t in [0, 1]}` with extreme ergodic
     measures `{muA, muB}` (whose generic sets are uncountable and not
     `G_delta`), and `genericPoints shiftMap (convexMix t) = empty` for every
     `t in (0, 1) \ {1 / 2}`.
4. **Invertible homeomorphism and continuum-cardinality strengthenings**:
   - [`twoSided_invertible_minimal_fsigma_not_gdelta`](Mathoverflow481312.lean#L8017)
     and
     [`exists_minimal_homeomorph_genericPoints_isFSigma_not_isGDelta`](Mathoverflow481312.lean#L8040):
     bilateral minimal homeomorphism `(TwoSidedSubshift, twoSidedShift)` with
     invariant probability measure `muTwoSided` whose generic set is the union
     of two disjoint injective `Z`-orbits (hence true `F_sigma`).
   - [`product_minimal_continuum_fsigma_not_gdelta`](Mathoverflow481312.lean#L9170)
     and
     [`exists_minimal_uncountable_genericPoints_isFSigma_not_isGDelta`](Mathoverflow481312.lean#L9327):
     coprime-period product `(Subshift x TriadicOdometer, prodShift)` with
     invariant probability measure `prodMu` whose generic set
     `genericPoints shiftMap mu x Set.univ` is a true `F_sigma` set of exact
     continuum cardinality (bidirectional injections with `Nat -> Bool`).

In all three constructions the witnessing invariant measure is non-ergodic and
assigns measure zero to its generic set; the corresponding question for ergodic
invariant measures on minimal systems (where `mu(Gen(T, mu)) = 1`) and higher
additive Borel classes remains open and is discussed in Remark 1.6 of
[`paper/mathoverflow_481312.pdf`](paper/mathoverflow_481312.pdf).

## Repository Layout

- `Mathoverflow481312.lean` -- self-contained definitions, auxiliary lemmas,
  and proofs of all 38 exported theorems (zero `sorry`, zero custom axioms,
  default 200,000 heartbeats, 4 Mathlib imports).
- `Challenge.lean` and `Solution.lean` -- comparator challenge/solution harness
  paired with `comparator.json` (all 38 theorem names, standard axioms
  `propext`, `Quot.sound`, `Classical.choice`).
- `paper/mathoverflow_481312.tex` and `paper/mathoverflow_481312.pdf` --
  28-page AMS companion paper.
- `formalization.yaml` -- Palomar `v0.4` metadata and line-exact alignment of
  all 90 public declarations.

## Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib4 `v4.35.0-rc2`.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py Mathoverflow481312.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).

## Registry

Prepared for submission via https://submit.palomar-registry.org/.
