# Second numerical index of C(K, H) and its dual (Lean 4 Formalization)

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization of the second numerical index $n'(C(K, \ell_2^d))$ ($d \ge 2$) and its dual, resolving Kim–Lee–Martín–Merí (arXiv:1604.06198) Problem 9.4 negatively, partially resolving Problem 9.6, exhibiting a strict quotient-norm drop under adjunction ($\|T^* + Z(X^*)\| = 1 < 2 = \|T + Z(X)\|$), establishing the isomorphic contrast $c(\ell_2^d) \simeq_L c_0(\ell_2^d)$, and formalizing Phillips–Whitley noncomplementation in $\ell_\infty$.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Compared Results (12 of 12 in `Challenge.lean` and `Solution.lean`: 8 Main Theorems, 2 Direct Corollaries, 2 Supporting Results)

1. `secondNumericalIndex_continuousMap_ge_half`: $n'(C(K, \ell_2^d)) \ge 1/2$ for nonempty compact Hausdorff $K$ and $d \ge 2$.
2. `continuousMap_skew_projection`: contractive linear projection onto $Z(C(K, \ell_2^d))$ with $\|T - PT\| \le 2\,v(T)$ and continuous skew-multiplier characterization.
3. `secondNumericalIndex_continuousMap_eq_half`: $n'(C(K, \ell_2^d)) = n'(C(K, \mathbb{C})_{\mathbb{R}}) = 1/2$ (with $C(K, \mathbb{C})_{\mathbb{R}}$ regarded as a real Banach space) whenever $K$ has a non-isolated $G_\delta$ point.
4. `secondNumericalIndex_continuousMap_metrizable_eq_half`: equality $1/2$ for every infinite compact metric space $K$.
5. `secondNumericalIndex_continuousMap_countable_eq_half`: equality $1/2$ for every countably infinite compact Hausdorff space $K$.
6. `secondNumericalIndex_ell1_ge_inv_sqrt_two`: $n'(\ell_1(\Gamma, \ell_2^d)) \ge 1/\sqrt{2}$ for every nonempty $\Gamma$ and $d \ge 2$.
7. `ell1_skew_characterization`: $\sqrt{2}$ residual bound and bounded skew-diagonal characterization of $Z(\ell_1(\Gamma, \ell_2^d))$.
8. `numericalRadius_dualOp`: elementary adjoint invariance $v(T^*) = v(T)$ on every real normed space.
9. `klmm_problem_9_4_negative`: on $X = C(\omega + 1, \ell_2^2)$, $n'(X) = 1/2$, $n'(X^*) \ge 1/\sqrt{2}$, $n'(X) < n'(X^*)$, and existence of $T$ with $\|T^* + Z(X^*)\| = 1 < 2 = \|T + Z(X)\|$.
10. `klmm_problem_9_4_countable_compact`: isometric dual $C(K, \ell_2^d)^* \simeq_{\mathrm{li}} \ell_1(K, \ell_2^d)$ and strict separation $n'(X^*) \ge 1/\sqrt{2} > 1/2 = n'(X)$ for every countably infinite compact Hausdorff $K$.
11. `secondNumericalIndex_c0_contrast`: $c(\ell_2^d) \simeq_L c_0(\ell_2^d)$ with isometric duals $c_0(\ell_2^d)^* \simeq_{\mathrm{li}} \ell_1(\mathbb{N}, \ell_2^d) \simeq_{\mathrm{li}} c(\ell_2^d)^*$, yet $n'(c_0(\ell_2^d)) \ge n'(c_0(\ell_2^d)^*) \ge 1/\sqrt{2} > 1/2 = n'(c(\ell_2^d))$.
12. `no_bounded_projection_ellInf_to_c0_and_c`: Phillips–Whitley noncomplementation of $c_0(\mathbb{R})$, $c(\ell_2^d)$, and $c_0(\ell_2^d)$ in their $\ell_\infty$ biduals.

## Verification

- `Solution.lean` and all modules under `SecondNumericalIndexCKL2AndItsDual/` compile with `0 sorry`, `0 native_decide`, and standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`) only.
- `Challenge.lean` intentionally holds 12 Palomar Comparator `sorry` placeholders.
- `SecondNumericalIndexCKL2AndItsDual/Sanity.lean` provides 11 kernel-checked hypothesis-satisfiability witnesses plus 18 affirmative/negative calibration tests covering all 9 definitions in `Challenge.lean`.
- `SecondNumericalIndexCKL2AndItsDual/Verify.lean` runs `#print axioms` on the 98 explicitly queried public theorems of the proved library (excluding the 29 `Sanity.lean` declarations).
- Reproduce the Lean 4 kernel build and verification checks via:
  ```bash
  lake build
  lake env lean SecondNumericalIndexCKL2AndItsDual/Verify.lean
  lake env lean SecondNumericalIndexCKL2AndItsDual/Sanity.lean
  ```
- Explicit scope boundaries and excluded conditional remarks are documented in [SecondNumericalIndexCKL2AndItsDual/BARRIERS.md](SecondNumericalIndexCKL2AndItsDual/BARRIERS.md).

## Prior Work and Antecedents

- **S. K. Kim, H. J. Lee, M. Martín, and J. Merí**, *"On a second numerical index for Banach spaces"* (`https://arxiv.org/abs/1604.06198`) — arXiv:1604.06198v1 (2016) and 22 July 2017 author revision read in full (published in *Proc. Roy. Soc. Edinburgh Sect. A* 150 (2020), no. 2, 1003–1051, `doi:10.1017/prm.2018.75`, Crossref-verified, journal PDF not read). Introduces the second numerical index $n'(X)$, poses Problem 9.4 (v1 Problem 10.4) on whether $n'(X^*) \le n'(X)$, poses Problem 9.6 (v1 Problem 10.6) on $n'(X_{\mathbb{R}})$ for complex $X$, and raises the question between Proposition 5.1 and Lemma 5.2 (v1 p. 15, between Prop. 6.1 and Lemma 6.2) on whether $\|T^* + Z(X^*)\| = \|T + Z(X)\|$. In `secondNumericalIndex_ge_dual_of_skew_surj`, Lean formalizes the index inequality of Lemma 5.3 for nontrivial real normed spaces $X$. If every element of $Z(X^*)$ is the adjoint of an element of $Z(X)$, then $n'(X^*)\le n'(X)$. Claim 11 applies this to $X=c_0(\ell_2^d)$ for real $\ell_2^d$ with $d\ge 2$.
- **R. Payá**, *"Numerical range of operators and structure in Banach spaces"* (`https://zbmath.org/?q=an:0464.47001`) — *Quart. J. Math. Oxford Ser. (2)* 33 (1982), no. 3, 357–364 (`doi:10.1093/qmath/33.3.357`; zbMATH metadata verified, primary PDF not read). Payá’s Lemma 5, as quoted in Kim, Lee, Martín and Merí, Lemma 1.10 (2017 revision, v1 Lemma 2.10), gives diagonality for operators of numerical radius zero on an absolute sum of two Banach spaces with a non-Euclidean sum norm. For nonempty $\Gamma$ and real $\ell_2^d$ with $d\ge 2$, splitting off each coordinate of $\ell_1(\Gamma,\ell_2^d)$ gives the diagonal part of the forward implication in Claim 7 (`ell1_skew_characterization`). Lean derives this independently from the residual bound in `Ell1Lower.lean`. Claims 6–7 give an independent elementary two-plane proof and unconditional Lean 4 formalization of the quantitative residual bound $\|U - W\| \le \sqrt{2}\,v(U)$ and universal lower bound $n'(\ell_1(\Gamma, \ell_2^d)) \ge 1/\sqrt{2}$ (stronger constants $49/(9\sqrt{21})$ and $9\sqrt{21}/49$ follow from written Lemma 20 of the unrefereed companion preprint `doi:10.5281/zenodo.24748512` v3 outside Lean); both the qualitative characterization and the unconditional quantitative bounds are proved self-containedly in `SecondNumericalIndexCKL2AndItsDual/Ell1Lower.lean`.
- **H. Rosenthal**, *"Functional hilbertian sums"* (`https://msp.org/pjm/1986/124-2/pjm-v124-n2-p11-s.pdf`) — *Pacific J. Math.* 124 (1986), no. 2, 417–467 (Section 1, pp. 417–428 read directly; Prop. 1.2(d), p. 422). Context for compressions of skew-Hermitian operators by norm-one projections.
- **R. S. Phillips**, *"On linear transformations"* (`https://zbmath.org/?q=an:0025.34202`) — *Trans. Amer. Math. Soc.* 48 (1940), 516–541 (`doi:10.1090/S0002-9947-1940-0004094-3`; zbMATH metadata verified, primary PDF not read). Classical noncomplementation of $c_0$ in $\ell_\infty$, proved self-containedly in `SecondNumericalIndexCKL2AndItsDual/Noncomplementation.lean`.
- **R. Whitley**, *"Projecting $m$ onto $c_0$"* (`https://zbmath.org/?q=an:0143.15301`) — *Amer. Math. Monthly* 73 (1966), 285–286 (zbMATH metadata verified, primary PDF not read). Almost-disjoint-sets proof method adapted self-containedly in `SecondNumericalIndexCKL2AndItsDual/Noncomplementation.lean`.
- **J. Duncan, C. M. McGregor, J. D. Pryce, and A. J. White**, *"The numerical index of a normed space"* (`https://zbmath.org/?q=an:0197.10402`) — *J. London Math. Soc.* (2) 2 (1970), 481–488 (cited via KLMM 2017 Prop. 1.5; primary PDF not read). Adjoint numerical-radius invariance $v(T^*) = v(T)$, proved self-containedly in `SecondNumericalIndexCKL2AndItsDual/Basic.lean`.
- **Tyler B. Hughes**, *"The second numerical index of sums of a Hilbert space and a Banach space"* (`https://doi.org/10.5281/zenodo.24748512`, version v3) — unrefereed companion preprint whose written Hilbert-row inequality (Lemma 20, outside Lean), paired with the column-state bound here, yields stronger $\ell_1$-sum constants $49/(9\sqrt{21})$ and $9\sqrt{21}/49$; referenced in `SecondNumericalIndexCKL2AndItsDual/BARRIERS.md` to explain why those conditional values remain excluded from all unconditional headline claims in `Challenge.lean`.
- Miguel Martin, "The group of isometries of a Banach space and duality" ([arXiv:0809.3644](https://arxiv.org/abs/0809.3644)).
- **Meyer Jerison**, [The Space of Bounded Maps into a Banach Space](https://doi.org/10.2307/1969472), *Ann. of Math.* (2) 52 (1950), 309–327. We consulted the isometry theorem through Jamshidi and Sady, arXiv:1804.01499, Section 1. We did not read the original paper. For nonempty compact Hausdorff $K$ and real $\ell_2^d$ with $d\ge 2$, let $T\in Z(C(K,\ell_2^d))$. The isometries $\exp(tT)$ fix the base for small $t$, so differentiation at zero gives the continuous skew-adjoint multiplier form in Claim 2. `ContinuousMapLower.lean` proves that description and the quantitative projection estimate $\|T-P(T)\|\le 2v(T)$ independently.
- Arya Jamshidi, Fereshteh Sady, "A note on nonlinear isometries between vector-valued function spaces" ([arXiv:1804.01499](https://arxiv.org/abs/1804.01499)).
- Domingo Garcia, Manuel Maestre, Miguel Martin, Oscar Roldan, "On the compact operators case of the Bishop-Phelps-Bollobás property for numerical radius" ([arXiv:2102.10937](https://arxiv.org/abs/2102.10937)).
- Konstantin Boyko, Vladimir Kadets, Miguel Martin, Dirk Werner, "Numerical index of Banach spaces and duality" ([arXiv:math/0509374](https://arxiv.org/abs/math/0509374)).
- R. J. Fleming, J. E. Jamison, "Hermitian operators and isometries on sums of Banach spaces" ([doi:10.1017/s0013091500028583](https://doi.org/10.1017/s0013091500028583)).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
