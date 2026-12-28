# phaseless-inverse-medium-lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25717403.svg)](https://doi.org/10.5281/zenodo.25717403)

Lean 4 + Mathlib formalization accompanying the paper

> **Optimal logarithmic stability and finite measurements in phaseless inverse medium scattering**
> Yanbo Wang, Dan Liao

The three theorems of the introduction (Theorems 1.1–1.3), the theorem on linearized data (Theorem 6.1) and the
corollaries of the paper are proved here. There is no `sorry` and no axiom other than the standard ones of Lean and
Mathlib (`propext`, `Classical.choice`, `Quot.sound`).

**One hypothesis.** The Borsuk–Ulam theorem is not available in Mathlib and enters as an explicit hypothesis
`BorsukUlam` (`PaperVerify/IM8SmpLower.lean`). It is used only for the term `m^{-(s-t)/3}` in the lower bounds of
Theorem 1.3, Lemma 5.2, Theorem 6.1 and Corollary 8.7, and for the parts of Corollary 6.5 that rest on Theorem 6.1.
The stability theorem, its optimality, the upper bounds, the third term `[m^{1/4}(log L)²]^{-(s-t)}` of the lower bound
in Theorem 1.3, the bound `c L⁴/(log L)⁸` in Corollary 6.5 and all of Corollary 8.8 do not use it.

Several auxiliary lemmas are proved in a form different from the one in the paper; they are marked below. The numbering
is that of the paper.

## Main results

All names are in the namespace `PaperVerify.IM8`. "BU" means that `BorsukUlam` is a hypothesis.

| Paper | Lean theorem(s) | File(s) | Hypothesis |
|---|---|---|---|
| **Theorem 1.1** (stability, uniqueness) | `Setup.th_upper_full`, `Setup.th_unique_full` | `IM8Main` | none |
| **Theorem 1.2** (optimality) | `th_lower_vol`, `th_lower_vol_r` (eq:lo1, eq:lo2); `Setup.cor_mod_full` (eq:sharp) | `IM8LowerFull`, `IM8LowerReal`, `IM8ModFull` | none |
| **Theorem 1.3** (recovery from `m` pairs) | `Setup.th_rate_v11` (third term alone: `Setup.rate_third`) | `IM8V11Rate` | BU (`rate_third`: none) |
| Corollary 5.1 | `Setup.cor_minimax_full`, `Setup.cor_minimax_order` | `IM8MinimaxFull`, `IM8ModFull` | none |
| **Theorem 6.1** (linearized data) | `Setup.th_born`; parts without BU: `born_upper`, `born_noise_risk`, `born_cont`, `born_inj` | `IM8BnFinal` and the files it imports | BU |
| Corollary 6.5 | `Setup.cor_born_lin` (linearized), `Setup.cor_born_nonlin` (nonlinear), `Setup.cor_born_ratio` (ratio) | `IM8BnCor`, `IM8V11Born` | BU, none, BU |
| Corollary 8.7 (linear readings) | `Setup.cor_preset_v11` | `IM8V11Preset` | BU |
| Corollary 8.8 (number of sources) | `Setup.sources_lower_MC`, `Setup.sources_upper`, `Setup.sources_count`, `Setup.sources_limit` | `IM8V11SrcLow`, `IM8SrcUpper`, `IM8V11SrcCount`, `IM8V11SrcLim` | none |

## Lemmas

| Paper | Lean theorem(s) | File(s) | Form |
|---|---|---|---|
| Lemma 2.1 | `Setup.th_phase_full` | `IM8PhaseFull` | as in the paper, for a fixed set `U` |
| Lemma 2.2 | `lem_analytic_full`, `scattered_exists`, `scattered_unique`, `scattered_weak` | `IM8Injective`, `IM8Scattered` | outgoing solutions written as volume potentials |
| Lemma 2.3 | `lem_sign_full` | `IM8SignFull` | as in the paper |
| Lemma 2.4 | `lem_prop` | `IM8Prop` | as in the paper |
| Lemma 2.5 | `Setup.lem_patch_full` | `IM8PatchFull` | as in the paper |
| Lemma 3.1 | `shell_pair` | `IM8ShellPair` | **different form** |
| Lemma 3.2 | `cgo_fun` | `IM8CgoMain` | **different form** |
| Lemma 3.3 | `lem_sum` | `IM8Sum` | as in the paper |
| Lemma 3.4 | `trunc_fun`, `Setup.trunc_Γ` | `IM8TruncC`, `IM8Main` | **different form** |
| Lemma 4.1 | `lem_size` | `IM8Size` | as in the paper |
| Lemma 4.2 | `eq_rot`; the bound (eq:lo2) is part of `th_lower_vol` | `IM8RotEq`, `IM8LowerFull` | as in the paper |
| Lemma 5.2 | `Setup.th_sample`, `Setup.smp_prod` (product lists) | `IM8SmpLower`, `IM8SmpProd` | as in the paper, `U` fixed; BU for the term `m^{-(s-t)/3}` |
| Lemma 6.2 | `Setup.born_rank` | `IM8BnRank` | as in the paper (error in the `L¹` norm of `q`) |
| Lemma 6.3 | `Setup.born_sample` | `IM8BnSample` | as in the paper |
| Lemma 6.4 | `Setup.born_stab_C`, `Setup.born_stab_M` | `IM8BnStabC`, `IM8BnStabM` | as in the paper |
| Lemma 7.1 | `sbj_sharp`, `Yn_sharp`, `aSq_sharp`, `aSq_ratio_sharp`, `add_formula` | `IM8BsSharp`, `IM8BsRadial`, `IM8FhRad` | (b:addition) degree by degree, with a bound for the tail of the kernel |
| Lemma 7.2 | `FM.phys_end` | `IM8PhEnd` | the estimate (eq:physical-end) |
| Lemma 7.3 | `mat_core2`, `mat_core_src2` | `IM8V11Mat`, `IM8V12MatSrc` | explicit scales |
| Lemma 7.4 | `FM.path_end` | `IM8CyEuler` | used as a step of the proof |
| Lemma 7.7 | `interpolate_bound` | `IM8Nodal` | as in the paper |
| Lemma 7.8 | `net_bound`, `grid_bound`, `eq_grid_sphere` | `IM8Net`, `IM8GridSphere` | as in the paper |
| Lemma 7.9 | `wave_complex` | `IM8ColBound` | used as a step of the proof |
| Lemma 7.10 | `lem_poles60` | `IM8V12Poles` | hypotheses collected in a structure, explicit scales |
| Lemma 7.11 | `lem_trace` | `IM8TrMain` | hypotheses collected in a structure, explicit scales |
| Lemma 7.13 | `FM.steerlem` | `IM8StFinal` | explicit scales |
| Lemma 8.1 | `lem_rank_v11` | `IM8V11Rank` | as in the paper |
| Lemma 8.2 | `lem_diff`, `FM.lem_diff_fm` | `IM8DfLemma`, `IM8FmDiff` | abstract finite model, then the model of the paper |
| Lemma 8.3 | `FM.lem_decay`, `FM.lem_decay_s2` (source structure) | `IM8DcMain`, `IM8V12DcMain` | explicit scales |
| Lemma 8.4 | `FM.lem_inner` | `IM8InLem` | explicit scales |
| Lemma 8.5 | `FM.comp_dual` | `IM8CoDual` | explicit scales |
| Lemma 8.6 | `FM.lem_cyl` | `IM8CyCyl` | explicit scales |

Lemmas 7.5, 7.6 and 7.12 are not stated separately. The facts needed from them are proved inside the files on the
transmission matrices (`IM8DcTrans` and the files importing it), the differentiation lemma (`IM8FmDiff`) and
`FM.steerlem`. Remarks 1.4 and 4.3 are not formalized.

## Differences from the paper

* **Surface and exterior.** `Γ` is a compact connected set with real analytic charts, written as restrictions of
  holomorphic maps to real points (`AnalyticSurface`). The exterior domain is given as data (`Setup.ExtR`): an open,
  connected, unbounded set disjoint from the closure of `D` and from `Γ`, whose boundary lies in `Γ` and whose closure
  contains `Γ`. The separation theorem for closed surfaces is not in Mathlib.
* **Surface measure.** Any measure on `Γ` with a bounded density in the charts is allowed (`SurfDens`); the
  two-dimensional Hausdorff measure has this property (`hausdorff_dens`).
* **Scattered field.** `W_q` is defined by the resolvent formula (eq:vol). Existence and uniqueness of the outgoing
  solution are proved among volume potentials. That every solution satisfying the Sommerfeld condition is of this form is
  a standard fact and is not formalized.
* **Normalization.** The origin is placed in the interior of `K_*` where an interior point is needed, and `M > 0`.
  The Sobolev norms `H^t` are defined on the Fourier side. In Theorem 1.1 the class `S.KK` contains the class of the paper.
* **Dependence on `U`.** In the nonlinear results the set `U` is fixed. The paper also states that the constants depend
  on `U` only through a lower bound for `|U|`; this uniformity is proved for Lemma 2.5 and in Section 6, and is not
  stated for Theorems 1.1 and 1.3, Lemmas 2.1 and 5.2 and the nonlinear part of Corollary 6.5.
* **Infima over lists.** Lower bounds are stated for every list of `m` pairs and upper bounds for one list, instead of
  defining `R_t(m,ε)` and the counts `m_𝒜(A,L)` as infima. The noise bound `‖e‖_m ≤ ε` is written as the Euclidean bound
  `‖e‖ ≤ √m ε`.
* **Section 3.** In Lemma 3.1 the traces on the sphere are replaced by volume sources in a shell. In Lemma 3.2 the
  solutions are approximated by finite sums of exponentials with arbitrarily small remainder. Lemma 3.4 is proved for
  data on a shell and transferred to `Γ²` by `Setup.transfer`. The transfer uses compactness and Rellich's lemma instead
  of the theory of the exterior Dirichlet problem.
* **Sections 7 and 8.** The scales of the paper appear as explicit parameters linked by a chain of inequalities, instead
  of powers of the named quantities of the paper.
* Lemmas 2.4, 4.1 and the injectivity in Lemma 2.2 are proved by routes different from those of the paper; the
  statements are not affected.

## Main theorems checked in `Axioms.lean`

`Axioms.lean` prints the axioms of 74 theorems: those listed above and some intermediate steps. The hypothesis
`BorsukUlam` is not an axiom; it is visible in the statements that use it.

## Building and checking

Requirements: an internet connection (to fetch Mathlib and its precompiled cache, about 5 GB).

```bash
bash setup_and_build.sh        # installs elan if needed, fetches Mathlib, runs `lake build`
lake env lean Axioms.lean      # prints the axioms used by the main theorems
```

* Lean toolchain: `leanprover/lean4:v4.37.0-rc2` (file `lean-toolchain`).
* Mathlib: commit `8b238bd1bd610faa53265b8205effbfe1c7662e2` (pinned in `lake-manifest.json`).
* A successful build has no errors and no `declaration uses 'sorry'` warning.
* `Axioms.lean` should report only axioms among `propext`, `Classical.choice`, `Quot.sound`. No `sorryAx`, no custom axioms.

## Layout

* `PaperVerify.lean` — root file, imports the files with the final statements.
* `PaperVerify/` — all Lean sources needed (the import closure; 384 files, 78851 lines). `IM8*.lean` are the files of
  this paper; the others are general parts of a larger library (Helmholtz equation, ordinary differential equations,
  integral operators), some of them shared with
  [caustics-inverse-medium-lean](https://github.com/Yanbo-Wang-SH/caustics-inverse-medium-lean).
* `Axioms.lean` — `#print axioms` for the main theorems.

Labels such as `th:phase` or `lem:poles` in the comments are the LaTeX labels of the paper. Parts of names such as `V11`
or `V12` have no mathematical meaning.

## Citation

If you use this code, please cite the paper (see `CITATION.cff`, or the "Cite this repository" button on GitHub).
The code is archived on Zenodo: DOI [10.5281/zenodo.25717403](https://doi.org/10.5281/zenodo.25717403) (all versions; v1.0.0: [10.5281/zenodo.25717404](https://doi.org/10.5281/zenodo.25717404)).

## License

Apache License 2.0 (the same as Mathlib). See `LICENSE`.
