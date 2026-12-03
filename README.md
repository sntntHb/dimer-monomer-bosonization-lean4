# Constructive Monomer–Topological-Defect Correspondence in the 2D Classical Dimer Model (`ORB-PHYS-60`)

[![Verify Lean 4](https://github.com/sntntHb/dimer-monomer-bosonization-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/dimer-monomer-bosonization-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24726029.svg)](https://doi.org/10.5281/zenodo.24726029)
[![Concept DOI](https://img.shields.io/badge/Concept%20DOI-10.5281%2Fzenodo.24726028-blue)](https://doi.org/10.5281/zenodo.24726028)
[![Unsolved Science PR](https://img.shields.io/badge/Unsolved%20Science-PR%20%233556%20(CI%203%2F3%20PASS)-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/3556)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper resolving **ORB-PHYS-60** inside OpenProblemBench (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)): starting constructively from Powell's exact bipartite Grassmann-integral representation ([`arXiv:2606.17154`](https://arxiv.org/abs/2606.17154)) on both the **square** ($`\mathfrak{z}=4`$) and **honeycomb** ($`\mathfrak{z}=3`$) lattices, we derive the correspondence between microscopic monomers, dual Dirac-string $`\mathbb{Z}_2`$ branch cuts, spin-sector weights, and magnetic vortex operators $`V_{\mp 1}^m \sim \Lambda^{1/4} e^{\mp \mathrm{i}\pi \tilde{h}}`$ of the continuum height field, including the exact lattice-to-continuum normalizations $`C_{\mathrm{sq}}`$ and $`C_{\mathrm{hc}}`$.

- **Version DOI (v1.0.0):** [`10.5281/zenodo.24726029`](https://doi.org/10.5281/zenodo.24726029)
- **Concept DOI (All versions):** [`10.5281/zenodo.24726028`](https://doi.org/10.5281/zenodo.24726028)
- **Unsolved Science PR:** [Okidoki9903/unsolved-science#3556](https://github.com/Okidoki9903/unsolved-science/pull/3556) (CI 3/3 PASS)

---

## Proof Summary & Formalized Theorems

1. **Exact Monomer Grassmann Integral & Spin-Sector Selection Rule (Criterion i):**
   - Deleting $`\mathcal{M} = \mathcal{M}_A \cup \mathcal{M}_B`$ inserts $`\prod_{a=1}^{k_A} \bar\psi_{i_a} \prod_{b=1}^{k_B} \psi_{j_b}`$; $`U(1)`$ sublattice charge conservation forces exact vanishing whenever $`k_A \neq k_B`$ (in particular, all same-sublattice monomer pairs vanish identically).
   - For $`k_A = k_B`$, merging the $`\mathfrak{z}`$ odd plaquettes around each monomer produces an even puncture face for both square ($`\mathfrak{z}=4`$) and honeycomb ($`\mathfrak{z}=3`$). A dual $`\mathbb{Z}_2`$ Dirac-string branch cut $`\Gamma^*`$ inside $`[0, L_x) \times [0, L_y)`$ with $`\partial\Gamma^* = \{F_v : v \in \mathcal{M}\} \pmod 2`$ restores Kasteleyn parity while preserving Powell's spin-sector sum $`\frac{1}{2}\sum_{\mathbf{p}\in\{0,1\}^2}\varpi_{\mathbf{p}} Z_{\mathbf{p}}(\mathcal{M})`$ with exact interior gauge invariance and endpoint-plaquette invariance.
2. **Constructive Fujikawa Bosonization & Torus T-Duality (Criterion ii):**
   - Fujikawa chiral decoupling maps the $`\pi`$-flux curl of $`\Gamma^*`$ to $`\sigma_{\mathrm{cut}}^{(q)} \leftrightarrow \Lambda^{1/4} e^{\mathrm{i}q\pi(h_L + h_R)}`$ ($`q = \pm 1`$). Multiplying by Powell's chiral fermion insertions causes both chiralities to collapse onto the **same** scalar magnetic vortex $`V_{-1}^m = \Lambda^{1/4} e^{-\mathrm{i}\pi \tilde{h}}`$ on $`A`$ and $`V_{+1}^m = \Lambda^{1/4} e^{+\mathrm{i}\pi \tilde{h}}`$ on $`B`$ (monodromy $`\mp 1`$, scaling dimension $`\Delta_m = 1/4`$), with subleading spin-1 dimension-$`5/4`$ terms giving $`O(r^{-2})`$.
   - An exact Poisson-summation T-duality identity maps the $`\mathbb{Z}_2\times\mathbb{Z}_2`$ spin-sector sum onto the dipole-shifted integer height-flux sum.
3. **Constructive Normalization & Exact Lattice Asymptotics (Criterion iii):**
   - Woodbury + Fisher–Hartwig Toeplitz reduction fixes $`C_{\mathrm{sq}} = 2^{-7/12} e^{1/2} A_G^{-6} \approx 0.24737182`$ and $`C_{\mathrm{hc}} = 2^{-5/6} 3^{1/4} e^{1/2} A_G^{-6} \approx 0.27376192`$ ($`\tau=1`$ units, $`C_{\mathrm{hc}}/C_{\mathrm{sq}} = (3/2)^{1/4}`$), matching Fisher–Stephenson $`G_m(r) \sim r^{-1/2}`$ decay and all finite-torus enumerations ($`4\times 4`$ square, $`3\times 2`$ honeycomb, $`16\times 16`$ square).

In [`DimerMonomerBosonization.lean`](DimerMonomerBosonization.lean) (913 lines, **248 audited declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Lean Symbol | Mathematical Role |
|---|---|
| `monomer_sublattice_charge_balance`, `same_sublattice_pair_impossible_AA/BB` | Bipartite matching charge balance & same-sublattice impossibility |
| `insertGen_mem_none`, `insertGen_anticomm`, `bipartite_action_preserves_charge`, `berezin_monomer_selection_rule` | Sorted-list exterior algebra & exact Berezin $`U(1)`$ selection rule |
| `monomer_incident_edge_vanishes_A/B`, `dirac_string_interior_gauge_invariance`, `dirac_string_endpoint_invariance` | Dual $`\mathbb{Z}_2`$ Dirac-string gauge & endpoint invariance on arbitrary $`\det`$ |
| `puncture_parity_even`, `square_puncture_even`, `honeycomb_puncture_even`, `branch_cut_restores_odd_parity` | Kasteleyn puncture parity for square ($`\mathfrak{z}=4`$) & honeycomb ($`\mathfrak{z}=3`$) |
| `powell_varpi_character_orthogonality`, `torus_link_coprime_cancellation`, `duality_spin_sector_projection` | Spin-sector character orthogonality & torus T-duality projection |
| `monomer_A_chiral_collapse`, `monomer_B_chiral_collapse`, `monomer_vortex_scaling_dim`, `monomer_subleading_spin1_dim`, `fisher_hartwig_exponent_match` | Chiral collapse to $`V_{\mp 1}^m`$, $`\Delta_m = 1/4`$, $`\Delta_{\mathrm{sub}} = 5/4`$, and Fisher–Hartwig exponent |

---

## Repository Contents

- [`DimerMonomerBosonization.lean`](DimerMonomerBosonization.lean) — Self-contained pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier (`exit 0`, all 4 suites pass).
- [`paper/dimer_monomer_bosonization.tex`](paper/dimer_monomer_bosonization.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean DimerMonomerBosonization.lean
python verify_all.py
```

## License

MIT License. See [`LICENSE`](LICENSE).
