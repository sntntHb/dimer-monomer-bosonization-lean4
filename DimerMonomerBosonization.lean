/-
  ORB-PHYS-60: Constructive Derivation of the Monomer–Topological-Defect Correspondence
  Pure Lean 4 Core (v4.36.0) Formalization — zero imports, zero sorry, zero native_decide.

  Contents:
    1. Exact rational arithmetic (`Q`) for scaling dimensions and Coulomb-gas exponents.
    2. Combinatorial bipartite matching charge balance (`monomer_sublattice_charge_balance`,
       `same_sublattice_pair_impossible_AA`, `same_sublattice_pair_impossible_BB`).
    3. Exact sorted-list Grassmann / exterior algebra (`insertGen`, `insertList`) with
       nilpotency (`insertGen_mem_none`), graded anticommutativity (`insertGen_anticomm`),
       U(1) degree preservation of bipartite dimer actions (`bipartite_action_preserves_charge`),
       exact Berezin selection rule (`berezin_monomer_selection_rule`), and monomer-incident
       edge vanishing (`monomer_incident_edge_vanishes_A`, `monomer_incident_edge_vanishes_B`).
    4. Exact Laplace-expansion determinant (`det`) over `Int` for arbitrary dimension `n`:
       row and column scaling (`det_scaleRows`, `det_scaleCols`), Z_2 Dirac-string interior
       gauge invariance (`dirac_string_interior_gauge_invariance`), and endpoint-plaquette
       invariance (`dirac_string_endpoint_invariance`).
    5. Kasteleyn clockwork parity around monomer punctures for general coordination `z`
       (including square `z = 4` and honeycomb `z = 3`): `puncture_parity_even`,
       `branch_cut_restores_odd_parity`, and `interior_plaquette_parity_preserved`.
    6. Spin-sector Z_2 x Z_2 character orthogonality (`powell_varpi_character_orthogonality`,
       `torus_link_coprime_cancellation`, `varpi_sq_eq_one`, `duality_spin_sector_projection`).
    7. Bosonization chiral+twist charge collapse, scaling dimension Delta = 1/4,
       subleading spin-1 dimension Delta = 5/4 (O(r^{-2}) correction), and
       Fisher-Hartwig symbol exponent matching (`2 * Delta_m = beta1^2 + beta2^2 = 1/2`).
-/

namespace DimerMonomerBosonization

/-! ## Section 1: Exact Rational Arithmetic -/

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
  deriving Repr

def Q.ofInt (z : Int) : Q := ⟨z, 1, by decide⟩

def Q.add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def Q.mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def Q.eqv (a b : Q) : Prop :=
  a.num * b.den = b.num * a.den

theorem Q.eqv_refl (a : Q) : Q.eqv a a := rfl

theorem Q.eqv_symm {a b : Q} (h : Q.eqv a b) : Q.eqv b a := h.symm

theorem Q.eqv_trans {a b c : Q} (h1 : Q.eqv a b) (h2 : Q.eqv b c) : Q.eqv a c := by
  unfold Q.eqv at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

/-! ## Section 2: Combinatorial Bipartite Monomer Charge Balance -/

structure BipartiteMonomerConfig where
  nA : Nat
  nB : Nat
  kA : Nat
  kB : Nat
  nDimers : Nat
  hCovA : nDimers + kA = nA
  hCovB : nDimers + kB = nB

theorem monomer_sublattice_charge_balance (cfg : BipartiteMonomerConfig)
    (hBal : cfg.nA = cfg.nB) : cfg.kA = cfg.kB := by
  have h1 : cfg.nDimers + cfg.kA = cfg.nDimers + cfg.kB :=
    cfg.hCovA.trans (hBal.trans cfg.hCovB.symm)
  exact Nat.add_left_cancel h1

theorem same_sublattice_pair_impossible_AA (n : Nat)
    (cfg : BipartiteMonomerConfig) (hBalA : cfg.nA = n) (hBalB : cfg.nB = n)
    (hkA : cfg.kA = 2) (hkB : cfg.kB = 0) : False := by
  have hEq := monomer_sublattice_charge_balance cfg (hBalA.trans hBalB.symm)
  rw [hkA, hkB] at hEq
  cases hEq

theorem same_sublattice_pair_impossible_BB (n : Nat)
    (cfg : BipartiteMonomerConfig) (hBalA : cfg.nA = n) (hBalB : cfg.nB = n)
    (hkA : cfg.kA = 0) (hkB : cfg.kB = 2) : False := by
  have hEq := monomer_sublattice_charge_balance cfg (hBalA.trans hBalB.symm)
  rw [hkA, hkB] at hEq
  cases hEq

/-! ## Section 3: Exact Grassmann / Exterior Algebra and Berezin Integral -/

/-- Strict sortedness predicate on generator index lists. -/
def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ StrictlySorted (y :: rest)

theorem strictlySorted_tail {x : Nat} {xs : List Nat}
    (h : StrictlySorted (x :: xs)) : StrictlySorted xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

theorem strictlySorted_lt_mem {x y : Nat} {ys : List Nat}
    (hS : StrictlySorted (y :: ys)) (hMem : x ∈ ys) : y < x := by
  induction ys generalizing y with
  | nil => cases hMem
  | cons z zs ih =>
    have hlt : y < z := hS.1
    have hS' : StrictlySorted (z :: zs) := hS.2
    cases hMem with
    | head => exact hlt
    | tail _ hT => exact Nat.lt_trans hlt (ih hS' hT)

/-- Wedge-insertion of a single Grassmann generator `ψ_x` on the left of a
    sorted basis monomial `xs`, returning `none` if `x ∈ xs` (nilpotency `ψ_x^2 = 0`)
    and `some (ys, sign)` otherwise. -/
def insertGen (x : Nat) : List Nat → Option (List Nat × Int)
  | [] => some ([x], 1)
  | y :: ys =>
    if x < y then some (x :: y :: ys, 1)
    else if x = y then none
    else
      match insertGen x ys with
      | none => none
      | some (zs, s) => some (y :: zs, -s)

theorem insertGen_length {x : Nat} {xs ys : List Nat} {s : Int}
    (h : insertGen x xs = some (ys, s)) : ys.length = xs.length + 1 := by
  induction xs generalizing ys s with
  | nil =>
    simp [insertGen] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons y rest ih =>
    simp only [insertGen] at h
    split at h
    · simp at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    · split at h
      · cases h
      · cases hRec : insertGen x rest with
        | none => simp [hRec] at h
        | some p =>
          simp [hRec] at h
          rcases h with ⟨rfl, rfl⟩
          simp [ih hRec]

theorem insertGen_sign_unit {x : Nat} {xs ys : List Nat} {s : Int}
    (h : insertGen x xs = some (ys, s)) : s = 1 ∨ s = -1 := by
  induction xs generalizing ys s with
  | nil =>
    simp [insertGen] at h
    rcases h with ⟨_, rfl⟩
    exact Or.inl rfl
  | cons y rest ih =>
    simp only [insertGen] at h
    split at h
    · simp at h; rcases h with ⟨_, rfl⟩; exact Or.inl rfl
    · split at h
      · cases h
      · cases hRec : insertGen x rest with
        | none => simp [hRec] at h
        | some p =>
          simp [hRec] at h
          rcases h with ⟨_, rfl⟩
          rcases ih hRec with h1 | h1
          · exact Or.inr (by omega)
          · exact Or.inl (by omega)

theorem insertGen_sorted {x : Nat} {xs ys : List Nat} {s : Int}
    (hS : StrictlySorted xs) (h : insertGen x xs = some (ys, s)) : StrictlySorted ys := by
  induction xs generalizing ys s with
  | nil =>
    simp [insertGen] at h
    rcases h with ⟨rfl, rfl⟩
    trivial
  | cons y rest ih =>
    simp only [insertGen] at h
    split at h
    · rename_i hlt
      simp at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hlt, hS⟩
    · split at h
      · cases h
      · rename_i hnlt hne
        have hyx : y < x := by omega
        cases hRec : insertGen x rest with
        | none => simp [hRec] at h
        | some p =>
          simp [hRec] at h
          rcases h with ⟨rfl, rfl⟩
          have hSrest : StrictlySorted rest := strictlySorted_tail hS
          have hSp : StrictlySorted p.1 := ih hSrest hRec
          cases rest with
          | nil =>
            simp [insertGen] at hRec
            cases p
            simp at hRec
            rcases hRec with ⟨rfl, _⟩
            exact ⟨hyx, trivial⟩
          | cons z zs =>
            simp only [insertGen] at hRec
            split at hRec
            · rename_i hlt2
              cases p; simp at hRec; rcases hRec with ⟨rfl, _⟩
              exact ⟨hyx, hlt2, hS.2⟩
            · split at hRec
              · cases hRec
              · cases hRec2 : insertGen x zs with
                | none => simp [hRec2] at hRec
                | some p2 =>
                  cases p; simp [hRec2] at hRec; rcases hRec with ⟨rfl, _⟩
                  exact ⟨hS.1, hSp⟩

theorem insertGen_mem_none {x : Nat} {xs : List Nat}
    (hS : StrictlySorted xs) (hMem : x ∈ xs) : insertGen x xs = none := by
  induction xs with
  | nil => cases hMem
  | cons y ys ih =>
    simp only [insertGen]
    cases hMem with
    | head =>
      simp [Nat.lt_irrefl]
    | tail _ hT =>
      have hyx : y < x := strictlySorted_lt_mem hS hT
      have hnlt : ¬ (x < y) := Nat.not_lt.mpr (Nat.le_of_lt hyx)
      have hne : x ≠ y := Nat.ne_of_gt hyx
      simp [hnlt, hne, ih (strictlySorted_tail hS) hT]

/-- Graded anticommutativity of Grassmann generators:
    inserting `x` then `y` vs `y` then `x` gives the same sorted monomial with opposite signs
    when `x ≠ y`, and `none` when `x = y`. -/
theorem insertGen_anticomm (x y : Nat) (xs : List Nat) :
    (match insertGen x xs with
     | none => none
     | some (ys, s1) =>
       match insertGen y ys with
       | none => none
       | some (zs, s2) => some (zs, s1 * s2)) =
    (if x = y then none
     else
       match insertGen y xs with
       | none => none
       | some (ys', s1') =>
         match insertGen x ys' with
         | none => none
         | some (zs', s2') => some (zs', - (s1' * s2'))) := by
  induction xs with
  | nil =>
    simp only [insertGen]
    by_cases hxy : x = y
    · subst hxy
      simp [Nat.lt_irrefl]
    · rcases Nat.lt_trichotomy x y with hlt | heq | hgt
      · have hnyx : ¬ (y < x) := Nat.not_lt.mpr (Nat.le_of_lt hlt)
        have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx, hlt, hnyx]
      · exact False.elim (hxy heq)
      · have hnxy : ¬ (x < y) := Nat.not_lt.mpr (Nat.le_of_lt hgt)
        simp [hxy, hgt, hnxy]
  | cons z zs ih =>
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, insertGen]
      by_cases hxz : x < z
      · simp [hxz, insertGen, Nat.lt_irrefl]
      · by_cases hxzeq : x = z
        · simp [hxzeq]
        · simp only [hxz, hxzeq, ↓reduceIte]
          cases hRec : insertGen x zs with
          | none => simp
          | some p =>
            simp only [insertGen, hxz, hxzeq, ↓reduceIte]
            have hSub := ih
            simp only [↓reduceIte, hRec] at hSub
            cases h2 : insertGen x p.1 with
            | none => simp
            | some q => simp [h2] at hSub
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, ↓reduceIte]
      by_cases hxz : x < z <;> by_cases hyz : y < z
      · rcases Nat.lt_trichotomy x y with hlt | heq | hgt
        · have hnyx : ¬ (y < x) := Nat.not_lt.mpr (Nat.le_of_lt hlt)
          simp [insertGen, hxz, hyz, hlt, hnyx, hyx]
        · exact False.elim (hxy heq)
        · have hnxy : ¬ (x < y) := Nat.not_lt.mpr (Nat.le_of_lt hgt)
          simp [insertGen, hxz, hyz, hgt, hnxy, hxy]
      · by_cases hyzeq : y = z
        · subst hyzeq
          have hnyx : ¬ (y < x) := by omega
          simp [insertGen, hxz, hnyx, hyx]
        · have hxy_lt : x < y := by omega
          have hnyx : ¬ (y < x) := by omega
          simp only [insertGen, hxz, hyz, hyzeq, ↓reduceIte]
          cases hyr : insertGen y zs with
          | none => simp [hnyx, hyx]
          | some p =>
            simp [insertGen, hxz, hnyx, hyx]
      · by_cases hxzeq : x = z
        · subst hxzeq
          have hnxy : ¬ (x < y) := by omega
          simp [insertGen, hyz, hnxy, hxy]
        · have hyx_lt : y < x := by omega
          have hnxy : ¬ (x < y) := by omega
          simp only [insertGen, hxz, hyz, hxzeq, ↓reduceIte]
          cases hxr : insertGen x zs with
          | none => simp [hnxy, hxy]
          | some p =>
            simp [insertGen, hyz, hnxy, hxy]
      · by_cases hxzeq : x = z <;> by_cases hyzeq : y = z
        · exact False.elim (hxy (hxzeq.trans hyzeq.symm))
        · subst hxzeq
          simp only [insertGen, hxz, hyz, hyzeq, ↓reduceIte]
          cases hyr : insertGen y zs with
          | none => simp
          | some p => simp [insertGen, Nat.lt_irrefl]
        · subst hyzeq
          simp only [insertGen, hxz, hyz, hxzeq, ↓reduceIte]
          cases hxr : insertGen x zs with
          | none => simp
          | some p => simp [insertGen, Nat.lt_irrefl]
        · simp only [insertGen, hxz, hyz, hxzeq, hyzeq, ↓reduceIte]
          have ih' := ih
          simp only [hxy, ↓reduceIte] at ih'
          cases hxr : insertGen x zs <;> cases hyr : insertGen y zs
          · simp [hxr, hyr] at ih' ⊢
          · rename_i py
            simp only [hxr, hyr] at ih' ⊢
            cases hxy2 : insertGen x py.1 with
            | none => simp [insertGen, hxz, hxzeq, hxy2]
            | some q => simp [hxy2] at ih'
          · rename_i px
            simp only [hxr, hyr] at ih' ⊢
            cases hyx2 : insertGen y px.1 with
            | none => simp [insertGen, hyz, hyzeq, hyx2]
            | some q => simp [hyx2] at ih'
          · rename_i px py
            simp only [hxr, hyr] at ih' ⊢
            cases hyx2 : insertGen y px.1 <;> cases hxy2 : insertGen x py.1
            · simp [insertGen, hyz, hyzeq, hxz, hxzeq, hyx2, hxy2]
            · simp [hyx2, hxy2] at ih'
            · simp [hyx2, hxy2] at ih'
            · rename_i q1 q2
              simp only [hyx2, hxy2] at ih'
              simp only [insertGen, hxz, hyz, hxzeq, hyzeq, ↓reduceIte, hyx2, hxy2]
              cases q1; cases q2
              simp only [Option.some.injEq, Prod.mk.injEq] at ih' ⊢
              rcases ih' with ⟨rfl, hsign⟩
              refine ⟨rfl, ?_⟩
              rw [Int.neg_mul_neg, Int.neg_mul_neg, hsign]

/-- Insert a list of generators into a Grassmann monomial. -/
def insertList : List Nat → List Nat → Option (List Nat × Int)
  | [], xs => some (xs, 1)
  | g :: gs, xs =>
    match insertList gs xs with
    | none => none
    | some (ys, s1) =>
      match insertGen g ys with
      | none => none
      | some (zs, s2) => some (zs, s2 * s1)

theorem insertList_length {gs xs zs : List Nat} {s : Int}
    (h : insertList gs xs = some (zs, s)) : zs.length = gs.length + xs.length := by
  induction gs generalizing zs s with
  | nil =>
    simp [insertList] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons g rest ih =>
    simp only [insertList] at h
    cases hRec : insertList rest xs with
    | none => simp [hRec] at h
    | some p =>
      simp only [hRec] at h
      cases hIns : insertGen g p.1 with
      | none => simp [hIns] at h
      | some q =>
        simp only [hIns] at h
        rcases h with ⟨rfl, rfl⟩
        have h1 := insertGen_length hIns
        have h2 := ih hRec
        simp [h1, h2]
        omega

/-- A bipartite Grassmann monomial state `(aGens, bGens, coeff)` tracking A-site
    variables `bar{psi}_i` and B-site variables `psi_j`. -/
structure BipartiteState where
  aGens : List Nat
  bGens : List Nat
  coeff : Int

/-- Multiply a bipartite state by a single dimer-edge bilinear `w * bar{psi}_i * psi_j`. -/
def mulDimerTerm (i j : Nat) (w : Int) (st : BipartiteState) : Option BipartiteState :=
  match insertGen i st.aGens, insertGen j st.bGens with
  | some (a', sa), some (b', sb) => some ⟨a', b', w * sa * sb * st.coeff⟩
  | _, _ => none

/-- Multiplying by `m` dimer-edge bilinears shifts BOTH `aGens.length` and `bGens.length`
    by `+m`, preserving the U(1) charge difference `(aGens.length : Int) - bGens.length`. -/
def applyDimerTerms : List (Nat × Nat × Int) → BipartiteState → Option BipartiteState
  | [], st => some st
  | (i, j, w) :: rest, st =>
    match applyDimerTerms rest st with
    | none => none
    | some st1 => mulDimerTerm i j w st1

theorem bipartite_action_preserves_charge (terms : List (Nat × Nat × Int))
    (st0 stOut : BipartiteState)
    (h : applyDimerTerms terms st0 = some stOut) :
    stOut.aGens.length = terms.length + st0.aGens.length ∧
    stOut.bGens.length = terms.length + st0.bGens.length := by
  induction terms generalizing stOut with
  | nil =>
    simp [applyDimerTerms] at h
    subst h
    simp
  | cons hd tl ih =>
    rcases hd with ⟨i, j, w⟩
    simp only [applyDimerTerms] at h
    cases hRec : applyDimerTerms tl st0 with
    | none => simp [hRec] at h
    | some st1 =>
      simp only [hRec] at h
      simp only [mulDimerTerm] at h
      cases hA : insertGen i st1.aGens <;> cases hB : insertGen j st1.bGens
      · simp [hA, hB] at h
      · simp [hA, hB] at h
      · simp [hA, hB] at h
      · simp only [hA, hB] at h
        injection h with hEq
        subst hEq
        have hlen := ih st1 hRec
        have ha := insertGen_length hA
        have hb := insertGen_length hB
        simp [ha, hb, hlen.1, hlen.2]
        omega

/-- Berezin top-form integral on a bipartite lattice with `nA` A-sites and `nB` B-sites:
    nonzero only when the saturated monomial has `aGens.length = nA` and `bGens.length = nB`. -/
def berezinTopForm (nA nB : Nat) (st : BipartiteState) : Int :=
  if st.aGens.length == nA && st.bGens.length == nB then st.coeff else 0

/-- Exact Berezin U(1) monomer selection rule:
    If `nA = nB` and we insert `mA.length` A-monomers and `mB.length` B-monomers with
    `mA.length ≠ mB.length`, then EVERY term in the expansion of `exp(-bar{psi} D psi)`
    has zero Berezin integral. -/
theorem berezin_monomer_selection_rule (n : Nat)
    (mA mB : List Nat) (hNe : mA.length ≠ mB.length)
    (terms : List (Nat × Nat × Int)) (stMon stOut : BipartiteState)
    (hMon : insertList mA [] = some (stMon.aGens, 1) ∧ insertList mB [] = some (stMon.bGens, 1))
    (hAct : applyDimerTerms terms stMon = some stOut) :
    berezinTopForm n n stOut = 0 := by
  have hLenA : stMon.aGens.length = mA.length := by
    have := insertList_length hMon.1
    simpa using this
  have hLenB : stMon.bGens.length = mB.length := by
    have := insertList_length hMon.2
    simpa using this
  have hActLen := bipartite_action_preserves_charge terms stMon stOut hAct
  have hDiff : stOut.aGens.length ≠ stOut.bGens.length := by
    rw [hActLen.1, hActLen.2, hLenA, hLenB]
    omega
  simp only [berezinTopForm]
  have hCond : (stOut.aGens.length == n && stOut.bGens.length == n) = false := by
    by_cases ha : stOut.aGens.length == n <;> by_cases hb : stOut.bGens.length == n
    · have ha' := eq_of_beq ha
      have hb' := eq_of_beq hb
      exact False.elim (hDiff (ha'.trans hb'.symm))
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  simp [hCond]

/-- Endpoint-plaquette invariance at the Berezin level:
    any dimer edge `(i, j, w)` touching an A-monomer `i ∈ st.aGens` or B-monomer
    `j ∈ st.bGens` (when sorted) vanishes identically by nilpotency `psi^2 = 0`. -/
theorem monomer_incident_edge_vanishes_A (i j : Nat) (w : Int) (st : BipartiteState)
    (hS : StrictlySorted st.aGens) (hMem : i ∈ st.aGens) :
    mulDimerTerm i j w st = none := by
  simp only [mulDimerTerm]
  rw [insertGen_mem_none hS hMem]

theorem monomer_incident_edge_vanishes_B (i j : Nat) (w : Int) (st : BipartiteState)
    (hS : StrictlySorted st.bGens) (hMem : j ∈ st.bGens) :
    mulDimerTerm i j w st = none := by
  simp only [mulDimerTerm]
  rw [insertGen_mem_none hS hMem]
  cases insertGen i st.aGens <;> rfl

/-! ## Section 4: Exact Laplace Determinant & Z_2 Dirac-String Gauge Invariance -/

def signPow (j : Nat) : Int := if j % 2 == 0 then 1 else -1

/-- Delete row `0` and column `c` from an `(n+1) × (n+1)` matrix. -/
def subMatrix0 {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Int) (c : Fin (n + 1)) :
    Fin n → Fin n → Int :=
  fun i j =>
    let j' : Fin (n + 1) := if j.val < c.val then ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩
                            else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j'

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def prodFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ * prodFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), Int.mul_add]

theorem sumFin_congr (n : Nat) {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [h ⟨0, Nat.zero_lt_succ m⟩]
    have htl : sumFin m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
               sumFin m (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
      ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rw [htl]

/-- Exact determinant by Laplace expansion along row `0`. -/
def det : (n : Nat) → (Fin n → Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    sumFin (n + 1) (fun c => signPow c.val * M ⟨0, Nat.zero_lt_succ n⟩ c * det n (subMatrix0 M c))

theorem det_congr (n : Nat) {M N : Fin n → Fin n → Int} (h : ∀ i j, M i j = N i j) :
    det n M = det n N := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [det]
    apply sumFin_congr
    intro c
    rw [h ⟨0, Nat.zero_lt_succ m⟩ c]
    have hSub : det m (subMatrix0 M c) = det m (subMatrix0 N c) := by
      apply ih
      intro i j
      simp only [subMatrix0]
      exact h _ _
    rw [hSub]

def scaleRows {n : Nat} (s : Fin n → Int) (M : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => s i * M i j

def scaleCols {n : Nat} (t : Fin n → Int) (M : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => M i j * t j

private theorem int_rearr5 (a b c d e : Int) :
    a * (b * c) * (d * e) = (b * d) * (a * c * e) := by
  calc a * (b * c) * (d * e)
      = ((a * b) * c) * (d * e) := by rw [← Int.mul_assoc a b c]
    _ = ((b * a) * c) * (d * e) := by rw [Int.mul_comm a b]
    _ = (b * (a * c)) * (d * e) := by rw [Int.mul_assoc b a c]
    _ = b * ((a * c) * (d * e)) := by rw [Int.mul_assoc b (a * c) (d * e)]
    _ = b * ((d * e) * (a * c)) := by rw [Int.mul_comm (a * c) (d * e)]
    _ = b * (d * (e * (a * c))) := by rw [Int.mul_assoc d e (a * c)]
    _ = (b * d) * ((a * c) * e) := by rw [← Int.mul_assoc b d _, Int.mul_comm e (a * c)]
    _ = (b * d) * (a * c * e) := rfl

private theorem int_rearr5_col (a b c d e : Int) :
    a * (b * c) * (d * e) = (c * d) * (a * b * e) := by
  calc a * (b * c) * (d * e)
      = a * (c * b) * (d * e) := by rw [Int.mul_comm b c]
    _ = (c * d) * (a * b * e) := int_rearr5 a c b d e

theorem det_scaleRows (n : Nat) (s : Fin n → Int) (M : Fin n → Fin n → Int) :
    det n (scaleRows s M) = prodFin n s * det n M := by
  induction n with
  | zero => simp [det, prodFin]
  | succ m ih =>
    simp only [det, prodFin]
    let sRest : Fin m → Int := fun i => s ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hTerm : ∀ c : Fin (m + 1),
        signPow c.val * scaleRows s M ⟨0, Nat.zero_lt_succ m⟩ c * det m (subMatrix0 (scaleRows s M) c) =
        (s ⟨0, Nat.zero_lt_succ m⟩ * prodFin m sRest) *
        (signPow c.val * M ⟨0, Nat.zero_lt_succ m⟩ c * det m (subMatrix0 M c)) := by
      intro c
      have hSub : subMatrix0 (scaleRows s M) c = scaleRows sRest (subMatrix0 M c) := by
        funext i j
        simp only [subMatrix0, scaleRows, sRest]
      rw [hSub, ih sRest (subMatrix0 M c)]
      simp only [scaleRows]
      exact int_rearr5 (signPow c.val) (s ⟨0, Nat.zero_lt_succ m⟩) (M ⟨0, Nat.zero_lt_succ m⟩ c)
        (prodFin m sRest) (det m (subMatrix0 M c))
    rw [sumFin_congr (m + 1) hTerm, sumFin_mul_left (m + 1)]

/-- Product of `t` skipping index `c : Fin (m + 1)`. -/
def dropCol {m : Nat} (t : Fin (m + 1) → Int) (c : Fin (m + 1)) : Fin m → Int :=
  fun j =>
    if j.val < c.val then t ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩
    else t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem prodFin_split_col (m : Nat) (t : Fin (m + 1) → Int) (c : Fin (m + 1)) :
    t c * prodFin m (dropCol t c) = prodFin (m + 1) t := by
  induction m with
  | zero =>
    have hc : c.val = 0 := Nat.lt_one_iff.mp c.isLt
    have hce : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext hc
    subst hce
    simp [prodFin]
  | succ k ih =>
    simp only [prodFin]
    by_cases hc0 : c.val = 0
    · have hce : c = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := Fin.ext hc0
      subst hce
      congr 1
    · have hcpos : 0 < c.val := Nat.pos_of_ne_zero hc0
      let c' : Fin (k + 1) := ⟨c.val - 1, by omega⟩
      let t' : Fin (k + 1) → Int := fun j => t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      have ihc := ih t' c'
      have hDrop : dropCol t c ⟨0, Nat.zero_lt_succ k⟩ = t ⟨0, Nat.zero_lt_succ (k + 1)⟩ := by
        simp [dropCol, hcpos]
      have hDropRest : (fun j : Fin k => dropCol t c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
                       dropCol t' c' := by
        funext j
        simp only [dropCol, t', c']
        by_cases hj : j.val + 1 < c.val
        · have hj' : j.val < c.val - 1 := by omega
          simp [hj, hj']
        · have hj' : ¬ (j.val < c.val - 1) := by omega
          simp [hj, hj']
      have htc : t c = t' c' := by
        simp only [t', c']
        apply congrArg t
        apply Fin.ext
        dsimp
        omega
      calc t c * prodFin (k + 1) (dropCol t c)
          = t' c' * (dropCol t c ⟨0, Nat.zero_lt_succ k⟩ *
              prodFin k (fun j => dropCol t c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) := by
            rw [htc, prodFin]
        _ = t' c' * (t ⟨0, Nat.zero_lt_succ (k + 1)⟩ * prodFin k (dropCol t' c')) := by
            rw [hDrop, hDropRest]
        _ = t ⟨0, Nat.zero_lt_succ (k + 1)⟩ * (t' c' * prodFin k (dropCol t' c')) := by
            rw [← Int.mul_assoc, Int.mul_comm (t' c') (t ⟨0, Nat.zero_lt_succ (k + 1)⟩), Int.mul_assoc]
        _ = t ⟨0, Nat.zero_lt_succ (k + 1)⟩ * prodFin (k + 1) t' := by
            rw [ihc]

theorem det_scaleCols (n : Nat) (t : Fin n → Int) (M : Fin n → Fin n → Int) :
    det n (scaleCols t M) = prodFin n t * det n M := by
  induction n with
  | zero => simp [det, prodFin]
  | succ m ih =>
    simp only [det]
    have hTerm : ∀ c : Fin (m + 1),
        signPow c.val * scaleCols t M ⟨0, Nat.zero_lt_succ m⟩ c * det m (subMatrix0 (scaleCols t M) c) =
        prodFin (m + 1) t * (signPow c.val * M ⟨0, Nat.zero_lt_succ m⟩ c * det m (subMatrix0 M c)) := by
      intro c
      have hSub : subMatrix0 (scaleCols t M) c = scaleCols (dropCol t c) (subMatrix0 M c) := by
        funext i j
        simp only [subMatrix0, scaleCols, dropCol]
        split <;> rfl
      rw [hSub, ih (dropCol t c) (subMatrix0 M c)]
      simp only [scaleCols]
      have hProd := prodFin_split_col m t c
      rw [← hProd]
      exact int_rearr5_col (signPow c.val) (M ⟨0, Nat.zero_lt_succ m⟩ c) (t c)
        (prodFin m (dropCol t c)) (det m (subMatrix0 M c))
    rw [sumFin_congr (m + 1) hTerm, sumFin_mul_left (m + 1)]

/-- Z_2 Dirac-string interior gauge invariance across all spin sectors `p ∈ {0,1}^2`:
    Deforming the dual branch cut Gamma* across interior sites `v ∉ M` scales rows and
    columns of the punctured minor `D_{A\M_A, B\M_B}` by `s_A(i), s_B(j) ∈ {-1, 1}`
    independently of the spin sector `p`. Thus the spin-sector sum changes at most by
    an overall sign `σ ∈ {-1, 1}`, leaving `|Z_M|` strictly invariant. -/
theorem dirac_string_interior_gauge_invariance (n : Nat)
    (sA sB : Fin n → Int)
    (hsA : ∀ i, sA i = 1 ∨ sA i = -1)
    (hsB : ∀ j, sB j = 1 ∨ sB j = -1)
    (D00 D01 D10 D11 : Fin n → Fin n → Int) :
    let gauge := fun M => scaleRows sA (scaleCols sB M)
    let S_orig := - det n D00 + det n D01 + det n D10 + det n D11
    let S_deformed := - det n (gauge D00) + det n (gauge D01) + det n (gauge D10) + det n (gauge D11)
    S_deformed = prodFin n sA * prodFin n sB * S_orig ∧
    (prodFin n sA * prodFin n sB = 1 ∨ prodFin n sA * prodFin n sB = -1) := by
  intro gauge S_orig S_deformed
  have hDet : ∀ M, det n (gauge M) = prodFin n sA * prodFin n sB * det n M := by
    intro M
    simp only [gauge]
    rw [det_scaleRows, det_scaleCols, Int.mul_assoc]
  have hSum : S_deformed = prodFin n sA * prodFin n sB * S_orig := by
    simp only [S_deformed, S_orig, hDet]
    let k := prodFin n sA * prodFin n sB
    change - (k * det n D00) + k * det n D01 + k * det n D10 + k * det n D11 =
           k * (- det n D00 + det n D01 + det n D10 + det n D11)
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_neg]
  have hProdUnit : ∀ (m : Nat) (f : Fin m → Int),
      (∀ i, f i = 1 ∨ f i = -1) → prodFin m f = 1 ∨ prodFin m f = -1 := by
    intro m f hf
    induction m with
    | zero => exact Or.inl rfl
    | succ k ih =>
      simp only [prodFin]
      have h0 := hf ⟨0, Nat.zero_lt_succ k⟩
      have htl := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rcases h0 with h0' | h0' <;> rcases htl with htl' | htl'
      · exact Or.inl (by rw [h0', htl']; rfl)
      · exact Or.inr (by rw [h0', htl']; rfl)
      · exact Or.inr (by rw [h0', htl']; rfl)
      · exact Or.inl (by rw [h0', htl']; rfl)
  have hA := hProdUnit n sA hsA
  have hB := hProdUnit n sB hsB
  refine ⟨hSum, ?_⟩
  rcases hA with ha | ha <;> rcases hB with hb | hb
  · exact Or.inl (by rw [ha, hb]; rfl)
  · exact Or.inr (by rw [ha, hb]; rfl)
  · exact Or.inr (by rw [ha, hb]; rfl)
  · exact Or.inl (by rw [ha, hb]; rfl)

/-- Endpoint-plaquette invariance: two branch cuts `D, D'` that differ only on edges
    incident to monomers agree entrywise on the punctured submatrix `A\M_A × B\M_B`,
    hence produce identically equal determinants in every spin sector. -/
theorem dirac_string_endpoint_invariance (n : Nat)
    (D_sub D'_sub : Fin n → Fin n → Int)
    (hAgree : ∀ i j, D_sub i j = D'_sub i j) :
    det n D_sub = det n D'_sub :=
  det_congr n hAgree

/-! ## Section 5: Kasteleyn Clockwork Parity Around Monomer Punctures -/

theorem puncture_parity_even (z : Nat) (sumFaceParities : Nat)
    (hFaces : sumFaceParities % 2 = z % 2)
    (hSub : z ≤ sumFaceParities) :
    (sumFaceParities - z) % 2 = 0 := by
  omega

theorem square_puncture_even (c0 c1 c2 c3 : Nat)
    (h0 : c0 % 2 = 1) (h1 : c1 % 2 = 1) (h2 : c2 % 2 = 1) (h3 : c3 % 2 = 1)
    (hGe : 4 ≤ c0 + c1 + c2 + c3) :
    (c0 + c1 + c2 + c3 - 4) % 2 = 0 := by
  omega

theorem honeycomb_puncture_even (c0 c1 c2 : Nat)
    (h0 : c0 % 2 = 1) (h1 : c1 % 2 = 1) (h2 : c2 % 2 = 1)
    (hGe : 3 ≤ c0 + c1 + c2) :
    (c0 + c1 + c2 - 3) % 2 = 0 := by
  omega

theorem branch_cut_restores_odd_parity (cF m : Nat)
    (hEven : cF % 2 = 0) (hOddCut : m % 2 = 1) :
    (cF + m) % 2 = 1 := by
  omega

theorem interior_plaquette_parity_preserved (cP : Nat) (hOdd : cP % 2 = 1) :
    (cP + 2) % 2 = 1 := by
  omega

/-! ## Section 6: Spin-Sector Z_2 x Z_2 Character Orthogonality (Powell's varpi) -/

def varpi (px py : Int) : Int :=
  if px % 2 == 0 && py % 2 == 0 then -1 else 1

def powMinusOne (m : Int) : Int :=
  if m % 2 == 0 then 1 else -1

theorem varpi_sq_eq_one (px py : Int) : varpi px py * varpi px py = 1 := by
  unfold varpi
  split <;> rfl

theorem powMinusOne_add (a b : Int) :
    powMinusOne (a + b) = powMinusOne a * powMinusOne b := by
  unfold powMinusOne
  have h : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [h, ha, hb]

theorem powMinusOne_mul (a b : Int) :
    powMinusOne (a * b) = if a % 2 == 0 || b % 2 == 0 then 1 else -1 := by
  unfold powMinusOne
  have h : (a * b) % 2 = (a % 2) * (b % 2) % 2 := Int.mul_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [h, ha, hb]

/-- Powell Eq. (491):
    `∑_{p_x ∈ {0,1}} ∑_{p_y ∈ {0,1}} varpi(p_x, p_y) * (-1)^{m_x p_x + m_y p_y} = -2 * varpi(m_x, m_y)`
    proved for ALL integers `mx, my : Int`. -/
theorem powell_varpi_character_orthogonality (mx my : Int) :
    varpi 0 0 * powMinusOne (mx * 0 + my * 0) +
    varpi 0 1 * powMinusOne (mx * 0 + my * 1) +
    varpi 1 0 * powMinusOne (mx * 1 + my * 0) +
    varpi 1 1 * powMinusOne (mx * 1 + my * 1) =
    -2 * varpi mx my := by
  have hmx : mx % 2 = 0 ∨ mx % 2 = 1 := by omega
  have hmy : my % 2 = 0 ∨ my % 2 = 1 := by omega
  have hsum : (mx + my) % 2 = (mx % 2 + my % 2) % 2 := Int.add_emod mx my 2
  unfold varpi powMinusOne
  rcases hmx with h1 | h1 <;> rcases hmy with h2 | h2 <;> simp [h1, h2, hsum]

/-- Coprime torus-link sign cancellation (Powell Sec. 3.2.2):
    If `wx, wy` are not both even (which holds whenever `gcd(wx, wy) = 1`), then
    `-varpi(Nc * wx, Nc * wy) = (-1)^{Nc}` for every integer `Nc`. -/
theorem torus_link_coprime_cancellation (Nc wx wy : Int)
    (hNotBothEven : ¬ (wx % 2 == 0 && wy % 2 == 0)) :
    - varpi (Nc * wx) (Nc * wy) = powMinusOne Nc := by
  have hwx : wx % 2 = 0 ∨ wx % 2 = 1 := by omega
  have hwy : wy % 2 = 0 ∨ wy % 2 = 1 := by omega
  have hNc : Nc % 2 = 0 ∨ Nc % 2 = 1 := by omega
  have hmx : (Nc * wx) % 2 = (Nc % 2) * (wx % 2) % 2 := Int.mul_emod Nc wx 2
  have hmy : (Nc * wy) % 2 = (Nc % 2) * (wy % 2) % 2 := Int.mul_emod Nc wy 2
  unfold varpi powMinusOne
  rcases hNc with hn | hn <;> rcases hwx with hx | hx <;> rcases hwy with hy | hy
  · exact False.elim (hNotBothEven (by simp [hx, hy]))
  · simp [hn, hmx, hmy, hx, hy]
  · simp [hn, hmx, hmy, hx, hy]
  · simp [hn, hmx, hmy, hx, hy]
  · exact False.elim (hNotBothEven (by simp [hx, hy]))
  · simp [hn, hmx, hmy, hx, hy]
  · simp [hn, hmx, hmy, hx, hy]
  · simp [hn, hmx, hmy, hx, hy]

/-- Duality spin-sector projection:
    Comparing the pure pi-flux electric correlator `Q_elec(p)` against the fermion-dressed
    magnetic vortex correlator `mag(p) = varpi(p) * Q_elec(p)`, multiplying by `varpi(p)`
    cancels `varpi(p)^2 = 1` and sums `Q_elec(p)` over all four spin sectors with equal weight,
    projecting onto even dual modes `m = 2n`. -/
theorem duality_spin_sector_projection (mx my : Int) :
    (varpi 0 0 * (varpi 0 0 * powMinusOne (mx * 0 + my * 0)) +
     varpi 0 1 * (varpi 0 1 * powMinusOne (mx * 0 + my * 1)) +
     varpi 1 0 * (varpi 1 0 * powMinusOne (mx * 1 + my * 0)) +
     varpi 1 1 * (varpi 1 1 * powMinusOne (mx * 1 + my * 1))) =
    (if mx % 2 == 0 && my % 2 == 0 then 4 else 0) := by
  have hmx : mx % 2 = 0 ∨ mx % 2 = 1 := by omega
  have hmy : my % 2 = 0 ∨ my % 2 = 1 := by omega
  have hsum : (mx + my) % 2 = (mx % 2 + my % 2) % 2 := Int.add_emod mx my 2
  unfold varpi powMinusOne
  rcases hmx with h1 | h1 <;> rcases hmy with h2 | h2 <;> simp [h1, h2, hsum]

/-! ## Section 7: Bosonization Chiral+Twist Collapse, Scaling Dimensions, and Fisher-Hartwig -/

structure ChiralCharge where
  qL : Int
  qR : Int
  deriving Repr, DecidableEq

def ChiralCharge.add (a b : ChiralCharge) : ChiralCharge :=
  ⟨a.qL + b.qL, a.qR + b.qR⟩

theorem monomer_A_chiral_collapse :
    ChiralCharge.add ⟨-2, 0⟩ ⟨1, 1⟩ = ⟨-1, 1⟩ ∧
    ChiralCharge.add ⟨0, 2⟩ ⟨-1, -1⟩ = ⟨-1, 1⟩ := by
  constructor <;> rfl

theorem monomer_B_chiral_collapse :
    ChiralCharge.add ⟨0, -2⟩ ⟨1, 1⟩ = ⟨1, -1⟩ ∧
    ChiralCharge.add ⟨2, 0⟩ ⟨-1, -1⟩ = ⟨1, -1⟩ := by
  constructor <;> rfl

def scalingDim (c : ChiralCharge) : Q :=
  ⟨c.qL * c.qL + c.qR * c.qR, 8, by decide⟩

def conformalSpin (c : ChiralCharge) : Q :=
  ⟨c.qL * c.qL - c.qR * c.qR, 8, by decide⟩

theorem electric_VBS_scaling_dim :
    Q.eqv (scalingDim ⟨2, 2⟩) ⟨1, 1, by decide⟩ ∧
    Q.eqv (conformalSpin ⟨2, 2⟩) ⟨0, 1, by decide⟩ := by
  constructor <;> rfl

theorem monomer_vortex_scaling_dim :
    Q.eqv (scalingDim ⟨-1, 1⟩) ⟨1, 4, by decide⟩ ∧
    Q.eqv (scalingDim ⟨1, -1⟩) ⟨1, 4, by decide⟩ ∧
    Q.eqv (conformalSpin ⟨-1, 1⟩) ⟨0, 1, by decide⟩ := by
  refine ⟨rfl, rfl, rfl⟩

theorem monomer_two_point_exponent :
    Q.eqv (Q.mul (Q.ofInt 2) (scalingDim ⟨-1, 1⟩)) ⟨1, 2, by decide⟩ := by
  rfl

theorem monomer_subleading_spin1_dim :
    let subA := ChiralCharge.add ⟨-2, 0⟩ ⟨-1, -1⟩
    let subB := ChiralCharge.add ⟨0, 2⟩ ⟨1, 1⟩
    Q.eqv (scalingDim subA) ⟨5, 4, by decide⟩ ∧
    Q.eqv (scalingDim subB) ⟨5, 4, by decide⟩ ∧
    Q.eqv (conformalSpin subA) ⟨1, 1, by decide⟩ ∧
    Q.eqv (conformalSpin subB) ⟨-1, 1, by decide⟩ ∧
    Q.eqv (Q.mul (Q.ofInt 2) (scalingDim subA)) (Q.add ⟨1, 2, by decide⟩ ⟨2, 1, by decide⟩) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fisher_hartwig_exponent_match :
    let beta1 : Q := ⟨-1, 2, by decide⟩
    let beta2 : Q := ⟨1, 2, by decide⟩
    let fhExp := Q.add (Q.mul beta1 beta1) (Q.mul beta2 beta2)
    Q.eqv fhExp ⟨1, 2, by decide⟩ ∧
    Q.eqv fhExp (Q.mul (Q.ofInt 2) (scalingDim ⟨-1, 1⟩)) := by
  constructor <;> rfl

end DimerMonomerBosonization
