module

public import ProverAsm.Bus.X64.Balance.Steps.Tasks
public import ProverAsm.Bus.X64.Balance.Steps.FilledClone
public import ProverAsm.Bus.X64.Balance.Steps.RunShapes

/-!
# `prove_balance`'s windows, run (1993 to 1958)

A shape's windows of two neighbour blocks: for each the delta's terms, one term of the second block at a time, then the
block pushed onto `filled`.

- `term_run`: a new or found term into the delta (2064 or 2128 to 2087);
- `index_run`, `col_run`, `prod_run`: the search of term `t`'s source among the delta's entries, by the source's tag;
- `delta_run`: the second block's terms from term `t` (2034): the window's delta (2168);
- `filled_run`: the window's block pushed onto `filled` (2168 to 1985);
- `wins_run`: the windows from window `j` (1993), past the last (1958).

Each loop counts down what is left: the delta's entries (below `2 ^ 60`, by the buffer's size), the block's terms (at
most `2 ^ 40`), the group's blocks (at most 201).

Open premises: `BalanceInputs` (the call of `prove_balance`), `RustAllocSpec`, `FreeSpec` (the allocator),
`MemcpySpec` (the C library), `LeafBlockGrowOneSpec`, `TermGrowOneSpec` (the proofs of the two `grow_one`s).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Sort (InsertionUUSpec IpnsortUUSpec InsertionBlocksSpec DriftsortBlocksSpec)
open ProverAsm.Contract.Bus.BalanceCallees (LeafBlockGrowOneSpec TermGrowOneSpec)
open ProverAsm.Model.Bus.Leaves (LeafBlock)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}
  {st : MachineState}

local notation "IN" => InB rt S σ0 a m0 k
local notation "EV" => Eventually (step1 Host.exe)
local notation "PL" => Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k
local notation "BI" => BalanceInputs rt S σ0 a m0


/-- **A new term** (2064) pushed onto the delta (2085). -/
theorem newterm_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hgt : TermGrowOneSpec rt Sr)
    (hA : IN c2064 (Q2064 bks i j t) st) : EV (fun st' => AtStop st' ∨ IN c2085 (Q2085 bks i j t) st') st := by
  have hS : fsz ≤ S := by omega
  have h2075 : ∀ st1, IN c2075 (Q2075 bks i j t) st1 →
      EV (fun st' => AtStop st' ∨ IN c2085 (Q2085 bks i j t) st') st1 := fun st1 ⟨g1, h1⟩ =>
          (step_c2075 hp h hS h1).mono fun _ h => .inr h
  obtain ⟨g, hA⟩ := hA
  refine (step_c2064 hp h hS hA).bind fun st1 h1 => ?_
  rcases h1 with ⟨g1, h1 | h1⟩
  · exact h2075 st1 ⟨_, h1⟩
  refine (step_c2069 hp h hSr hgt h1).bind fun st2 h2 => ?_
  rcases h2 with ⟨g2, h2⟩ | h2
  · exact (step_c2070 hp h hS h2).bind h2075
  · exact .done _ (.inl h2)

/-- **A term into the delta**, new (2064) or found at entry `e` (2128), to the terms' loop (2087). -/
theorem term_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hgt : TermGrowOneSpec rt Sr)
    (hA : IN c2064 (Q2064 bks i j t) st ∨ IN c2128 (Q2128 bks i j t e) st) :
    EV (fun st' => AtStop st' ∨ IN c2087 (Q2087 bks i j t) st') st := by
  have hS : fsz ≤ S := by omega
  have h2085 : ∀ st1, IN c2085 (Q2085 bks i j t) st1 →
      EV (fun st' => AtStop st' ∨ IN c2087 (Q2087 bks i j t) st') st1 := fun st1 ⟨g1, h1⟩ =>
          (step_c2085 hp h hS h1).mono fun _ h => .inr h
  rcases hA with hA | ⟨g, hA⟩
  · refine (newterm_run hp h hSr hgt hA).bind fun st1 h1 => ?_
    rcases h1 with h1 | h1
    · exact .done _ (.inl h1)
    · exact h2085 st1 h1
  · refine (step_c2128 hp h hS hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, h1 | h1⟩
    · exact .done _ (.inr ⟨_, h1⟩)
    refine (step_c2151 hp h hS h1).bind fun st2 ⟨g2, h2⟩ => ?_
    exact (step_c2153 hp h hS h2).bind h2085

omit [Host] in
/-- The entry searched is one of the delta's, whose buffer is at most `2 ^ 64` bytes. -/
theorem srch_lt {τ : Nat} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (h : SrchQ bks i j t e τ L g d) : e < 2 ^ 60 := by
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, -, -, hV, -, -, -, -, -, -, -, he, -⟩ := h
  have h1 := hV.1.1
  have h2 := hV.1.2.1
  omega

/-- **The search among the delta's entries** for a column from entry `e` (2102): the term added (2087), or a stop. -/
theorem col_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hgt : TermGrowOneSpec rt Sr) :
    ∀ (n e : Nat) (st : MachineState), 2 ^ 60 ≤ e + n → IN c2102 (Q2102 bks i j t e) st →
      EV (fun st' => AtStop st' ∨ IN c2087 (Q2087 bks i j t) st') st := by
  have hS : fsz ≤ S := by omega
  intro n
  induction n with
  | zero =>
    rintro e st hn ⟨g, hA⟩
    obtain ⟨-, -, σ, L, -, -, hq⟩ := hA.p
    have := srch_lt hq
    omega
  | succ n ih =>
    rintro e st hn ⟨g, hA⟩
    refine (step_c2102 hp h hS hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, h1 | h1⟩
    · refine (step_c2097 hp h hS h1).bind fun st2 h2 => ?_
      rcases h2 with ⟨g2, h2 | h2⟩
      · exact term_run (e := e) hp h hSr hgt (.inl ⟨_, h2⟩)
      · exact ih (e + 1) st2 (by omega) ⟨_, h2⟩
    · exact term_run hp h hSr hgt (.inr ⟨_, h1⟩)

/-- **The search among the delta's entries** for a product from entry `e` (2118): the term added (2087), or a stop. -/
theorem prod_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hgt : TermGrowOneSpec rt Sr) :
    ∀ (n e : Nat) (st : MachineState), 2 ^ 60 ≤ e + n → IN c2118 (Q2118 bks i j t e) st →
      EV (fun st' => AtStop st' ∨ IN c2087 (Q2087 bks i j t) st') st := by
  have hS : fsz ≤ S := by omega
  intro n
  induction n with
  | zero =>
    rintro e st hn ⟨g, hA⟩
    obtain ⟨-, -, σ, L, -, -, hq⟩ := hA.p
    have := srch_lt hq
    omega
  | succ n ih =>
    rintro e st hn ⟨g, hA⟩
    refine (step_c2118 hp h hS hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, h1 | h1⟩
    · refine (step_c2113 hp h hS h1).bind fun st2 h2 => ?_
      rcases h2 with ⟨g2, h2 | h2⟩
      · exact term_run (e := e) hp h hSr hgt (.inl ⟨_, h2⟩)
      · exact ih (e + 1) st2 (by omega) ⟨_, h2⟩
    · exact term_run hp h hSr hgt (.inr ⟨_, h1⟩)

/-- **The search among the delta's entries** for the index from entry `e` (2057): the term added (2087), or a stop. -/
theorem index_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hgt : TermGrowOneSpec rt Sr) :
    ∀ (n e : Nat) (st : MachineState), 2 ^ 60 ≤ e + n → IN c2057 (Q2057 bks i j t e) st →
      EV (fun st' => AtStop st' ∨ IN c2087 (Q2087 bks i j t) st') st := by
  have hS : fsz ≤ S := by omega
  intro n
  induction n with
  | zero =>
    rintro e st hn ⟨g, hA⟩
    obtain ⟨-, -, σ, L, -, -, hq⟩ := hA.p
    have := srch_lt hq
    omega
  | succ n ih =>
    rintro e st hn ⟨g, hA⟩
    refine (step_c2057 hp h hS hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, h1 | h1 | h1⟩
    · exact term_run hp h hSr hgt (.inr ⟨_, h1⟩)
    · exact ih (e + 1) st1 (by omega) ⟨_, h1⟩
    · exact term_run (e := e) hp h hSr hgt (.inl ⟨_, h1⟩)

/-- **The terms' loop** of window `j` from term `t` (2034): a stop, or the window's delta (2168). -/
theorem delta_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hgt : TermGrowOneSpec rt Sr) :
    ∀ (n t : Nat) (st : MachineState), 2 ^ 40 ≤ t + n → IN c2034 (Q2034 bks i j t) st →
      EV (fun st' => AtStop st' ∨ IN c2168 (Q2168 bks i j) st') st := by
  have hS : fsz ≤ S := by omega
  intro n
  induction n with
  | zero =>
    rintro t st hn ⟨g, hA⟩
    obtain ⟨-, -, σ, L, -, -, w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, -, hC, -⟩ := hA.p
    obtain ⟨hW, -, -, ht, -⟩ := hC
    have := hW.1.terms_le (j + 1) hW.2.2.2.2.1
    omega
  | succ n ih =>
    rintro t st hn ⟨g, hA⟩
    have h2087 : ∀ st1, AtStop st1 ∨ IN c2087 (Q2087 bks i j t) st1 →
        EV (fun st' => AtStop st' ∨ IN c2168 (Q2168 bks i j) st') st1 := fun st1 h1 => by
      rcases h1 with h1 | ⟨g1, h1⟩
      · exact .done _ (.inl h1)
      refine (step_c2087 hp h hS h1).bind fun st2 h2 => ?_
      rcases h2 with ⟨g2, h2 | h2⟩
      · exact ih (t + 1) st2 (by omega) ⟨_, h2⟩
      · exact .done _ (.inr ⟨_, h2⟩)
    refine (step_c2034 hp h hS hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, h1 | h1 | h1 | h1⟩
    · exact (term_run (e := 0) hp h hSr hgt (.inl ⟨_, h1⟩)).bind h2087
    · exact (col_run hp h hSr hgt (2 ^ 60) 0 st1 (by omega) ⟨_, h1⟩).bind h2087
    · exact (prod_run hp h hSr hgt (2 ^ 60) 0 st1 (by omega) ⟨_, h1⟩).bind h2087
    · exact (index_run hp h hSr hgt (2 ^ 60) 0 st1 (by omega) ⟨_, h1⟩).bind h2087

/-- **Window `j`'s delta pushed as `filled`'s next block** (1971 to 1985). -/
theorem push1971 (hp : PL) (h : BI) (hS : fsz ≤ S) (hA : IN c1971 (Q1971 bks i j) st) :
    EV (IN c1985 (Q1985 bks i j)) st := by
  obtain ⟨g, hA⟩ := hA
  exact (step_c1971 hp h hS hA).bind fun _ ⟨_, h1⟩ => step_c1974 hp h hS h1

/-- **The clone pushed as `filled`'s next block** (2217 to 1985), the delta freed. -/
theorem push2217 (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hfree : FreeSpec rt Sr)
    (hgb : LeafBlockGrowOneSpec rt Sr) (hA : IN c2217 (Q2217 bks i j) st) :
    EV (fun st' => AtStop st' ∨ IN c1985 (Q1985 bks i j) st') st := by
  have hS : fsz ≤ S := by omega
  have h2224 : ∀ st1, IN c2224 (Q2224 bks i j) st1 →
      EV (fun st' => AtStop st' ∨ IN c1985 (Q1985 bks i j) st') st1 := fun st1 ⟨g1, h1⟩ => by
    refine (step_c2224 hp h hS h1).bind fun st2 ⟨g2, h2⟩ => ?_
    refine (step_c2227 hp h hS h2).bind fun st3 h3 => ?_
    rcases h3 with ⟨g3, h3 | h3⟩
    · exact .done _ (.inr ⟨_, h3⟩)
    refine (step_c2242 hp h hSr hfree h3).bind fun st4 ⟨g4, h4⟩ => ?_
    exact (step_c2243 hp h hS h4).mono fun _ h => .inr h
  obtain ⟨g, hA⟩ := hA
  refine (step_c2217 hp h hS hA).bind fun st1 h1 => ?_
  rcases h1 with ⟨g1, h1 | h1⟩
  · exact h2224 st1 ⟨_, h1⟩
  refine (step_c2223 hp h hSr hgb h1).bind fun st2 h2 => ?_
  rcases h2 with h2 | h2
  · exact h2224 st2 h2
  · exact .done _ (.inl h2)

/-- **Window `j`'s block pushed onto `filled`** (2168 to 1985): the delta, or a clone of `group[j + 1]`. -/
theorem filled_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hcpy : MemcpySpec Sr) (hgb : LeafBlockGrowOneSpec rt Sr) (hA : IN c2168 (Q2168 bks i j) st) :
    EV (fun st' => AtStop st' ∨ IN c1985 (Q1985 bks i j) st') st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨g, hA⟩ := hA
  refine (step_c2168 hp h hS hA).bind fun st1 ⟨g1, h1⟩ => ?_
  refine (step_c2169 hp h hS h1).bind fun st2 h2 => ?_
  rcases h2 with ⟨g2, h2 | h2 | h2 | h2⟩
  · exact push2217 hp h hSr hfree hgb ⟨_, h2⟩
  · refine (step_c2204 hp h hSr hral h2).bind fun st3 ⟨g3, h3⟩ => ?_
    refine (step_c2205 hp h hS h3).bind fun st4 h4 => ?_
    rcases h4 with h4 | ⟨g4, h4⟩
    · exact .done _ (.inl h4)
    refine (step_c2211 hp h hSr hcpy h4).bind fun st5 h5 => ?_
    rcases h5 with ⟨g5, h5⟩ | h5
    · exact (step_c2212 hp h hS h5).bind fun _ h6 => push2217 hp h hSr hfree hgb h6
    · exact .done _ (.inl h5)
  · exact (push1971 hp h hS ⟨_, h2⟩).mono fun _ h => .inr h
  · refine (step_c2185 hp h hSr hgb h2).bind fun st3 h3 => ?_
    rcases h3 with ⟨g3, h3⟩ | h3
    · exact (step_c2186 hp h hS h3).bind fun _ h4 => (push1971 hp h hS h4).mono fun _ h => .inr h
    · exact .done _ (.inl h3)

/-- **Window `j`'s first block's terms copied** (1993 to 2023). -/
theorem dcopy_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr) (hcpy : MemcpySpec Sr)
    (hA : IN c1993 (Q1993 bks i j) st) : EV (fun st' => AtStop st' ∨ IN c2023 (Q2023 bks i j) st') st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨g, hA⟩ := hA
  refine (step_c1993 hp h hS hA).bind fun st1 ⟨g1, h1⟩ => ?_
  refine (step_c1995 hp h hS h1).bind fun st2 h2 => ?_
  rcases h2 with ⟨g2, h2 | h2⟩
  · exact .done _ (.inr ⟨_, h2⟩)
  refine (step_c2007 hp h hSr hral h2).bind fun st3 ⟨g3, h3⟩ => ?_
  refine (step_c2008 hp h hS h3).bind fun st4 h4 => ?_
  rcases h4 with h4 | ⟨g4, h4⟩
  · exact .done _ (.inl h4)
  refine (step_c2016 hp h hSr hcpy h4).bind fun st5 h5 => ?_
  rcases h5 with ⟨g5, h5⟩ | h5
  · exact (step_c2017 hp h hS h5).mono fun _ h => .inr h
  · exact .done _ (.inl h5)

/-- **The windows** of shape `i` from window `j` (1993): a stop, or past the last (1958). -/
theorem wins_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hcpy : MemcpySpec Sr) (hgb : LeafBlockGrowOneSpec rt Sr) (hgt : TermGrowOneSpec rt Sr) :
    ∀ (n j : Nat) (st : MachineState), 201 ≤ j + n → IN c1993 (Q1993 bks i j) st →
      EV (fun st' => AtStop st' ∨ IN c1958 (Q1958 bks i) st') st := by
  have hS : fsz ≤ S := by omega
  intro n
  induction n with
  | zero =>
    rintro j st hn ⟨g, hA⟩
    obtain ⟨-, -, σ, L, -, -, w, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, -, hG, -, -, -, hj, -⟩ := hA.p
    have := hG.bs_le
    omega
  | succ n ih =>
    intro j st hn hA
    have h2168 : ∀ st1, AtStop st1 ∨ IN c2168 (Q2168 bks i j) st1 →
        EV (fun st' => AtStop st' ∨ IN c1958 (Q1958 bks i) st') st1 := fun st1 h1 => by
      rcases h1 with h1 | h1
      · exact .done _ (.inl h1)
      refine (filled_run hp h hSr hral hfree hcpy hgb h1).bind fun st2 h2 => ?_
      rcases h2 with h2 | ⟨g2, h2⟩
      · exact .done _ (.inl h2)
      refine (step_c1985 hp h hS h2).bind fun st3 h3 => ?_
      rcases h3 with ⟨g3, h3 | h3⟩
      · exact .done _ (.inr ⟨_, h3⟩)
      · exact ih (j + 1) st3 (by omega) ⟨_, h3⟩
    refine (dcopy_run hp h hSr hral hcpy hA).bind fun st1 h1 => ?_
    rcases h1 with h1 | ⟨g1, h1⟩
    · exact .done _ (.inl h1)
    refine (step_c2023 hp h hS h1).bind fun st2 h2 => ?_
    rcases h2 with ⟨g2, h2 | h2⟩
    · exact h2168 st2 (.inr ⟨_, h2⟩)
    · exact (delta_run hp h hSr hgt (2 ^ 40) 0 st2 (by omega) ⟨_, h2⟩).bind h2168

end

end

end ProverAsm.Bus.X64.Balance.Steps
