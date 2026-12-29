module

public import ProverAsm.Bus.X64.Balance.Steps.DedupLoop
public import ProverAsm.Bus.X64.Balance.Steps.Null
public import ProverAsm.Bus.X64.Balance.Steps.Empty
public import ProverAsm.Bus.X64.Balance.Steps.Reserve
public import ProverAsm.Bus.X64.Balance.Steps.GroupsHead

/-!
# `prove_balance`'s shapes, run (1584 to 1817)

From the scan's head with the model's `LeafBlock`s `bks` in the blocks' buffer, the code scans for the first block of
`kappa >= 4`, collects the pairs, sorts them, drops the duplicates and allocates the groups' buffer. It ends at a stop,
at the tasks' first `next` with no groups (2280), or at shape 0 of the groups' loop (1817).

- `scan_run`: the scan and the pairs' buffer, from block `i`;
- `pairs_run`: the pairs pushed, from block `i`, then sorted;
- `dup_run`, `dedup_run`: the pairs without their duplicates;
- `gbuf_run`: the groups' buffer.

Each loop counts down the blocks (at most 201) or the pairs (below `2 ^ 59`, by the buffer's size) not yet read.

Open premises: `BalanceInputs` (the call of `prove_balance`), `MallocSpec`, `RustAllocSpec` (the allocator),
`ReserveSpecFor`, `InsertionUUSpec`, `IpnsortUUSpec` (the proofs of these callees).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Sort (InsertionUUSpec IpnsortUUSpec InsertionBlocksSpec DriftsortBlocksSpec)
open ProverAsm.Statement.RawVec
open ProverAsm.Model.Bus.Leaves (LeafBlock)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-- **At part B's cut `c`** with the facts `Q`, for some ghosts. -/
abbrev InB [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (a : BalanceArgs) (m0 : MachineData) (k : Nat) (c : Cut2)
    (Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c (BaseB rt S σ0 m0 a c Q) g st (rtRel σ0.own)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}
  {st : MachineState}

local notation "IN" => InB rt S σ0 a m0 k
local notation "EV" => Eventually (step1 Host.exe)
local notation "PL" => Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k
local notation "BI" => BalanceInputs rt S σ0 a m0


/-- **`malloc(88)` with no block for a shape** (3965): past it the code panics. -/
theorem noblk_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr) (hA : IN c3965 Q3965 st) :
    EV AtStop st := by
  obtain ⟨g, hA⟩ := hA
  exact (step_c3965 hp h hSr hmal hA).bind fun _ ⟨_, hA1⟩ => step_c3966 hp hA1

/-- **`malloc(64)` for the pairs** (1595). -/
theorem step_c1595 (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    (hA : IN c1595 (Q1595 bks i) st) : EV (IN c1596 (Q1596 bks i)) st := by
  obtain ⟨g, hA⟩ := hA
  have hw := w1595_ok
  rw [w1595] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1595 ⟨rfl, trivial⟩
    ⟨fun st' hl => e1595_1596 h hSr hmal hA h1 hl rfl, trivial⟩

/-- **The duplicates' loop** from pair `i` (1739): a stop, or the shapes (1654). -/
theorem dup_run (hp : PL) (h : BI) (hS : fsz ≤ S) : ∀ (n i : Nat) (st : MachineState), 2 ^ 59 ≤ i + n →
    IN c1739 (Q1739 bks i) st → EV (fun st' => AtStop st' ∨ IN c1654 (Q1654 bks) st') st := by
  intro n
  induction n with
  | zero =>
    rintro i st hn ⟨g, hA⟩
    obtain ⟨-, -, σ, L, -, -, L0, p, ks, cap, ys, w, zs, hc, -, -, hi, -⟩ := hA.p
    obtain ⟨-, -, hcap, h63, -⟩ := hc
    omega
  | succ n ih =>
    rintro i st hn ⟨g, hA⟩
    refine (step_c1739 hp h hS hA).bind fun st1 ⟨g1, hA1⟩ => ?_
    refine (step_c1732 hp h hS hA1).bind fun st2 h2 => ?_
    rcases h2 with h2 | ⟨g2, h2 | h2⟩
    · exact .done _ (.inl h2)
    · exact ih (i + 1) st2 (by omega) ⟨_, h2⟩
    · exact .done _ (.inr ⟨_, h2⟩)

/-- **The first duplicate's search** from pair `j` (1720): a stop, or the shapes (1654). -/
theorem dedup_run (hp : PL) (h : BI) (hS : fsz ≤ S) : ∀ (n j : Nat) (st : MachineState), 2 ^ 59 ≤ j + n →
    IN c1720 (Q1720 bks j) st → EV (fun st' => AtStop st' ∨ IN c1654 (Q1654 bks) st') st := by
  intro n
  induction n with
  | zero =>
    rintro j st hn ⟨g, hA⟩
    obtain ⟨-, -, σ, L, -, -, L0, p, ks, cap, ys, zs, hc, -, hj, -⟩ := hA.p
    obtain ⟨-, -, hcap, h63, -⟩ := hc
    omega
  | succ n ih =>
    rintro j st hn ⟨g, hA⟩
    refine (step_c1720 hp h hS hA).bind fun st1 h1 => ?_
    rcases h1 with h1 | ⟨g1, h1 | h1 | h1⟩
    · exact .done _ (.inl h1)
    · refine (step_c1714 hp h hS h1).bind fun st2 h2 => ?_
      rcases h2 with h2 | ⟨g2, h2 | h2⟩
      · exact .done _ (.inl h2)
      · exact ih (j + 1) st2 (by omega) ⟨_, h2⟩
      · exact .done _ (.inr ⟨_, h2⟩)
    · exact dup_run hp h hS (2 ^ 59) j st1 (by omega) ⟨_, h1⟩
    · exact .done _ (.inr ⟨_, h1⟩)

/-- **The pairs sorted** (1708): a stop, or the shapes (1654). -/
theorem sorted_run (hp : PL) (h : BI) (hS : fsz ≤ S) (hA : IN c1708 (QSorted bks) st) :
    EV (fun st' => AtStop st' ∨ IN c1654 (Q1654 bks) st') st := by
  obtain ⟨g, hA⟩ := hA
  exact (step_c1708 hp h hS hA).bind fun st1 h1 => dedup_run hp h hS (2 ^ 59) 1 st1 (by omega) h1

/-- **The pairs' loop** from block `i` (1605), then the sort: a stop, or the shapes (1654). -/
theorem pairs_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hres : ReserveSpecFor coreReserveSym 16 8 true rt Sr)
    (hins : InsertionUUSpec rt Sr) (hipn : IpnsortUUSpec rt Sr) : ∀ (n i : Nat) (st : MachineState), 202 ≤ i + n →
      IN c1605 (Q1605 bks i) st → EV (fun st' => AtStop st' ∨ IN c1654 (Q1654 bks) st') st := by
  have hS : fsz ≤ S := by omega
  intro n
  induction n with
  | zero =>
    rintro i st hn ⟨g, hA⟩
    obtain ⟨-, -, σ, L, -, -, L0, p, ks, cap, ⟨-, ⟨-, -, hi⟩, -⟩, -, -, -, -, -, -, hbg⟩ := hA.p
    have := hbg.2.2.2.2
    omega
  | succ n ih =>
    rintro i st hn ⟨g, hA⟩
    have h1625 : ∀ st1, IN c1625 (Q1625 bks i) st1 →
        EV (fun st' => AtStop st' ∨ IN c1654 (Q1654 bks) st') st1 := fun st1 ⟨g1, h1⟩ =>
      (step_c1625 hp h hS h1).bind fun st2 h2 => ih (i + 1) st2 (by omega) h2
    refine (step_c1605 hp h hS hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, h1 | h1 | h1 | h1⟩
    · refine (step_c1608 hp h hS h1).bind fun st2 h2 => ?_
      rcases h2 with ⟨g2, h2 | h2 | h2⟩
      · exact ih (i + 1) st2 (by omega) ⟨_, h2⟩
      · exact h1625 st2 ⟨_, h2⟩
      · refine (step_c1620 hp h hSr hres h2).bind fun st3 h3 => ?_
        rcases h3 with ⟨g3, h3⟩ | h3
        · exact (step_c1621 hp h hS h3).bind h1625
        · exact .done _ (.inl h3)
    · refine (step_c1707 hp h hSr hins h1).bind fun st2 h2 => ?_
      rcases h2 with h2 | h2
      · exact sorted_run hp h hS h2
      · exact .done _ (.inl h2)
    · refine (step_c1776 hp h hSr hipn h1).bind fun st2 h2 => ?_
      rcases h2 with ⟨g2, h2⟩ | h2
      · exact (step_c1777 hp h hS h2).bind fun st3 h3 => sorted_run hp h hS h3
      · exact .done _ (.inl h2)
    · exact .done _ (.inr ⟨_, h1⟩)

/-- **The groups' buffer** (1654): a stop, or shape 0 (1817). -/
theorem gbuf_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr) (hral : RustAllocSpec rt Sr)
    (hA : IN c1654 (Q1654 bks) st) : EV (fun st' => AtStop st' ∨ IN c1817 (Q1817 bks 0) st') st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨g, hA⟩ := hA
  refine (step_c1654 hp h hS hA).bind fun st1 ⟨g1, h1⟩ => ?_
  refine (step_c1659 hp h hSr hral h1).bind fun st2 ⟨g2, h2⟩ => ?_
  refine (step_c1660 hp h hS h2).bind fun st3 h3 => ?_
  rcases h3 with h3 | ⟨g3, h3 | h3⟩
  · exact .done _ (.inl h3)
  · exact (noblk_run hp h hSr hmal ⟨_, h3⟩).mono fun _ h => .inl h
  · exact .done _ (.inr ⟨_, h3⟩)

/-- **The scan** from block `i` (1584): a stop, no shapes (2280), or shape 0 (1817). -/
theorem scan_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr) (hral : RustAllocSpec rt Sr)
    (hres : ReserveSpecFor coreReserveSym 16 8 true rt Sr) (hins : InsertionUUSpec rt Sr)
    (hipn : IpnsortUUSpec rt Sr) : ∀ (n i : Nat) (st : MachineState), 202 ≤ i + n → IN c1584 (Q1584 bks i) st →
      EV (fun st' => AtStop st' ∨ IN c2280 (Q2280 bks) st' ∨ IN c1817 (Q1817 bks 0) st') st := by
  have hS : fsz ≤ S := by omega
  intro n
  induction n with
  | zero =>
    rintro i st hn ⟨g, hA⟩
    obtain ⟨-, -, σ, L, -, -, p, ks, ⟨-, -, hi, -⟩, -, -, -, hbg⟩ := hA.p
    have := hbg.2.2.2.2
    omega
  | succ n ih =>
    rintro i st hn ⟨g, hA⟩
    refine (step_c1584 hp h hS hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, h1 | h1⟩
    · exact .done _ (.inr (.inl ⟨_, h1⟩))
    refine (step_c1587 hp h hS h1).bind fun st2 h2 => ?_
    rcases h2 with ⟨g2, h2 | h2⟩
    · exact ih (i + 1) st2 (by omega) ⟨_, h2⟩
    refine (step_c1595 hp h hSr hmal ⟨_, h2⟩).bind fun st3 ⟨g3, h3⟩ => ?_
    refine (step_c1596 hp h hS h3).bind fun st4 h4 => ?_
    rcases h4 with h4 | ⟨g4, h4⟩
    · exact .done _ (.inl h4)
    refine (step_c1598 hp h hS h4).bind fun st5 h5 => ?_
    refine (pairs_run hp h hSr hres hins hipn 202 (i + 1) st5 (by omega) h5).bind fun st6 h6 => ?_
    rcases h6 with h6 | h6
    · exact .done _ (.inl h6)
    · exact (gbuf_run hp h hSr hmal hral h6).mono fun _ h => h.imp id .inr

end

end

end ProverAsm.Bus.X64.Balance.Steps
