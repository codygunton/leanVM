module

public import ProverAsm.Bus.X64.Balance.Steps.RunWindows
public import ProverAsm.Bus.X64.Balance.Steps.Clone
public import ProverAsm.Bus.X64.Balance.Steps.GroupSort

/-!
# `prove_balance`'s groups, run (1584 to 2280)

For each shape the code collects the blocks of that shape, sorts them by offset, builds the group of its windows
(`filled`) and writes it into the groups' buffer. Past the last shape the tasks iterator holds the model's groups.

- `first_run`: the shape's first block; `collect_run`: the shape's other blocks; `gsort_run`: the sort;
- `head_run`: a shape from its head (1817) to its first block's clone (1904); `clone_run`: the clone (1936);
- `gfree_run`: `filled` into the groups' buffer (1958 to 1803);
- `groups_run`: the shapes from shape `i`;
- `steps_run`: from the scan's head (1584) to the tasks' first `next` (2280), or a stop.

Open premises: `BalanceInputs` (the call of `prove_balance`), `MallocSpec`, `RustAllocSpec`, `FreeSpec` (the
allocator), `MemcpySpec` (the C library), and the contracts of the callees proved in their own modules:
`ReserveSpecFor`, `LeafBlockGrowOneSpec`, `TermGrowOneSpec`, `InsertionUUSpec`, `IpnsortUUSpec`, `InsertionBlocksSpec`,
`DriftsortBlocksSpec`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Sort (InsertionUUSpec IpnsortUUSpec InsertionBlocksSpec DriftsortBlocksSpec)
open ProverAsm.Statement.RawVec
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


/-- **Shape `i`'s first block** from block `j` (1827): the block found (1835), or a stop. -/
theorem first_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr) :
    ∀ (n j : Nat) (st : MachineState), 201 ≤ j + n → IN c1827 (Q1827 bks i j) st →
      EV (fun st' => AtStop st' ∨ ∃ j, IN c1835 (Q1835 bks i j) st') st := by
  have hS : fsz ≤ S := by omega
  intro n
  induction n with
  | zero =>
    rintro j st hn ⟨g, hA⟩
    obtain ⟨-, -, σ, L, -, -, w, Ln, ns, p, ks, hc, hj, -⟩ := hA.p
    have := hc.len_le
    omega
  | succ n ih =>
    rintro j st hn ⟨g, hA⟩
    refine (step_c1827 hp h hS hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, h1 | h1⟩
    · refine (step_c1823 hp h hS h1).bind fun st2 h2 => ?_
      rcases h2 with ⟨g2, h2 | h2⟩
      · exact (noblk_run hp h hSr hmal ⟨_, h2⟩).mono fun _ h => .inl h
      · exact ih (j + 1) st2 (by omega) ⟨_, h2⟩
    · exact .done _ (.inr ⟨_, _, h1⟩)

/-- **Shape `i`'s blocks sorted by offset** (2254, 2249, or one block: 1884). -/
theorem gsort_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hinb : InsertionBlocksSpec rt Sr)
    (hdri : DriftsortBlocksSpec rt Sr)
    (hA : IN c2254 (Q2254 bks i) st ∨ IN c2249 (Q2249 bks i) st ∨ IN c1884 (Q1884 bks i) st) :
    EV (fun st' => AtStop st' ∨ IN c1884 (Q1884 bks i) st') st := by
  have hS : fsz ≤ S := by omega
  rcases hA with ⟨g, hA⟩ | ⟨g, hA⟩ | hA
  · refine (step_c2254 hp h hSr hdri hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, h1⟩ | h1
    · exact (step_c2255 hp h hS h1).mono fun _ h => .inr h
    · exact .done _ (.inl h1)
  · refine (step_c2249 hp h hSr hinb hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, h1⟩ | h1
    · exact (step_c2250 hp h hS h1).mono fun _ h => .inr h
    · exact .done _ (.inl h1)
  · exact .done _ (.inr hA)

/-- **Shape `i`'s other blocks** from block `n` (1853), then the sort: a stop, or the group sorted (1884). -/
theorem collect_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hres : ReserveSpecFor coreReserveSym 8 8 true rt Sr)
    (hinb : InsertionBlocksSpec rt Sr) (hdri : DriftsortBlocksSpec rt Sr) :
    ∀ (m n : Nat) (st : MachineState), 201 ≤ n + m → IN c1853 (Q1853 bks i n) st →
      EV (fun st' => AtStop st' ∨ IN c1884 (Q1884 bks i) st') st := by
  have hS : fsz ≤ S := by omega
  intro m
  induction m with
  | zero =>
    rintro n st hn ⟨g, hA⟩
    obtain ⟨-, -, σ, L, -, -, w, Ln, ns, p, ks, cap, ⟨⟨L1, -, hc, -⟩, -⟩, hj, -⟩ := hA.p
    have := hc.len_le
    omega
  | succ m ih =>
    rintro n st hn ⟨g, hA⟩
    have h1871 : ∀ st1, IN c1871 (Q1871 bks i n) st1 →
        EV (fun st' => AtStop st' ∨ IN c1884 (Q1884 bks i) st') st1 := fun st1 ⟨g1, h1⟩ => by
      refine (step_c1871 hp h hS h1).bind fun st2 h2 => ?_
      rcases h2 with ⟨g2, h2 | h2 | h2 | h2⟩
      · exact (step_c1846 hp h hS h2).bind fun st3 h3 => ih (n + 1) st3 (by omega) h3
      · exact gsort_run hp h hSr hinb hdri (.inl ⟨_, h2⟩)
      · exact gsort_run hp h hSr hinb hdri (.inr (.inl ⟨_, h2⟩))
      · exact .done _ (.inr ⟨_, h2⟩)
    refine (step_c1853 hp h hS hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, h1 | h1 | h1⟩
    · refine (step_c1849 hp h hS h1).bind fun st2 h2 => ?_
      rcases h2 with ⟨g2, h2 | h2 | h2 | h2⟩
      · exact gsort_run hp h hSr hinb hdri (.inl ⟨_, h2⟩)
      · exact gsort_run hp h hSr hinb hdri (.inr (.inl ⟨_, h2⟩))
      · exact .done _ (.inr ⟨_, h2⟩)
      · exact ih (n + 1) st2 (by omega) ⟨_, h2⟩
    · exact h1871 st1 ⟨_, h1⟩
    · refine (step_c1867 hp h hSr hres h1).bind fun st2 h2 => ?_
      rcases h2 with ⟨g2, h2⟩ | h2
      · exact (step_c1868 hp h hS h2).bind h1871
      · exact .done _ (.inl h2)

/-- **Shape `i`** from its head (1817) to `filled`'s buffer (1904): its blocks collected and sorted. -/
theorem head_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    (hres : ReserveSpecFor coreReserveSym 8 8 true rt Sr) (hinb : InsertionBlocksSpec rt Sr)
    (hdri : DriftsortBlocksSpec rt Sr) (hA : IN c1817 (Q1817 bks i) st) :
    EV (fun st' => AtStop st' ∨ IN c1904 (Q1904 bks i) st') st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨g, hA⟩ := hA
  refine (step_c1817 hp h hS hA).bind fun st1 h1 => ?_
  refine (first_run hp h hSr hmal 201 0 st1 (by omega) h1).bind fun st2 h2 => ?_
  rcases h2 with h2 | ⟨j, g2, h2⟩
  · exact .done _ (.inl h2)
  refine (step_c1835 hp h hSr hmal h2).bind fun st3 ⟨g3, h3⟩ => ?_
  refine (step_c1836 hp h hS h3).bind fun st4 h4 => ?_
  rcases h4 with h4 | ⟨g4, h4⟩
  · exact .done _ (.inl h4)
  refine (step_c1838 hp h hS h4).bind fun st5 h5 => ?_
  rcases h5 with ⟨g5, h5 | h5⟩
  · refine (step_c1896 hp h hSr hmal h5).bind fun st6 ⟨g6, h6⟩ => ?_
    exact step_c1897 hp h hS h6
  refine (step_c1846 hp h hS h5).bind fun st6 h6 => ?_
  refine (collect_run hp h hSr hres hinb hdri 201 (j + 1) st6 (by omega) h6).bind fun st7 h7 => ?_
  rcases h7 with h7 | ⟨g7, h7⟩
  · exact .done _ (.inl h7)
  refine (step_c1884 hp h hS h7).bind fun st8 ⟨g8, h8⟩ => ?_
  refine (step_c1886 hp h hSr hmal h8).bind fun st9 ⟨g9, h9⟩ => ?_
  refine (step_c1887 hp h hS h9).bind fun st10 h10 => ?_
  rcases h10 with h10 | ⟨g10, h10⟩
  · exact .done _ (.inl h10)
  · exact (step_c1891 hp h hS h10).mono fun _ h => .inr h

/-- **`filled`'s first block**, a clone of the group's (1904 to 1936). -/
theorem clone_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr) (hcpy : MemcpySpec Sr)
    (hA : IN c1904 (Q1904 bks i) st) : EV (fun st' => AtStop st' ∨ IN c1936 (Q1936 bks i) st') st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨g, hA⟩ := hA
  refine (step_c1904 hp h hS hA).bind fun st1 h1 => ?_
  rcases h1 with ⟨g1, h1 | h1⟩
  · exact .done _ (.inr ⟨_, h1⟩)
  refine (step_c1923 hp h hSr hral h1).bind fun st2 ⟨g2, h2⟩ => ?_
  refine (step_c1924 hp h hS h2).bind fun st3 h3 => ?_
  rcases h3 with h3 | ⟨g3, h3⟩
  · exact .done _ (.inl h3)
  refine (step_c1930 hp h hSr hcpy h3).bind fun st4 h4 => ?_
  rcases h4 with ⟨g4, h4⟩ | h4
  · exact (step_c1931 hp h hS h4).mono fun _ h => .inr h
  · exact .done _ (.inl h4)

/-- **Past the windows** (1958): the group's pointers' buffer is to be freed (1969); its capacity is not `0`. -/
theorem step_c1958 (hp : PL) (h : BI) (hS : fsz ≤ S) (hA : IN c1958 (Q1958 bks i) st) :
    EV (IN c1969 (Q1969 bks i)) st := by
  obtain ⟨g, hA⟩ := hA
  have hw := w1958_ok
  rw [w1958] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, -, h2⟩ := hw
  have hne : g 1012 ≠ 0 := fun he => by
    obtain ⟨-, -, σ, L, -, -, w, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, -,
      ⟨⟨L0, -, -, hx0, hle, h63, -⟩, -⟩, h12, -⟩ := hA.p
    have := (ofNat_eq_zero (n := cap) (by omega)).mp (h12.symm.trans he)
    omega
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1958 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => (hne (c_eq_t hl.2.1.1)).elim, fun st' hl => .done _ ⟨_, e1958_1969 h hS hA h2 hl⟩, trivial⟩

/-- **`filled` into the groups' buffer's slot** (1958 to 1803): the group's pointers' buffer freed. -/
theorem gfree_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hfree : FreeSpec rt Sr) (hA : IN c1958 (Q1958 bks i) st) :
    EV (IN c1803 (Q1803 bks i)) st := by
  have hS : fsz ≤ S := by omega
  refine (step_c1958 hp h hS hA).bind fun st1 ⟨g1, h1⟩ => ?_
  have h1969 : EV (IN c1970 (Q1970 bks i)) st1 := by
    have hw := w1969_ok
    rw [w1969] at hw
    simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true] at hw
    obtain ⟨-, h2⟩ := hw
    exact At2.walk hp h1 (cuts := cutsB) (jt := jumpTargets) w1969 ⟨rfl, trivial⟩
      ⟨fun st' hl => e1969_1970 h hSr hfree h1 h2 hl rfl, trivial⟩
  refine h1969.bind fun st2 ⟨g2, h2⟩ => ?_
  have h1970 : EV (IN c1798 (Q1798 bks i)) st2 := by
    have hw := w1970_ok
    rw [w1970] at hw
    simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true] at hw
    obtain ⟨-, h3⟩ := hw
    exact At2.walk hp h2 (cuts := cutsB) (jt := jumpTargets) w1970 ⟨trivial, trivial⟩
      ⟨fun st' hl => .done _ ⟨_, e1970_1798 h hS h2 h3 hl⟩, trivial⟩
  refine h1970.bind fun st3 ⟨g3, h3⟩ => ?_
  have hw := w1798_ok
  rw [w1798] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h4⟩ := hw
  exact At2.walk hp h3 (cuts := cutsB) (jt := jumpTargets) w1798 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1798_1803 h hS h3 h4 hl⟩, trivial⟩

/-- **The groups** from shape `i` (1817): a stop, or the tasks over the model's groups (2280). -/
theorem groups_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr) (hral : RustAllocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec Sr) (hres : ReserveSpecFor coreReserveSym 8 8 true rt Sr)
    (hgb : LeafBlockGrowOneSpec rt Sr) (hgt : TermGrowOneSpec rt Sr) (hinb : InsertionBlocksSpec rt Sr)
    (hdri : DriftsortBlocksSpec rt Sr) : ∀ (n i : Nat) (st : MachineState), 2 ^ 60 ≤ i + n →
      IN c1817 (Q1817 bks i) st → EV (fun st' => AtStop st' ∨ IN c2280 (Q2280 bks) st') st := by
  have hS : fsz ≤ S := by omega
  intro n
  induction n with
  | zero =>
    rintro i st hn ⟨g, hA⟩
    obtain ⟨-, -, σ, L, -, -, w, Ln, ns, p, ks, ⟨-, hi, -, -, hnw, -⟩, -⟩ := hA.p
    unfold NoWrap at hnw
    omega
  | succ n ih =>
    intro i st hn hA
    refine (head_run hp h hSr hmal hres hinb hdri hA).bind fun st1 h1 => ?_
    rcases h1 with h1 | h1
    · exact .done _ (.inl h1)
    refine (clone_run hp h hSr hral hcpy h1).bind fun st2 h2 => ?_
    rcases h2 with h2 | ⟨g2, h2⟩
    · exact .done _ (.inl h2)
    have h1958 : ∀ st3, AtStop st3 ∨ IN c1958 (Q1958 bks i) st3 →
        EV (fun st' => AtStop st' ∨ IN c2280 (Q2280 bks) st') st3 := fun st3 h3 => by
      rcases h3 with h3 | h3
      · exact .done _ (.inl h3)
      refine (gfree_run hp h hSr hfree h3).bind fun st4 ⟨g4, h4⟩ => ?_
      refine (step_c1803 hp h hS h4).bind fun st5 h5 => ?_
      rcases h5 with ⟨g5, h5 | h5 | h5⟩
      · exact .done _ (.inr ⟨_, h5⟩)
      · exact (noblk_run hp h hSr hmal ⟨_, h5⟩).mono fun _ h => .inl h
      · exact ih (i + 1) st5 (by omega) ⟨_, h5⟩
    refine (step_c1936 hp h hS h2).bind fun st3 h3 => ?_
    rcases h3 with ⟨g3, h3 | h3⟩
    · exact (wins_run hp h hSr hral hfree hcpy hgb hgt 201 0 st3 (by omega) ⟨_, h3⟩).bind h1958
    · exact h1958 st3 (.inr ⟨_, h3⟩)

/-- **From the scan's head** (1584), the model's `LeafBlock`s `bks` in the blocks' buffer, **to the tasks' first
`next`** (2280) over the model's groups of `bks`, or a stop. -/
theorem steps_run (hp : PL) (h : BI) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr) (hral : RustAllocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec Sr) (hres16 : ReserveSpecFor coreReserveSym 16 8 true rt Sr)
    (hres8 : ReserveSpecFor coreReserveSym 8 8 true rt Sr) (hgb : LeafBlockGrowOneSpec rt Sr)
    (hgt : TermGrowOneSpec rt Sr) (hins : InsertionUUSpec rt Sr) (hipn : IpnsortUUSpec rt Sr)
    (hinb : InsertionBlocksSpec rt Sr) (hdri : DriftsortBlocksSpec rt Sr) (hA : IN c1584 (Q1584 bks 0) st) :
    EV (fun st' => AtStop st' ∨ IN c2280 (Q2280 bks) st') st := by
  refine (scan_run hp h hSr hmal hral hres16 hins hipn 202 0 st (by omega) hA).bind fun st1 h1 => ?_
  rcases h1 with h1 | h1 | h1
  · exact .done _ (.inl h1)
  · exact .done _ (.inr h1)
  · exact groups_run hp h hSr hmal hral hfree hcpy hres8 hgb hgt hinb hdri (2 ^ 60) 0 st1 (by omega) h1

end

end

end ProverAsm.Bus.X64.Balance.Steps
