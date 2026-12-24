module

public import ProverAsm.Bus.X64.LayoutTables.Mem.Counted
public import ProverAsm.Bus.X64.LayoutTables.Mem.W2
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Col2

/-!
# `Flushes::memory`: the two rows

From `c1`: the first `counted` (`c1_step`), the push row a record at the frame's 104; `col(count, 0)` built inline
at the frame's 80 (`c2_step` to `b3_step`); the second `counted` (`x3_step`), the pull row a record at the frame's
152.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Mem

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs col_term)
open ProverAsm.Bus.X64.LayoutTables.Arith (blkIn_short)
open ProverX64V3Clmul.Verifier.FlushesMemory

set_option Elab.async false

@[expose] public section

/-- The push row: `[constant(SEP_MEM), address, col(count, 1)] ++ values`. -/
abbrev row1 (m0 : MachineData) (fA : FormRs) (vs : Vector FormRs 3) : List FormRs :=
  [constant eGen, fA] ++ col (reg m0 .rdx).toNat 1 :: vs.toList

/-- The records at `c2`: the constant and the push row. -/
abbrev rC2 (m0 : MachineData) (fA : FormRs) (vs : Vector FormRs 3) : GRecs :=
  rA 104 (col (reg m0 .rdx).toNat 1) [] fA vs

/-- The records at `x3`: and `col(count, 0)` at the frame's 80. -/
abbrev rX3 (m0 : MachineData) (fA : FormRs) (vs : Vector FormRs 3) : GRecs :=
  rB 80 (col (reg m0 .rdx).toNat 0) [(104, row1 m0 fA vs)]

/-- The records at `c3`: the constant and the two rows. -/
abbrev rC3 (m0 : MachineData) (fA : FormRs) (vs : Vector FormRs 3) : GRecs :=
  rA 152 (col (reg m0 .rdx).toNat 0) [(104, row1 m0 fA vs)] fA vs

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData}

/-- **The first `counted`**, from `c1` to `c2`: the push row a record at the frame's 104. -/
theorem c1_step (hp : Placed code k) (hcnt : CountedClosureSpec rt Sr) (hSc : countedClosureStack Sr H + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 c1 (Held rt σ0 m0 208 (AddrG m0) (rC1 m0) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtM k S σ0 m0 c2 (Held rt σ0 m0 208 (AddrG m0) (rC2 m0 fA vs) []) g' st') st := by
  have hC := ctx h (by unfold countedClosureStack specExtendStack at hSc; omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := c1_regs
  have hstd := (std_cut h hC hA (by decide)).regsOk
  have hkm := keptMine_leaf hC hA (by decide) hm (callOk2_within c1_call) (by decide)
  obtain ⟨henv, haddr, haddrH⟩ := counted_args h hA hstd hm c1_words hA.p.2.1 hkm
  exact a_counted (A := c1) (B := c2) (p := 6) (o := 104) (oc := 128) (vs0 := []) hcnt hSc h (by decide)
    (by decide) (by decide) rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) hA
    (blkIn_short (by decide) (by decide)) hm hpc c1_call (by decide) (by decide) (by decide +kernel) hr1 hr2 hr3 hr4
    c1_writes (by decide) (by decide) (by decide) henv haddr haddrH (fun _ => hA.p.2.1)

/-- **`malloc(8)`**, from `c2` to `m2`: `col(count, 0)`'s key's buffer null or a new block. -/
theorem c2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 c2 (Held rt σ0 m0 208 (AddrG m0) (rC2 m0 fA vs) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtM k S σ0 m0 m2 (HMal rt σ0 m0 208 (AddrG m0) (rC2 m0 fA vs) [] 51 8) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := c2_regs
  exact a_mal (padF := fun _ => []) (A := c2) (B := m2) (σs := []) (j := 51) hmal hSr h (by decide) (p := 6)
    (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc c2_call (by decide) (by decide)
    hr1 hr2 (by decide) (by decide) c2_writes (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ hg => hg)

/-- **The key's buffer**, from `m2` to `b2`: a null block stops at `handle_alloc_error`; a block is region 6. -/
theorem m2_step (hp : Placed code k) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 m2 (HMal rt σ0 m0 208 (AddrG m0) (rC2 m0 fA vs) [] 51 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtM k S σ0 m0 b2 (Held rt σ0 m0 208 (AddrG m0) (rC2 m0 fA vs) [(g' 51, 8)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := m2) (B := b2) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz (blkIn_short (by decide) (by decide)) hm hpc m2_edge m2_within
    (by decide) (fun q hq => nomatch hq)

/-- **The key `[count]` and `malloc(544)`**, from `b2` to `m3`: the leaf null or a new block. -/
theorem b2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 b2 (Held rt σ0 m0 208 (AddrG m0) (rC2 m0 fA vs) [(g 51, 8)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtM k S σ0 m0 m3
      (fun g d => HMal rt σ0 m0 208 (AddrG m0) (rC2 m0 fA vs) [(g 51, 8)] 52 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := b2_regs
  exact a_mal (padF := fun g => [(g 51, 8)]) (A := b2) (B := m3) (σs := []) (j := 52) hmal hSr h (by decide)
    (p := 7) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(51, 8)]) rfl (by decide) (by decide) hL) hm hpc b2_call (by decide) (by decide)
    hr1 hr2 (by decide) (by decide) b2_writes (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ hg => hg)

/-- **The leaf**, from `m3` to `b3`: a null block stops at `handle_alloc_error`; a block is region 7. -/
theorem m3_step (hp : Placed code k) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 m3 (HMal rt σ0 m0 208 (AddrG m0) (rC2 m0 fA vs) [(g 51, 8)] 52 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtM k S σ0 m0 b3
      (Held rt σ0 m0 208 (AddrG m0) (rC2 m0 fA vs) [(g' 51, 8), (g' 52, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM3 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 52 ≠ 0 := fun h0 => by
    have := (zero_test (.var 52) hc.1).mpr h0
    cases this
  exact held_blk (A := m3) (B := b3) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(51, 8)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc m3_edge m3_within (by decide)
    (fun q hq => nomatch hq)

/-- **`col(count, 0)` a record**, from `b3` to `x3`: the leaf writes the form at the frame's 80, the edge drops its
two regions. -/
theorem b3_step (hp : Placed code k) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 b3 (Held rt σ0 m0 208 (AddrG m0) (rC2 m0 fA vs) [(g 51, 8), (g 52, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtM k S σ0 m0 x3 (Held rt σ0 m0 208 (AddrG m0) (rX3 m0 fA vs) []) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB3 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 3].map fun s => (s.eval (b3.envAt k g st.data)).toNat) = [(reg m0 .rdx).toNat] := by
    show [(g Reg64.rdx.idx).toNat] = _
    rw [hA.fixed.regs .rdx]; rfl
  have := a_inline (A := b3) (B := x3) (pad0 := []) h hS (by decide) (p := 6) (by decide) rfl rfl hA
    (mk_blkIn (bl := [(51, 8), (52, 544)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc
    b3_edge b3_within (by decide) (by decide +kernel) b3_writes (by decide) (o := 80) (rk := 6) (rl := 7) (n := 1)
    (by omega) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 3]) rfl b3_inline b3_len
    (by simpa using List.Perm.swap (g 52, 544) (g 51, 8) [])
  rw [hks, col_term] at this
  exact this

/-- **The second `counted`**, from `x3` to `c3`: the pull row a record at the frame's 152. -/
theorem x3_step (hp : Placed code k) (hcnt : CountedClosureSpec rt Sr) (hSc : countedClosureStack Sr H + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 x3 (Held rt σ0 m0 208 (AddrG m0) (rX3 m0 fA vs) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtM k S σ0 m0 c3 (Held rt σ0 m0 208 (AddrG m0) (rC3 m0 fA vs) []) g' st') st := by
  have hC := ctx h (by unfold countedClosureStack specExtendStack at hSc; omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := x3_regs
  have hstd := (std_cut h hC hA (by decide)).regsOk
  have hkm := keptMine_leaf hC hA (by decide) hm (callOk2_within x3_call) (by decide)
  obtain ⟨henv, haddr, haddrH⟩ := counted_args h hA hstd hm x3_words hA.p.2.1 hkm
  exact a_counted (A := x3) (B := c3) (p := 1) (o := 152) (oc := 80) (vs0 := [(104, row1 m0 fA vs)]) hcnt hSc h
    (by decide) (by decide) (by decide) rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    (by decide) hA (blkIn_short (by decide) (by decide)) hm hpc x3_call (by decide) (by decide) (by decide +kernel)
    hr1 hr2 hr3 hr4
    x3_writes (by decide) (by decide) (by decide) henv haddr haddrH (fun _ => hA.p.2.1)

end

end

end ProverAsm.Bus.X64.LayoutTables.Mem
