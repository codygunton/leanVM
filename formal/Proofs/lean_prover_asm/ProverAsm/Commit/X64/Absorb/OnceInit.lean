module

public import ProverAsm.Runtime.Hole
public import ProverAsm.Commit.X64.Absorb.OnceClosure
public import ProverAsm.Commit.X64.Finish.Kit
public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public meta import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure0
public import ProverAsm.Runtime.X64.CallRule

/-!
# `OnceLock<Box<[AtomicBool]>>::initialize` for absorb's flags (x86-64)

`OnceLock::initialize`, which `absorb` calls through `Progress::claim`'s `get_or_init`, ingested as
`ProverX64V3Clmul.Commit.MerkleProgressClosure0`. RDI is the `OnceLock` `L` (the box at `L`, the `Once` word at `L +
16`), RSI the closure's capture `nptr` (the flags' count).

- `b0`: the test of the `Once` word; `b1`: `ret` when it is `0` (complete);
- `b2`: otherwise, 40 bytes of locals (`B` the frame's base, 48 below the entry's RSP): the closure's `Option` of
  captures `c` at `B + 24` (`nptr`, then `L`), the closure's data at `B + 16` pointing to `c`, then `Once::call(L + 16,
  B + 16, vtable)`;
- `b3`: the locals released, `ret`.

`once_init_run` is its run under any step relation that confines each step to what `initialize` reads (`onceInitRd`)
and writes (`onceInitWr`) and in which `Once::call` returns as its contract states it (`CallRet`). `once_init_spec`
proves `OnceInitSpec` from `Once::call`'s contract (`OnceCallSpec`) and the closure's (`ClosureSpec`): with the word
`3` the closure allocates the flags and writes the box to `L`, and `Once::call` sets the word to `0`.
`once_init_specIn` proves the confined contract `OnceInitSpecIn`, `Once::call` one step within `initialize`'s accesses
(`OnceCallIn`, `call_in`) and the closure's confined run within them (`closure_in`). `at_call` runs `b2` to
`Once::call`'s entry (`AtCall`); there `once_pre` is `Once::call`'s precondition, `closure_pre` and `closure_ret` meet
the closure's contract as `Once::call` calls it, `OnceBack` is the state right after `Once::call` returned, where
`initialize`'s postcondition already holds (`back_post`), and `once_back_step` runs `b3` from it; `back_ret` runs `b3`
from any memory that holds the return address. `once_init_to` is the run up to `Once::call`'s entry, and `once_call_in`
that call as one step.
-/

namespace ProverAsm.Commit.X64.OnceInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleProgressClosure0 ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Bus.X64.Coarsen (usize_leaf)
open ProverAsm.Bus.X64 (UsizeAt.of_eq bytes_of_usizeAt)
open ProverAsm.Commit.X64.Once (closureFrame ClosurePre ClosurePost ClosureSpec)
open ProverAsm.Commit.X64.Finish (load_of_wordAt)

@[expose] public section

/-- The state at entry: region 0 the frame (40 bytes of locals, `Once::call`'s return slot and the return
address), RSP 48 into it; region 1 the `OnceLock` at RDI. -/
def eS : SState := init [56, 24] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]

/-- The state after `Once::call`: RSP 40 below the return address, the one region, which `b3` only reads. -/
def rS : SState := { init [8] [(.rsp, .ptr 0 (-40))] with roRegions := [0] }

/-- `initialize`'s stack: the closure's, `Once::call`'s and its own 48 bytes. -/
abbrev initStack (Sc : Nat) : Nat := Sc + closureFrame + onceFrame + 48

/-- **The state at `Once::call`'s entry** `m`, from `initialize`'s entry `m0`, `B` the frame's base 48 below
the entry's RSP: RSP at `B`, RDI the `Once` word, RSI the closure's data at `B + 16`, which points to `c` at
`B + 24`, holding the capture and the `OnceLock`; RDX the vtable; memory changed only in the frame. -/
structure AtCall [Host] (m0 m : MachineData) : Prop where
  rsp : rspOf m = (stackBelow m0 48)
  rdi : reg m .rdi = (off (reg m0 .rdi) 16)
  rsi : reg m .rsi = off (stackBelow m0 48) 16
  rdx : reg m .rdx = addrOf claimOnceVtableLabel
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (InRange (stackBelow m0 48) 48)
  data : UsizeAt m.dmem (off (stackBelow m0 48) 16) (off (stackBelow m0 48) 24).toNat
  cap : UsizeAt m.dmem (off (stackBelow m0 48) 24) (reg m0 .rsi).toNat
  lock : UsizeAt m.dmem (off (off (stackBelow m0 48) 24) 8) (reg m0 .rdi).toNat
  saved : Saved m0 m
  df : m.df = false

/-- The test of the `Once` word. -/
def wordNe : SBool :=
  .not (.cmp .eq .W32 (.bin .and .W32 (.load 1 16 4) (.load 1 16 4)) (.lit 0))

/-- **What `initialize` writes**, entered at `m0`: the `initStack Sc` bytes of stack below RSP that it, `Once::call` and
the closure take, the return address, and the `OnceLock`. The allocator's effects are not in it (`Once.closureWr`);
`OnceInitPost` states them. -/
def onceInitWr (Sc : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m0 (initStack Sc) q ∨ InRange (reg m0 .rdi) 24 q

/-- **What `initialize` reads**: what it writes, the flags' count at RSI, the vtable's `call_mut` word that
`Once::call` reads and `calloc`'s GOT slot. -/
def onceInitRd [Host] (Sc : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  onceInitWr Sc m0 q ∨ InRange (reg m0 .rsi) 8 q ∨ InRange claimOnceSlot.1 8 q ∨ InRange (gotAddr "calloc") 8 q

/-- **`Once::call`'s return** from its entry `m`, as `OnceCallSpec` states it (`OncePost`), `S` the closure's
stack `Sc + closureFrame`, the closure's run as `ClosurePost` says, for `initialize` entered at `m0`. -/
def CallRet [Host] (rt : Runtime) (Sc n : Nat) (σ : RtState) (m0 m m' : MachineData) : Prop :=
  SavedOff σ.own m m' ∧ m'.df = false ∧
    (WordAt m.dmem (reg m .rdi) 4 3 → ∃ m1 m2, OnceCallback rt (Sc + closureFrame) σ m m1 ∧
      OnceReturn σ m m1 m2 ∧ ClosurePost rt Sc σ (off (stackBelow m0 48) 24) (reg m0 .rdi) n m1 m2 ∧
      Kept m2.dmem m'.dmem ∧ WordAt m'.dmem (reg m .rdi) 4 0 ∧
      SameOutside m2.dmem m'.dmem (fun p ↦ InRange (reg m .rdi) 4 p ∨ scratch m (Sc + closureFrame + onceFrame) p)) ∧
    (WordAt m.dmem (reg m .rdi) 4 0 → Kept m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (scratch m (Sc + closureFrame + onceFrame))) ∧ HoleKept m m'

end

set_option Elab.async false

sym_part q0 := exec b0 eS
sym_part q1 := exec b1 q0.out
sym_part q2 := exec b2 q0.out
sym_part q3 := exec b3 rS

public section

theorem q0_exit : q0.exit = .cond wordNe label_1 := by decide +kernel
theorem q0_mem : q0.out.mem = [] := by decide +kernel
theorem q0_keeps : keeps eS q0.out = true := by decide +kernel

theorem q1_exit : q1.exit = .ret (.load 0 48 8) := by decide +kernel
theorem q1_mem : q1.out.mem = [] := by decide +kernel
theorem q1_keeps : keeps eS q1.out = true := by decide +kernel
theorem q1_rsp : q1.out.reg .rsp = some (.ptr 0 56) := by decide +kernel

theorem q2_exit : q2.exit = .call ProverAsm.Runtime.onceCallLabel := by decide +kernel
theorem q2_mem : q2.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 16, 8, .ptr 0 24⟩, ⟨0, 40, 8, .ptr 0 15⟩,
    ⟨0, 32, 8, .ptr 1 0⟩, ⟨0, 24, 8, .reg .rsi⟩] := by decide +kernel
theorem q2_keeps : keeps eS q2.out = true := by decide +kernel
theorem q2_regs : q2.out.reg .rsp = some (.ptr 0 0) ∧ q2.out.reg .rdi = some (.ptr 1 16) ∧
    q2.out.reg .rsi = some (.ptr 0 16) ∧ q2.out.reg .rdx = some (.label claimOnceVtableLabel) := by
  decide +kernel

theorem q3_exit : q3.exit = .ret (.load 0 0 8) := by decide +kernel
theorem q3_mem : q3.out.mem = [] := by decide +kernel
theorem q3_keeps : keeps rS q3.out = true := by decide +kernel
theorem q3_rsp : q3.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_1_eq : label_1Offset = b2Offset := by decide +kernel

end

/-! ## The proof -/

public section

theorem wordNe_eval [Host] {env : Env} {v : Nat}
    (h : WordAt env.mem0 (env.base 1 + BitVec.ofNat 64 16) 4 v) (hv : v = 0 ∨ v = 3) :
    wordNe.eval env = decide (v ≠ 0) := by
  simp only [wordNe, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, load_of_wordAt h]
  rcases hv with rfl | rfl <;> decide

/-- A run from `st`, given from its data at the address `st` is at. -/
theorem eventually_at [Host] {P : MachineState → Prop} {st : MachineState} {pc : Int64}
    (hpc : st.pc = pc) (h : Eventually (step1 Host.exe) P ⟨st.data, pc⟩) :
    Eventually (step1 Host.exe) P st := by
  obtain ⟨d, q⟩ := st
  subst hpc
  exact h

/-- An address in a range, as its offset from the range's start. -/
theorem off_of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = off a i :=
  ⟨(q - a).toNat, h, by
    show q = a + BitVec.ofNat 64 (q - a).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- The `i`th byte from `a` is in the `n` bytes from `a`. -/
theorem inRange_add {a : BitVec 64} {i n : Nat} (hi : i < n) (h : i < 2 ^ 64) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; exact hi

theorem sub_sub_self64 (x y : BitVec 64) : x - (x - y) = y := by
  have h := BitVec.add_sub_cancel y (x - y)
  rwa [BitVec.add_comm, BitVec.sub_add_cancel] at h

theorem initStack_eq (Sc : Nat) : (initStack Sc) = Sc + 192 := rfl

/-! ### The entry's numbers -/

section Nums

variable [Host] {rt : Runtime} {Sc n : Nat} {σ : RtState} {fp : Option (BitVec 64 × Nat)}
  {m0 : MachineData}

/-- The entry's stack, and the `OnceLock` at RDI, the capture at RSI and the vtable's slot: off the stack and
apart. -/
theorem nums (h : OnceInitPre rt (initStack Sc) σ n fp m0) :
    Sc + 192 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧
    (∀ r ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 8), claimOnceSlot], r.1.toNat + r.2 ≤ 2 ^ 64 ∧
      (r.1.toNat + r.2 ≤ (rspOf m0).toNat - (Sc + 192) ∨ (rspOf m0).toNat + 8 ≤ r.1.toNat)) ∧
    ((reg m0 .rdi).toNat + 24 ≤ (reg m0 .rsi).toNat ∨ (reg m0 .rsi).toNat + 8 ≤ (reg m0 .rdi).toNat) := by
  obtain ⟨hrt, -, -, -, -, -, ⟨hrs, hpw⟩, -, -⟩ := h
  have hS := initStack_eq Sc
  have hT : (initStack Sc) ≤ (rspOf m0).toNat := hrt.1.1
  have hstk := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hT
  refine ⟨by omega, hrt.1.2.1, fun r hr ↦ ?_, ?_⟩
  · obtain ⟨⟨hnw, hap⟩, -⟩ := hrs r hr
    unfold NoWrap at hnw; unfold Apart at hap; rw [hstk] at hap
    exact ⟨hnw, by omega⟩
  · have := (List.pairwise_cons.mp hpw).1 (reg m0 .rsi, 8) (by simp); unfold Apart at this; exact this

theorem sr_iff (h : OnceInitPre rt (initStack Sc) σ n fp m0) (p : BitVec 64) :
    scratchRet m0 (initStack Sc) p ↔
      (rspOf m0).toNat - (Sc + 192) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 := by
  rw [scratchRet_iff h.1.1.1 h.1.1.2.1, initStack_eq]

theorem s0_iff (h : OnceInitPre rt (initStack Sc) σ n fp m0) (p : BitVec 64) :
    scratch m0 (initStack Sc) p ↔ (rspOf m0).toNat - (Sc + 192) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat := by
  rw [scratch_iff h.1.1.1, initStack_eq]

/-- The entry's stack and return address are data memory. -/
theorem smap (h : OnceInitPre rt (initStack Sc) σ n fp m0) {p : BitVec 64}
    (hp : scratchRet m0 (initStack Sc) p) : (m0.dmem.get? p).isSome = true := by
  have hS := initStack_eq Sc
  have hstk := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h.1.1.1
  rw [sr_iff h] at hp
  have := h.1.1.2.2 (p.toNat - ((rspOf m0).toNat - (Sc + 192))) (by omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 (initStack Sc) + BitVec.ofNat 64 (p.toNat - ((rspOf m0).toNat - (Sc + 192)))
    = p from BitVec.eq_of_toNat_eq (by rw [toNat_add_of_lt (by rw [hstk]; omega), hstk]; omega)] at this

/-- The `OnceLock`'s bytes: none of the runtime's, data memory, off the stack. -/
theorem lock_off (h : OnceInitPre rt (initStack Sc) σ n fp m0) {p : BitVec 64} (hp : InRange (reg m0 .rdi) 24 p) :
    ¬ σ.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ scratchRet m0 (initStack Sc) p := by
  obtain ⟨-, -, hreg, -⟩ := nums h
  obtain ⟨hnw, hoff⟩ := hreg _ List.mem_cons_self
  simp only at hnw hoff
  obtain ⟨i, hi, rfl⟩ := off_of_inRange hp
  refine ⟨(h.2.2.2.2.2.2.1.1 _ List.mem_cons_self).2.1 i hi, h.2.2.2.1 i hi, fun hs ↦ ?_⟩
  rw [sr_iff h] at hs
  have : (off (reg m0 .rdi) i).toNat = (reg m0 .rdi).toNat + i := toNat_add_of_lt (by omega)
  omega

/-- The frame's base, 48 below the entry's RSP. -/
theorem base_toNat (h : OnceInitPre rt (initStack Sc) σ n fp m0) :
    (stackBelow m0 48).toNat = (rspOf m0).toNat - 48 :=
  stackBelow_toNat (by have := (nums h).1; omega)

/-- The `n` bytes from `B + o` in the frame are on the entry's stack. -/
theorem frame_scratch (h : OnceInitPre rt (initStack Sc) σ n fp m0) {o len : Nat} (ho : o + len ≤ 56)
    {p : BitVec 64} (hp : InRange (off (stackBelow m0 48) o) len p) : scratchRet m0 (initStack Sc) p := by
  obtain ⟨hT, htop, -⟩ := nums h
  have hB := base_toNat h
  have hl : 0 < len := by unfold InRange at hp; omega
  rw [inRange_num (A := (rspOf m0).toNat - 48 + o) (by rw [off, toNat_add_of_lt (by omega), hB]) (by omega)] at hp
  rw [sr_iff h]; omega

/-- A word of the `n` from `B + o` in the frame: none of the runtime's and no GOT slot. -/
theorem frame_own (h : OnceInitPre rt (initStack Sc) σ n fp m0) {o len : Nat} (ho : o + len ≤ 56) :
    (∀ i < len, ¬ σ.own (off (off (stackBelow m0 48) o) i)) ∧ GotApart (off (stackBelow m0 48) o) len :=
  ⟨fun i hi ↦ h.1.2.2.2.1 _ (frame_scratch h ho (inRange_add hi (by have := (nums h).2.1; omega))),
    fun l hl i hi hin ↦ h.1.2.2.2.2.2 l hl i hi (frame_scratch h ho hin)⟩

end Nums

/-! ### At `Once::call` -/

section Call

variable [Host] {rt : Runtime} {Sc n : Nat} {σ : RtState} {fp : Option (BitVec 64 × Nat)}
  {m0 m : MachineData}

/-- `Once::call`'s frame, RSP `B`: on the entry's stack, below the locals. -/
theorem once_frame (h : OnceInitPre rt (initStack Sc) σ n fp m0) (a : AtCall m0 m) {q : BitVec 64}
    (hq : onceFrameAt m q) : (rspOf m0).toNat - 160 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48 := by
  have hT := (nums h).1
  have hB := base_toNat h
  unfold onceFrameAt at hq
  rw [a.rsp, inRange_num (ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hB]; simp only [onceFrame]; omega))
    (by rw [hB]; simp only [onceFrame]; omega), hB] at hq
  simp only [onceFrame] at hq; omega

/-- `Once::call`'s scratch stack, below the frame. -/
theorem once_scratch (h : OnceInitPre rt (initStack Sc) σ n fp m0) (a : AtCall m0 m) {q : BitVec 64}
    (hq : scratch m (Sc + closureFrame + onceFrame) q) :
    (rspOf m0).toNat - (Sc + 192) ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48 := by
  have hT := (nums h).1
  have hB := base_toNat h
  have hso : Sc + closureFrame + onceFrame = Sc + 144 := rfl
  rw [scratch_iff (by rw [a.rsp, hB, hso]; omega), a.rsp, hB, hso] at hq; omega

/-- Where `Once::call` calls the closure: RSP `j ≤ onceFrame` below `B`, the closure's stack below it. -/
theorem callback_nums (h : OnceInitPre rt (initStack Sc) σ n fp m0) (a : AtCall m0 m) {m1 : MachineData} {j : Nat}
    (hj : j ≤ onceFrame) (hr : rspOf m1 = rspOf m - BitVec.ofNat 64 j) :
    (rspOf m1).toNat = (rspOf m0).toNat - 48 - j ∧ (rspOf m - rspOf m1).toNat = j ∧
    (rspOf m1 - BitVec.ofNat 64 (Sc + closureFrame)).toNat = (rspOf m0).toNat - 48 - j - (Sc + 32) ∧
    ∀ q, scratch m1 (Sc + closureFrame) q →
      (rspOf m0).toNat - 48 - j - (Sc + 32) ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48 - j := by
  have hT := (nums h).1
  have hB := base_toNat h
  have hof : onceFrame = 112 := rfl
  have hcf : closureFrame = 32 := rfl
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - 48 - j := by
    rw [hr, a.rsp, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hB]; omega), hB]
  refine ⟨hr1, by rw [hr, sub_sub_self64, BitVec.toNat_ofNat]; omega, ?_, fun q hq ↦ ?_⟩
  · rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hr1]; omega), hr1, hcf]
  · rw [scratch_iff (by rw [hr1]; omega), hr1, hcf] at hq; exact hq

/-- The `Once` word, in the `OnceLock`. -/
theorem word_lock (h : OnceInitPre rt (initStack Sc) σ n fp m0) {q : BitVec 64}
    (hq : InRange (off (reg m0 .rdi) 16) 4 q) :
    InRange (reg m0 .rdi) 24 q ∧ (reg m0 .rdi).toNat + 16 ≤ q.toNat ∧ q.toNat < (reg m0 .rdi).toNat + 20 := by
  obtain ⟨-, -, hreg, -⟩ := nums h
  have hnw := (hreg _ List.mem_cons_self).1
  simp only at hnw
  rw [inRange_num (A := (reg m0 .rdi).toNat + 16) (toNat_add_of_lt (by omega)) (by omega)] at hq
  exact ⟨(inRange_num rfl hnw).2 (by omega), hq⟩

/-- **The closure's precondition** at its entry `m1`, from `Once::call`'s callback. -/
theorem closure_pre (h : OnceInitPre rt (initStack Sc) σ n fp m0) (a : AtCall m0 m) {m1 : MachineData}
    (hcb : OnceCallback rt (Sc + closureFrame) σ m m1) :
    ClosurePre rt Sc σ (off (stackBelow m0 48) 24) (reg m0 .rsi) (reg m0 .rdi) n m1 := by
  obtain ⟨⟨j, hj, hrsp1⟩, hal1, hrdi1, hdf1, hk1, hs1, hrt1⟩ := hcb
  obtain ⟨hT, htop, hreg, hLN⟩ := nums h
  obtain ⟨hLw, hLo⟩ := hreg _ List.mem_cons_self
  obtain ⟨hNw, hNo⟩ := hreg (reg m0 .rsi, 8) (by simp)
  simp only at hLw hLo hNw hNo
  have hB := base_toNat h
  have hof : onceFrame = 112 := rfl
  have hcf : closureFrame = 32 := rfl
  rw [hof] at hj
  obtain ⟨-, -, hstk1, -⟩ := callback_nums h a (by rw [hof]; exact hj) hrsp1
  have hcN : (off (stackBelow m0 48) 24).toNat = (rspOf m0).toNat - 24 := by rw [off, toNat_add_of_lt (by omega), hB]; omega
  have hDN : (off (stackBelow m0 48) 16).toNat = (rspOf m0).toNat - 32 := by rw [off, toNat_add_of_lt (by omega), hB]; omega
  -- `m1` agrees with `m` above `Once::call`'s frame and off the word, with `m0` off the frame, the stack and
  -- the `OnceLock`.
  have hag : ∀ p, ¬ ((rspOf m0).toNat - 160 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 48) → ¬ InRange (off (reg m0 .rdi) 16) 4 p →
      m1.dmem.get? p = m.dmem.get? p := fun p h1 h2 ↦
    hs1 p fun h' ↦ h'.elim (fun h' ↦ h1 (once_frame h a h')) fun h' ↦ h2 (by rwa [a.rdi] at h')
  have hfr : ∀ (b : BitVec 64) (A : Nat), b.toNat = A → (rspOf m0).toNat - 48 ≤ A → A ≤ (rspOf m0).toNat →
      ∀ i < 8, m1.dmem.get? (b + BitVec.ofNat 64 i) = m.dmem.get? (b + BitVec.ofNat 64 i) :=
    fun b A hb h1 h2 i hi ↦ hag _ (by rw [toNat_add_of_lt (by omega), hb]; omega) fun h' ↦ by
      have := (word_lock h h').2
      rw [toNat_add_of_lt (by omega), hb] at this
      omega
  have hn1 : UsizeAt m1.dmem (reg m0 .rsi) n := UsizeAt.of_eq h.2.2.2.2.2.2.2.1 fun i hi ↦ by
    have hq : ((reg m0 .rsi) + BitVec.ofNat 64 i).toNat = (reg m0 .rsi).toNat + i := toNat_add_of_lt (by omega)
    refine (hag _ (by omega) fun h' ↦ ?_).trans (a.same _ fun h' ↦ ?_)
    · have := word_lock h h'; omega
    · have := frame_scratch h (o := 0) (len := 48) (by omega) (by rwa [off, BitVec.add_zero])
      rw [sr_iff h] at this; omega
  have hdNr : (reg m1 .rdi).toNat = (rspOf m0).toNat - 32 := by rw [hrdi1, a.rsi, hDN]
  refine ⟨hrt1, ProverAsm.Runtime.CallRule.of hal1 hdf1, ?_, UsizeAt.of_eq a.cap (hfr _ _ hcN (by omega) (by omega)),
    UsizeAt.of_eq a.lock (hfr _ ((rspOf m0).toNat - 16) (by rw [off, toNat_add_of_lt (by omega), hcN]; omega) (by omega)
      (by omega)), hn1, h.2.2.2.2.2.2.2.2.1, fun i hi ↦ hk1 _ (a.kept _ (h.2.2.2.1 i (by omega))),
    fun r hr ↦ ?_, ?_⟩
  · rw [hrdi1, a.rsi]; exact UsizeAt.of_eq a.data (hfr _ _ hDN (by omega) (by omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · refine ⟨⟨by unfold NoWrap; dsimp only; rw [hdNr]; omega, by unfold Apart; dsimp only; rw [hdNr, hstk1]; omega⟩,
        ?_⟩
      rw [hrdi1, a.rsi]; exact frame_own h (o := 16) (len := 8) (by omega)
    · exact ⟨⟨by unfold NoWrap; dsimp only; rw [hcN]; omega, by unfold Apart; dsimp only; rw [hcN, hstk1]; omega⟩,
        frame_own h (o := 24) (len := 16) (by omega)⟩
    · exact ⟨⟨by unfold NoWrap; dsimp only; omega, by unfold Apart; dsimp only; rw [hstk1]; omega⟩,
        (h.2.2.2.2.2.2.1.1 _ (by simp)).2⟩
    · obtain ⟨-, hLown, hLgot⟩ := h.2.2.2.2.2.2.1.1 _ List.mem_cons_self
      exact ⟨⟨by unfold NoWrap; dsimp only; omega, by unfold Apart; dsimp only; rw [hstk1]; omega⟩,
        fun i hi ↦ hLown i (by omega), fun l hl i hi hin ↦ hLgot l hl i hi (by unfold InRange at hin ⊢; dsimp only at hin ⊢; omega)⟩
  · refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons
      (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> (unfold Apart; dsimp only; rw [hdNr]) <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> (unfold Apart; dsimp only; rw [hcN]) <;> omega
    · rw [List.mem_singleton] at he; subst he
      unfold Apart; dsimp only; omega

/-- **The closure's return**, as `Once::call` needs it: it writes neither `Once::call`'s stack nor the word. -/
theorem closure_ret (h : OnceInitPre rt (initStack Sc) σ n fp m0) (a : AtCall m0 m) {m1 m2 : MachineData}
    (hcb : OnceCallback rt (Sc + closureFrame) σ m m1)
    (hpost : ClosurePost rt Sc σ (off (stackBelow m0 48) 24) (reg m0 .rdi) n m1 m2) : OnceReturn σ m m1 m2 := by
  obtain ⟨⟨j, hj, hrsp1⟩, -, -, -, hk1, -, -⟩ := hcb
  obtain ⟨hdf2, σ', p, hpost, -, -, -, -, -, -, hhk⟩ := hpost
  obtain ⟨hT, htop, -⟩ := nums h
  have hB := base_toNat h
  obtain ⟨hr1, hjN, -, hs1⟩ := callback_nums h a hj hrsp1
  have hof : onceFrame = 112 := rfl
  rw [hof] at hj
  have hcN : (off (stackBelow m0 48) 24).toNat = (rspOf m0).toNat - 24 := by rw [off, toNat_add_of_lt (by omega), hB]; omega
  have hcR : ∀ q, InRange (off (stackBelow m0 48) 24) 8 q → (rspOf m0).toNat - 24 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 16 :=
    fun q h' ↦ by rw [inRange_num hcN (by omega)] at h'; omega
  refine ⟨⟨hpost.regs, hpost.keepOff⟩, hdf2, fun q hq ↦ ?_, hhk⟩
  rw [hjN, inRange_num hr1 (by omega), a.rdi] at hq
  rcases hq with hq | hq
  · have hs : scratchRet m0 (initStack Sc) q := (sr_iff h q).2 (by omega)
    refine (Frame.of_post hpost).get_eq (h.1.2.2.2.1 q hs) (fun h' ↦ by have := hs1 q h'; omega)
      (fun h' ↦ h'.elim (fun h' ↦ by have := hcR q h'; omega) fun h' ↦ (lock_off h (by
        unfold InRange at h' ⊢; omega)).2.2 hs) (hk1 q (a.kept q (smap h hs)))
  · obtain ⟨hL, hL1, hL2⟩ := word_lock h hq
    obtain ⟨ho, hm, hns⟩ := lock_off h hL
    refine (Frame.of_post hpost).get_eq ho (fun h' ↦ hns ((sr_iff h q).2 (by have := hs1 q h'; omega)))
      (fun h' ↦ h'.elim (fun h' ↦ hns ((sr_iff h q).2 (by have := hcR q h'; omega))) fun h' ↦ by
        obtain ⟨-, -, hreg, -⟩ := nums h
        have hnw := (hreg _ List.mem_cons_self).1
        simp only at hnw
        rw [inRange_num rfl (by omega)] at h'; omega) (hk1 q (a.kept q hm))

/-- The frame and the `OnceLock`, the regions of `initialize`'s walks, are within `onceInitRd` and
`onceInitWr`. -/
theorem frame_in (h : OnceInitPre rt (initStack Sc) σ n fp m0) {d : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} :
    (∀ (r : Nat) (b : BitVec 64) (l : Nat),
      (Env.ofMachine d [(stackBelow m0 48, 56), (reg m0 .rdi, 24)] vars ret).regions[r]? = some (b, l) →
      ∀ i < l, onceInitRd Sc m0 (b + BitVec.ofNat 64 i)) ∧
    (∀ (r : Nat) (b : BitVec 64) (l : Nat),
      (Env.ofMachine d [(stackBelow m0 48, 56), (reg m0 .rdi, 24)] vars ret).regions[r]? = some (b, l) →
      r ∉ (Env.ofMachine d [(stackBelow m0 48, 56), (reg m0 .rdi, 24)] vars ret).roRegions →
      ∀ i < l, onceInitWr Sc m0 (b + BitVec.ofNat 64 i)) := by
  have hW : ∀ (r : Nat) (b : BitVec 64) (l : Nat),
      (Env.ofMachine d [(stackBelow m0 48, 56), (reg m0 .rdi, 24)] vars ret).regions[r]? = some (b, l) →
      ∀ i < l, onceInitWr Sc m0 (b + BitVec.ofNat 64 i) := fun r b l hb i hi ↦ by
    match r, hb with
    | 0, hb =>
      cases hb
      exact .inl (frame_scratch h (o := 0) (len := 56) (by omega)
        (by rw [off, BitVec.add_zero]; exact Cfg.inRange_base_add hi))
    | 1, hb => cases hb; exact .inr (Cfg.inRange_base_add hi)
    | _ + 2, hb => simp at hb
  exact ⟨fun r b l hb i hi ↦ .inl (hW r b l hb i hi), fun r b l hb _ ↦ hW r b l hb⟩

/-- **`Once::call`'s precondition** at its entry `m` with the word `v`, from `initialize`'s with that word. -/
theorem once_pre_at (h : OnceInitPre rt (initStack Sc) σ n fp m0) (a : AtCall m0 m) {v : Nat}
    (hv : WordAt m0.dmem (off (reg m0 .rdi) 16) 4 v) :
    RtPre rt (Sc + closureFrame + onceFrame) σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      WordAt m.dmem (reg m .rdi) 4 v ∧ NoWrap (reg m .rdi) 4 ∧
      (∀ p, InRange (reg m .rdi) 4 p → ¬ σ.own p ∧ ¬ scratchRet m (Sc + closureFrame + onceFrame) p) ∧
      GotApart (reg m .rdi) 4 ∧
      WordAt m.dmem (reg m .rdx + 32#64) 8 (Kraken.label! claimOnceClosureLabel).toBitVec.toNat ∧
      NoWrap (reg m .rdx + 32#64) 8 ∧
      (∀ p, InRange (reg m .rdx + 32#64) 8 p →
        ¬ scratchRet m (Sc + closureFrame + onceFrame) p ∧ ¬ InRange (reg m .rdi) 4 p) ∧
      OnceErrnoOk (Sc + closureFrame + onceFrame) m (reg m .rdi) := by
  obtain ⟨hT, htop, hreg, -⟩ := nums h
  obtain ⟨hLw, hLo⟩ := hreg _ List.mem_cons_self
  obtain ⟨hVw, hVo⟩ := hreg claimOnceSlot (by simp)
  simp only [claimOnceSlot] at hLw hLo hVw hVo
  have hB := base_toNat h
  have hrsp2N : (rspOf m).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, hB]
  have hpreO : RtPre rt (Sc + closureFrame + onceFrame) σ m :=
    RtPre.of_push (j := 48) h.1 a.rsp a.kept a.same
  have h16 : (rspOf m).toNat % 16 = 8 := by have := h.2.2.1; rw [hrsp2N]; omega
  have hw3 : WordAt m.dmem (reg m .rdi) 4 v := by
    rw [a.rdi]
    exact hv.of_agree fun i hi ↦ a.same _ fun hin ↦
      (lock_off h (word_lock h (inRange_add hi (by omega))).1).2.2
        (frame_scratch h (o := 0) (len := 48) (by omega) (by rwa [off, BitVec.add_zero]))
  have hnwW : NoWrap (reg m .rdi) 4 := by
    rw [a.rdi]; unfold NoWrap; rw [off, toNat_add_of_lt (by omega)]; omega
  have hwOff : ∀ p, InRange (reg m .rdi) 4 p →
      ¬ σ.own p ∧ ¬ scratchRet m (Sc + closureFrame + onceFrame) p := fun p hp' ↦ by
    rw [a.rdi] at hp'
    obtain ⟨ho, -, hns⟩ := lock_off h (word_lock h hp').1
    refine ⟨ho, fun hs ↦ hns ((sr_iff h p).2 ?_)⟩
    have hso : Sc + closureFrame + onceFrame = Sc + 144 := rfl
    rw [scratchRet_iff (by rw [hrsp2N, hso]; omega) (by rw [hrsp2N]; omega), hrsp2N, hso] at hs
    omega
  have hgotW : GotApart (reg m .rdi) 4 := by
    rw [a.rdi]
    exact fun l hl i hi hin ↦ (h.2.2.2.2.2.2.1.1 _ List.mem_cons_self).2.2 l hl i hi (word_lock h hin).1
  have eV : reg m .rdx + 32#64 = addrOf claimOnceVtableLabel + BitVec.ofNat 64 vtableCallMut := by
    rw [a.rdx]; rfl
  have hvt2 : WordAt m.dmem (reg m .rdx + 32#64) 8 (Kraken.label! claimOnceClosureLabel).toBitVec.toNat := by
    rw [eV]
    exact h.2.2.2.2.2.1.1.of_agree fun i hi ↦ a.same _ fun hin ↦ by
      have hs := frame_scratch h (o := 0) (len := 48) (by omega) (by rwa [off, BitVec.add_zero])
      rw [sr_iff h, toNat_add_of_lt (by omega)] at hs
      omega
  have hsr : ∀ p, scratchRet m (Sc + closureFrame + onceFrame) p → scratchRet m0 (initStack Sc) p := fun p hs ↦ by
    have hso : Sc + closureFrame + onceFrame = Sc + 144 := rfl
    rw [scratchRet_iff (by rw [hrsp2N, hso]; omega) (by rw [hrsp2N]; omega), hrsp2N, hso] at hs
    exact (sr_iff h p).2 (by omega)
  have hLV := (List.pairwise_cons.mp h.2.2.2.2.2.2.1.2).1 claimOnceSlot (by simp)
  unfold Apart at hLV
  simp only [claimOnceSlot] at hLV
  obtain ⟨⟨he1, he2, he3⟩, hea⟩ := h.2.2.2.2.2.2.2.2.2
  refine ⟨hpreO, a.df, h16, hw3, hnwW, hwOff, hgotW, hvt2, by rw [eV]; exact hVw, fun p hp ↦ ?_,
    ⟨fun i hi ↦ a.kept _ (he1 i hi), he2, fun i hi hs ↦ he3 i hi (hsr _ hs)⟩, by rw [a.rdi]; exact hea⟩
  rw [eV, inRange_num rfl hVw] at hp
  refine ⟨fun hs ↦ ?_, fun hw ↦ ?_⟩
  · have := (sr_iff h p).1 (hsr p hs)
    omega
  · rw [a.rdi] at hw
    have := (word_lock h hw).2
    omega

/-- **`Once::call`'s precondition** at its entry `m` with the word `3`, from `initialize`'s. -/
theorem once_pre (h : OnceInitPre rt (initStack Sc) σ n none m0) (a : AtCall m0 m) :
    RtPre rt (Sc + closureFrame + onceFrame) σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      WordAt m.dmem (reg m .rdi) 4 3 ∧ NoWrap (reg m .rdi) 4 ∧
      (∀ p, InRange (reg m .rdi) 4 p → ¬ σ.own p ∧ ¬ scratchRet m (Sc + closureFrame + onceFrame) p) ∧
      GotApart (reg m .rdi) 4 ∧
      WordAt m.dmem (reg m .rdx + 32#64) 8 (Kraken.label! claimOnceClosureLabel).toBitVec.toNat ∧
      NoWrap (reg m .rdx + 32#64) 8 ∧
      (∀ p, InRange (reg m .rdx + 32#64) 8 p →
        ¬ scratchRet m (Sc + closureFrame + onceFrame) p ∧ ¬ InRange (reg m .rdi) 4 p) ∧
      OnceErrnoOk (Sc + closureFrame + onceFrame) m (reg m .rdi) :=
  once_pre_at h a h.2.2.2.2.1

/-- **`Once::call`'s accesses**, the `Once` word, the vtable's `call_mut` word and its stack, within
`initialize`'s. -/
theorem call_in (h : OnceInitPre rt (initStack Sc) σ n fp m0) (a : AtCall m0 m) :
    (∀ q, InRange (reg m .rdi) 4 q ∨ InRange (reg m .rdx + 32#64) 8 q ∨
      scratchRet m (Sc + closureFrame + onceFrame) q ∨ onceInitRd Sc m0 q → onceInitRd Sc m0 q) ∧
    (∀ q, InRange (reg m .rdi) 4 q ∨ scratch m (Sc + closureFrame + onceFrame) q ∨ onceInitWr Sc m0 q →
      onceInitWr Sc m0 q) := by
  obtain ⟨hT, htop, -⟩ := nums h
  have hB := base_toNat h
  have hrsp2N : (rspOf m).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, hB]
  have hso : Sc + closureFrame + onceFrame = Sc + 144 := rfl
  have hword : ∀ q, InRange (reg m .rdi) 4 q → onceInitWr Sc m0 q := fun q hq ↦ by
    rw [a.rdi] at hq; exact .inr (word_lock h hq).1
  have hstk : ∀ q, scratchRet m (Sc + closureFrame + onceFrame) q → onceInitWr Sc m0 q := fun q hq ↦ by
    rw [scratchRet_iff (by rw [hrsp2N, hso]; omega) (by rw [hrsp2N]; omega), hrsp2N, hso] at hq
    exact .inl ((sr_iff h q).2 (by omega))
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases hq with hq | hq | hq | hq
    · exact .inl (hword q hq)
    · rw [a.rdx] at hq; exact .inr (.inr (.inl hq))
    · exact .inl (hstk q hq)
    · exact hq
  · rcases hq with hq | hq | hq
    · exact hword q hq
    · exact hstk q (by unfold scratch at hq; unfold scratchRet; unfold InRange at hq ⊢; omega)
    · exact hq

/-- **The closure's accesses**, called back from `Once::call` at `m1`, within `initialize`'s. -/
theorem closure_in (h : OnceInitPre rt (initStack Sc) σ n fp m0) (a : AtCall m0 m) {m1 : MachineData}
    (hcb : OnceCallback rt (Sc + closureFrame) σ m m1) :
    (∀ q, Once.closureRd Sc (off (stackBelow m0 48) 24) (reg m0 .rsi) (reg m0 .rdi) m1 q → onceInitRd Sc m0 q) ∧
    (∀ q, Once.closureWr Sc (off (stackBelow m0 48) 24) (reg m0 .rdi) m1 q → onceInitWr Sc m0 q) := by
  obtain ⟨⟨j, hj, hrsp1⟩, -, hrdi1, -, -, -, -⟩ := hcb
  obtain ⟨hT, htop, -⟩ := nums h
  obtain ⟨hr1, -, -, -⟩ := callback_nums h a hj hrsp1
  have hof : onceFrame = 112 := rfl
  have hcf : closureFrame = 32 := rfl
  rw [hof] at hj
  have hW : ∀ q, Once.closureWr Sc (off (stackBelow m0 48) 24) (reg m0 .rdi) m1 q → onceInitWr Sc m0 q := by
    rintro q (hq | hq | hq)
    · rw [scratchRet_iff (by rw [hr1, hcf]; omega) (by rw [hr1]; omega), hr1, hcf] at hq
      exact .inl ((sr_iff h q).2 (by omega))
    · exact .inl (frame_scratch h (o := 24) (len := 16) (by omega) hq)
    · exact .inr (by unfold InRange at hq ⊢; omega)
  refine ⟨?_, hW⟩
  rintro q (hq | hq | hq | hq)
  · exact .inl (hW q hq)
  · rw [hrdi1, a.rsi] at hq; exact .inl (.inl (frame_scratch h (o := 16) (len := 8) (by omega) hq))
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inr hq))

end Call

/-! ### After `Once::call` -/

section Back

variable [Host] {k : Nat} {rt : Runtime} {Sc n : Nat} {σ : RtState} {m0 m : MachineData}

/-- **`initialize`'s postcondition right after `Once::call`'s return**, the closure run and the word `0`: the
`OnceLock` holds the closure's fresh flags, and the runtime is in the state that the closure's `calloc` returned. -/
theorem back_post (h : OnceInitPre rt (initStack Sc) σ n none m0) (a : AtCall m0 m) {st3 : MachineState}
    (hsv23 : SavedOff σ.own m st3.data) (hdf3 : st3.data.df = false)
    {m1 m2 : MachineData} (hcb : OnceCallback rt (Sc + closureFrame) σ m m1)
    (hpost : ClosurePost rt Sc σ (off (stackBelow m0 48) 24) (reg m0 .rdi) n m1 m2)
    (hk23 : Kept m2.dmem st3.data.dmem) (hw0 : WordAt st3.data.dmem (reg m .rdi) 4 0)
    (hs23 : SameOutside m2.dmem st3.data.dmem
      (fun p ↦ InRange (reg m .rdi) 4 p ∨ scratch m (Sc + closureFrame + onceFrame) p)) :
    OnceInitPost rt (initStack Sc) σ n none m0 st3.data := by
  obtain ⟨⟨j, hj, hrsp1⟩, -, -, -, hk21, hs21, hrt1⟩ := hcb
  obtain ⟨-, σ', p, hpost, hgift, hhand, hlive, hzero, hbox1, hbox2, hhk12⟩ := hpost
  rw [a.rdi] at hw0 hs23
  have hsown : ∀ q, scratchRet m0 (initStack Sc) q → ¬ σ.own q := h.1.2.2.2.1
  have hsgot := h.1.2.2.2.2.2
  -- The inclusions the run needs, from the numbers.
  have hscrR : ∀ q, scratch m0 (initStack Sc) q → scratchRet m0 (initStack Sc) q := fun q h' ↦ by
    rw [s0_iff h] at h'; rw [sr_iff h]; omega
  have hB48 : ∀ q, InRange (stackBelow m0 48) 48 q → scratch m0 (initStack Sc) q := fun q h' ↦ by
    have := frame_scratch h (o := 0) (len := 48) (by omega) (by rwa [off, BitVec.add_zero])
    rw [sr_iff h] at this
    have hB := base_toNat h
    obtain ⟨hT, -⟩ := nums h
    rw [inRange_num hB (by omega)] at h'; rw [s0_iff h]; omega
  have honceS : ∀ q, onceFrameAt m q → scratch m0 (initStack Sc) q := fun q h' ↦ by
    have := once_frame h a h'; have := (nums h).1; rw [s0_iff h]; omega
  have hcS : ∀ q, InRange (off (stackBelow m0 48) 24) 8 q → scratch m0 (initStack Sc) q := fun q h' ↦ by
    have := frame_scratch h (o := 24) (len := 8) (by omega) h'
    have hB := base_toNat h
    obtain ⟨hT, -⟩ := nums h
    rw [inRange_num (A := (rspOf m0).toNat - 24) (by rw [off, toNat_add_of_lt (by omega), hB]; omega) (by omega)] at h'
    rw [s0_iff h]; omega
  have hs2S : ∀ q, scratch m (Sc + closureFrame + onceFrame) q → scratch m0 (initStack Sc) q := fun q h' ↦ by
    have := once_scratch h a h'; rw [s0_iff h]; omega
  have hs1S : ∀ q, scratch m1 (Sc + closureFrame) q → scratch m0 (initStack Sc) q := fun q h' ↦ by
    have := (callback_nums h a hj hrsp1).2.2.2 q h'; have := (nums h).1; have : j ≤ 112 := hj
    rw [s0_iff h]; omega
  have hWL : ∀ q, InRange (off (reg m0 .rdi) 16) 4 q → InRange (reg m0 .rdi) 24 q := fun q h' ↦ (word_lock h h').1
  have hL16 : ∀ q, InRange (reg m0 .rdi) 16 q → InRange (reg m0 .rdi) 24 q ∧ ¬ InRange (off (reg m0 .rdi) 16) 4 q ∧
      ¬ scratch m (Sc + closureFrame + onceFrame) q := fun q h' ↦ by
    obtain ⟨-, -, hreg, -⟩ := nums h
    have hnw := (hreg _ List.mem_cons_self).1
    simp only at hnw
    rw [inRange_num rfl (by omega)] at h'
    refine ⟨(inRange_num rfl hnw).2 (by omega), fun h'' ↦ by have := (word_lock h h'').2; omega, fun h'' ↦ ?_⟩
    have := lock_off h ((inRange_num rfl hnw).2 (by omega) : InRange (reg m0 .rdi) 24 q)
    exact this.2.2 (hscrR q (hs2S q h''))
  -- What the closure gave the runtime: nothing; what it handed out: neither the stack nor the `OnceLock`.
  have hk02 := a.kept
  have hown' : ∀ q, σ'.own q → σ.own q ∨ (m0.dmem.get? q).isNone := fun q hq ↦
    (hgift q hq).imp id (isNone_of_kept fun x h' ↦ hk21 x (hk02 x h'))
  have hmine : ∀ q, (scratchRet m0 (initStack Sc) q ∨ InRange (reg m0 .rdi) 24 q) → ¬ σ'.own q := fun q hq ho ↦ by
    rcases hown' q ho with h' | h'
    · exact hq.elim (fun hq ↦ hsown q hq h') fun hq ↦ (lock_off h hq).1 h'
    · exact not_isNone_of_isSome (hq.elim (smap h) fun hq ↦ (lock_off h hq).2.1) h'
  have hnew : ∀ i < n, ¬ (scratchRet m0 (initStack Sc) (p + BitVec.ofNat 64 i) ∨ InRange (reg m0 .rdi) 24 (p + BitVec.ofNat 64 i)) :=
    fun i hi hq ↦ by
      rcases (hhand.2.2 i hi).1 with h' | h' | h'
      · exact hq.elim (fun hq ↦ hsown _ hq h') fun hq ↦ (lock_off h hq).1 h'
      · exact not_isNone_of_isSome (hk21 _ (hk02 _ (hq.elim (smap h) fun hq ↦ (lock_off h hq).2.1))) h'
      · exact h'
  -- What was data memory at the entry and is none of the runtime's is data memory at `Once::call`'s return.
  have hkAll : ∀ q, ¬ σ.own q → (m0.dmem.get? q).isSome → (st3.data.dmem.get? q).isSome := fun q ho hm ↦
    hk23 q (hpost.1.2 q (fun h' ↦ h'.elim ho id) (hk21 q (hk02 q hm)))
  -- The run's effect on the runtime, from the entry to `Once::call`'s return.
  have hF02 : Frame rt σ σ (InRange (stackBelow m0 48) 48) (fun _ ↦ False) m0 m :=
    Frame.of_writes h.1 hk02 a.same fun q h' ↦ hscrR q (hB48 q h')
  have hF21 : Frame rt σ σ (onceFrameAt m) (InRange (off (reg m0 .rdi) 16) 4) m m1 :=
    ⟨fun q _ ↦ hk21 q, hrt1.2.1, hrt1.2.2.1, fun q hq ↦ hs21 q fun h' ↦ hq (h'.elim (fun h' ↦ .inr (.inl h'))
      fun h' ↦ .inr (.inr (.inl (by rw [← a.rdi]; exact h')))), fun _ h' ↦ .inl h', hrt1.2.2.2.2.1, rfl, rfl⟩
  have hF12 : Frame rt σ σ' (fun q ↦ scratch m1 (Sc + closureFrame) q ∨ InRange (off (stackBelow m0 48) 24) 8 q) (InRange (reg m0 .rdi) 16) m1 m2 :=
    ⟨fun q hq ↦ hpost.1.2 q fun h' ↦ hq (h'.elim .inl False.elim), hpost.2.1, hpost.2.2.1, fun q hq ↦ hpost.2.2.2.1 q
      fun h' ↦ hq (by
      rcases h' with h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl (.inl h'))
      · exact h'.elim (fun h' ↦ .inr (.inl (.inr h'))) fun h' ↦ .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr h'))), fun q hq ↦ (hgift q hq).imp_right .inl, hpost.got, hpost.threads⟩
  have hF23 : Frame rt σ' σ' (scratch m (Sc + closureFrame + onceFrame)) (InRange (off (reg m0 .rdi) 16) 4) m2 st3.data := by
    have hno : ∀ q, InRange (off (reg m0 .rdi) 16) 4 q ∨ scratch m (Sc + closureFrame + onceFrame) q → ¬ σ'.own q :=
      fun q h' ↦ hmine q (h'.elim (fun h' ↦ .inr (hWL q h')) fun h' ↦ .inl (hscrR q (hs2S q h')))
    refine ⟨fun q _ ↦ hk23 q, rt.inv_frame σ' _ _ hF12.2.1 fun q hq ↦ hs23 q fun h' ↦ hno q h' hq,
      LiveApart.of_kept hF12.2.2.1 hk23, fun q hq ↦ hs23 q fun h' ↦ hq ?_, fun _ h' ↦ .inl h',
      GotSlots.of_sameOutside hF12.2.2.2.2.2.1 hs23 fun l hl i hi h' ↦ ?_, rfl, rfl⟩
    · rcases h' with h' | h'
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inl h')
    · rcases h' with h' | h'
      · exact (h.2.2.2.2.2.2.1.1 _ List.mem_cons_self).2.2 l hl i hi (hWL _ h')
      · exact hsgot l hl i hi (hscrR _ (hs2S _ h'))
  have hF : Frame rt σ σ' (scratch m0 (initStack Sc)) (InRange (reg m0 .rdi) 24) m0 st3.data := by
    refine (((hF02.trans hF21).trans hF12).trans hF23).mono ?_ ?_
    · rintro q (((h' | h') | h' | h') | h')
      · exact hB48 q h'
      · exact honceS q h'
      · exact hs1S q h'
      · exact hcS q h'
      · exact hs2S q h'
    · rintro q (((h' | h') | h') | h')
      · exact h'.elim
      · exact hWL q h'
      · exact (hL16 q h').1
      · exact hWL q h'
  -- A byte neither the word nor `Once::call`'s stack, as the closure left it.
  have hag23 : ∀ q, ¬ (scratchRet m0 (initStack Sc) q ∨ InRange (reg m0 .rdi) 24 q) ∨ InRange (reg m0 .rdi) 16 q →
      st3.data.dmem.get? q = m2.dmem.get? q := fun q hq ↦ by
    refine hs23 q fun h' ↦ ?_
    rcases hq with hq | hq
    · exact hq (h'.elim (fun h' ↦ .inr (hWL q h')) fun h' ↦ .inl (hscrR q (hs2S q h')))
    · exact h'.elim (hL16 q hq).2.1 (hL16 q hq).2.2
  refine ⟨σ', (p, n), RtPost.of_frame_rt (fun r hr ↦ (hsv23.1 r hr).trans (a.saved.1 r hr)) hF (fun _ h ↦ h)
      fun q hq hm ↦ hkAll q (lock_off h hq).1 hm,
    fun x hx ↦ hmine x (.inr hx), fun b hb ↦ by rw [hlive]; exact List.mem_cons_of_mem _ hb,
    hdf3, ⟨hw0, ?_, ?_, fun i hi ↦ hk23 _ (hhand.1 i hi)⟩,
    fun _ ↦ ⟨rfl, fun g hg ↦ by rw [hag23 _ (.inl (hnew g hg))]; exact hzero g hg, ?_⟩,
    fun _ h ↦ (by cases h), ?_⟩
  · exact UsizeAt.of_eq hbox1 fun i hi ↦ hag23 _ (.inr (inRange_add (Nat.lt_of_lt_of_le hi (by decide))
      (Nat.lt_of_lt_of_le hi (by decide))))
  · exact UsizeAt.of_eq hbox2 fun i hi ↦ hag23 _ (.inr (by
      rw [off, addr_add]; exact inRange_add (Nat.add_lt_add_left hi 8)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi 8) (by decide))))
  · -- The flags' block: handed out by the closure, not live before.
    refine ⟨⟨fun i hi ↦ hk23 _ (hhand.1 i hi), hhand.2.1, fun i hi ↦ ?_⟩,
      by rw [hlive]; exact List.mem_cons_self, fun hb ↦ ?_⟩
    · obtain ⟨h1, h2, -⟩ := hhand.2.2 i hi
      exact ⟨h1.imp_right fun h' ↦ h'.imp_left (isNone_of_kept fun x h' ↦ hk21 x (hk02 x h')), h2,
        fun hs ↦ hnew i hi (.inl hs)⟩
    · have hla := hrt1.2.2.1
      have hn0 := h.2.2.2.2.2.2.2.2.1
      rcases (hhand.2.2 0 hn0).1 with h' | h' | h'
      · exact hla.1 _ hb 0 hn0 h'
      · exact not_isNone_of_isSome ((hla.2.2 _ hb).1 0 hn0) h'
      · exact h'
  · -- The hole: the frame and the word written, mapped bytes; the closure's run keeps it (`ClosurePost`).
    have hm0 : ∀ q, scratch m0 (initStack Sc) q ∨ InRange (reg m0 .rdi) 24 q → (m0.dmem.get? q).isSome :=
      fun q h' ↦ h'.elim (fun h' ↦ smap h (hscrR q h')) fun h' ↦ (lock_off h h').2.1
    exact (((HoleKept.of_sameOutside a.same fun q h' ↦ hm0 q (.inl (hB48 q h'))).trans
      (HoleKept.of_sameOutside hs21 fun q h' ↦ hk02 q (hm0 q (h'.elim (fun h' ↦ .inl (honceS q h'))
        fun h' ↦ .inr (hWL q (by rwa [a.rdi] at h')))))).trans hhk12).trans
      (HoleKept.of_sameOutside hs23 fun q h' ↦ hpost.1.2 q
        (fun ho ↦ ho.elim (h'.elim (fun h' ↦ (lock_off h (hWL q h')).1) fun h' ↦ hsown q (hscrR q (hs2S q h'))) id)
        (hk21 q (hk02 q (hm0 q (h'.elim (fun h' ↦ .inr (hWL q h')) fun h' ↦ .inl (hs2S q h'))))))

/-- **The state right after `Once::call` returned** to `initialize`, entered at `m0` on no flags: the machine at `b3`,
RSP 8 above the frame's base, and `initialize`'s postcondition, which names the runtime's new state and the flags'
block. -/
@[expose] def OnceBack (k : Nat) (rt : Runtime) (Sc n : Nat) (σ : RtState) (m0 : MachineData) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (k + b3Offset) ∧ rspOf st.data = stackBelow m0 48 + 8#64 ∧
    OnceInitPost rt (initStack Sc) σ n none m0 st.data

/-- `Once::call`'s return, as its contract states it, is that state. -/
theorem OnceBack.of_ret (h : OnceInitPre rt (initStack Sc) σ n none m0) {st2 st3 : MachineState}
    (a : AtCall m0 st2.data) (hret : retOf st2.data = Host.addrOf (k + b3Offset))
    (hr : RetOf (CallRet rt Sc n σ m0) st2.data st3) : OnceBack k rt Sc n σ m0 st3 := by
  obtain ⟨hpc3, hrsp3, hsv23, hdf3, hpost3, -⟩ := hr
  obtain ⟨m1, m2, hcb1, -, hpost, hk23, hw0, hs23⟩ := hpost3 (once_pre h a).2.2.2.1
  exact ⟨hpc3.trans hret, by rw [hrsp3, a.rsp], back_post h a hsv23 hdf3 hcb1 hpost hk23 hw0 hs23⟩

/-- **`b3` from any memory**: it releases the locals and returns, each step reading only the return address at the RSP
of `initialize`'s entry `mi` and writing nothing. The memory is the one there: only the 8 bytes of the return address
must be the entry's. -/
theorem back_ret (hp : Placed code k) {mi : MachineData} (hst : StackOk mi 0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b3Offset)) (hrsp : rspOf st.data = stackBelow mi 48 + 8#64)
    (hret : ∀ i < 8, st.data.dmem.get? (rspOf mi + BitVec.ofNat 64 i) = mi.dmem.get? (rspOf mi + BitVec.ofNat 64 i)) :
    Eventually (step1Acc (InRange (rspOf mi) 8) (fun _ ↦ False) Host.exe) (fun s ↦ s.pc = retOf mi ∧
      rspOf s.data = rspOf mi + 8#64 ∧ (∀ r, calleeSaved r = true → s.data.regs.get64 r = st.data.regs.get64 r) ∧
      s.data.df = st.data.df ∧ s.data.dmem = st.data.dmem) st := by
  have hb : stackBelow mi 0 = rspOf mi := by rw [stackBelow]; exact BitVec.sub_zero _
  let env : Env := { frameEnv mi st.data 0 [] with roRegions := [0] }
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ ?_, frame_noWrap hst⟩, trivial⟩ (List.pairwise_singleton _ _)
    have h : stackBelow mi 0 + BitVec.ofNat 64 i = rspOf mi + BitVec.ofNat 64 i := by rw [hb]
    show (st.data.dmem.get? (stackBelow mi 0 + BitVec.ofNat 64 i)).isSome
    rw [h, hret i hi, ← h]
    exact hst.2.2 i hi
  have hm : Match env rS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = stackBelow mi 0 + BitVec.ofInt 64 (-40)
    rw [hrsp, hb, stackBelow, show BitVec.ofInt 64 (-40) = 18446744073709551576#64 by decide]
    bv_omega
  have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atAcc hk3 q3.run hwf.toWFRo (fun _ h ↦ by rw [q3_exit] at h; cases h) hpc hm
    (fun r b n hb' i hi ↦ ?_) (fun r b n hb' hr i hi ↦ ?_) fun st4 hm4 hpc4 ↦ .done _ ?_
  · match r, hb' with
    | 0, hb' => cases hb'; rw [hb]; exact Cfg.inRange_base_add hi
    | _ + 1, hb' => simp [env, frameEnv, Env.ofMachine] at hb'
  · match r, hb' with
    | 0, _ => exact hr (List.mem_singleton_self 0)
    | _ + 1, hb' => simp [env, frameEnv, Env.ofMachine] at hb'
  · rw [q3_exit] at hpc4
    simp only [PcOk] at hpc4
    refine ⟨?_, ?_, (hm.saved hm4 hwf rfl q3_keeps).1, hm4.df, hm4.dmem_eq hwf q3_mem⟩
    · rw [hpc4]; exact load_ret (F := 0) (rest := []) hst hret
    · show st4.data.regs.get64 .rsp = _
      rw [hm4.regs .rsp _ q3_rsp]
      exact frame_rsp (m := st.data) (rest := []) 0 8

/-- The return address is as at `initialize`'s entry. -/
theorem OnceBack.ret_byte (h : OnceInitPre rt (initStack Sc) σ n none m0) {st3 : MachineState}
    (b : OnceBack k rt Sc n σ m0 st3) :
    ∀ i < 8, st3.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) := by
  intro i hi
  have hT := (nums h).1
  have htop := (nums h).2.1
  have hiN : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := toNat_add_of_lt (by omega)
  have hs : scratchRet m0 (initStack Sc) (rspOf m0 + BitVec.ofNat 64 i) := (sr_iff h _).2 (by omega)
  obtain ⟨-, -, _, _, hr, -⟩ := b
  refine hr.2.2.2.1 _ fun h' ↦ ?_
  rcases h' with h' | h' | h' | h'
  · exact h.1.2.2.2.1 _ hs h'
  · rw [s0_iff h] at h'; omega
  · exact (lock_off h h').2.2 hs
  · exact not_isNone_of_isSome (smap h hs) h'

/-- **A return of `b3` in the memory of the cut is one in `initialize`'s contract**: the postcondition reads the
callee-saved registers, the direction flag and the memory. -/
theorem OnceBack.ret_of {st3 st4 : MachineState} (b : OnceBack k rt Sc n σ m0 st3) (hpc : st4.pc = retOf m0)
    (hrsp : rspOf st4.data = rspOf m0 + 8#64)
    (hsv : ∀ r, calleeSaved r = true → st4.data.regs.get64 r = st3.data.regs.get64 r)
    (hdf : st4.data.df = st3.data.df) (hd4 : st4.data.dmem = st3.data.dmem) :
    RetOf (OnceInitPost rt (initStack Sc) σ n none) m0 st4 := by
  refine ⟨hpc, hrsp, ?_⟩
  obtain ⟨-, -, σ', fp', hr, h1, h2, h3, h4, h5, h6, h7⟩ := b
  have hr' : RtPost rt (initStack Sc) σ σ' (InRange (reg m0 .rdi) 24) m0 st4.data := by
    refine ⟨⟨fun r hr0 ↦ (hsv r hr0).trans (hr.1.1 r hr0), by rw [hd4]; exact hr.1.2⟩, ?_⟩
    rw [hd4]; exact hr.2
  refine ⟨σ', fp', hr', h1, h2, hdf.trans h3, by rw [hd4]; exact h4, fun hn ↦ ?_, h6, fun q hq hn ↦ ?_⟩
  · obtain ⟨h51, h52, ⟨h53, h54, h55⟩, h56⟩ := h5 hn
    exact ⟨h51, by rw [hd4]; exact h52, ⟨by rw [hd4]; exact h53, h54, h55⟩, h56⟩
  · rw [hd4]; exact h7 q hq hn

/-- **From right after `Once::call`'s return**: `b3` releases the locals and returns. -/
theorem once_back_step (hp : Placed code k) {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (onceInitRd Sc m0) (onceInitWr Sc m0) Host.exe s P → Eventually tr P s)
    (h : OnceInitPre rt (initStack Sc) σ n none m0) {st3 : MachineState} (b : OnceBack k rt Sc n σ m0 st3) :
    Eventually tr (RetOf (OnceInitPost rt (initStack Sc) σ n none) m0) st3 := by
  refine (back_ret hp (StackOk.mono h.1.1 (Nat.zero_le _)) b.1 b.2.1 (b.ret_byte h)).thenR (fun s P hs ↦ hlift s P
    (Kraken.Effects.AllAcc.mono (fun q hq ↦ ?_) (fun _ h ↦ h.elim) hs)) fun _ ⟨h1, h2, h3, h4, h5⟩ ↦
      .done _ (b.ret_of h1 h2 h3 h4 h5)
  obtain ⟨i, hi, rfl⟩ := off_of_inRange hq
  have hT := (nums h).1
  have htop := (nums h).2.1
  have hiN : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := toNat_add_of_lt (by omega)
  exact .inl (.inl ((sr_iff h _).2 (by rw [off, hiN]; omega)))

/-- **From `Once::call`'s entry** with the word `3`: `Once::call`'s run to its return (`hcall`, as its
contract states it), then `once_back_step`. -/
theorem call_step (hp : Placed code k) {tr : MachineState → (MachineState → Prop) → Prop} {Stp : MachineState → Prop}
    (hlift : ∀ s P, step1Acc (onceInitRd Sc m0) (onceInitWr Sc m0) Host.exe s P → Eventually tr P s)
    (h : OnceInitPre rt (initStack Sc) σ n none m0) {st2 : MachineState} (a : AtCall m0 st2.data)
    (hret : retOf st2.data = Host.addrOf (k + b3Offset))
    (hcall : Eventually tr (fun st ↦ RetOf (CallRet rt Sc n σ m0) st2.data st ∨ Stp st) st2) :
    Eventually tr (fun st ↦ RetOf (OnceInitPost rt (initStack Sc) σ n none) m0 st ∨ Stp st) st2 :=
  hcall.bindR fun _ h3 ↦ h3.elim
    (fun h3 ↦ (once_back_step hp hlift h (.of_ret h a hret h3)).monoR fun _ h ↦ .inl h) fun h3 ↦ .done _ (.inr h3)

end Back

/-! ### The entry -/

section Entry

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat}

/-- The entry's environment: region 0 the frame, 1 the `OnceLock`. -/
abbrev env0 (k : Nat) (m0 : MachineData) : Env :=
  Env.ofMachine m0 [(stackBelow m0 48, 56), (reg m0 .rdi, 24)] (fun _ ↦ 0)
    (Host.addrOf (k + b2Offset + b2.length)).toBitVec

/-- **`b2`**: the locals written, the call of `Once::call`. -/
theorem at_call {σ : RtState} {n : Nat} {fp : Option (BitVec 64 × Nat)} {m0 : MachineData}
    (h : OnceInitPre rt (initStack Sc) σ n fp m0) (hwf : (env0 k m0).WF) (hm0 : Match (env0 k m0) eS m0)
    {st2 : MachineState} (hm2 : Match (env0 k m0) q2.out st2.data) (hdf2 : st2.data.df = false) :
    AtCall m0 st2.data := by
  obtain ⟨hrsp2, hrdi2, hrsi2, hrdx2⟩ := q2_regs
  have hb0 : (env0 k m0).regions[0]? = some (stackBelow m0 48, 56) := rfl
  have hT := (nums h).1
  have hB := base_toNat h
  refine ⟨?_, ?_, ?_, ?_, hm2.kept hwf, ?_, ?_, ?_, ?_, hm0.saved hm2 hwf rfl q2_keeps, hdf2⟩
  · show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp2]
    show (stackBelow m0 48) + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ hrdi2]
    show (reg m0 .rdi) + BitVec.ofInt 64 16 = _
    rw [show BitVec.ofInt 64 16 = 16#64 by decide]
  · show st2.data.regs.get64 .rsi = _
    rw [hm2.regs .rsi _ hrsi2]
    show (stackBelow m0 48) + BitVec.ofInt 64 16 = _
    rw [show BitVec.ofInt 64 16 = 16#64 by decide]
  · show st2.data.regs.get64 .rdx = _
    rw [hm2.regs .rdx _ hrdx2]; rfl
  · intro q hq
    refine hm2.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q2_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    have hwr : w.r = 0 ∧ w.off + w.n ≤ 48 := by rcases hw' with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hwr.1, hb0] at hbs
    cases hbs
    rw [inRange_num hB (by omega)]
    omega
  · have := usize_leaf hm2 hb0 (off := 16) (v := .ptr 0 24) (by omega) (by rw [q2_mem]; decide)
    rwa [show (Sym.ptr 0 24).eval (env0 k m0) = (off (stackBelow m0 48) 24) by
      show (stackBelow m0 48) + BitVec.ofInt 64 24 = _; rw [show BitVec.ofInt 64 24 = 24#64 by decide]] at this
  · exact usize_leaf hm2 hb0 (off := 24) (v := .reg .rsi) (by omega) (by rw [q2_mem]; decide)
  · have := usize_leaf hm2 hb0 (off := 32) (v := .ptr 1 0) (by omega) (by rw [q2_mem]; decide)
    rwa [show (Sym.ptr 1 0).eval (env0 k m0) = (reg m0 .rdi) by
        show (reg m0 .rdi) + BitVec.ofInt 64 0 = _; rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero],
      show (stackBelow m0 48) + BitVec.ofNat 64 32 = off (off (stackBelow m0 48) 24) 8 by rw [off, off, addr_add]]
      at this

/-- **`initialize`'s run to its return or to the entry of `Once::call`**, under any step relation `tr` that takes each
step within `onceInitRd` and `onceInitWr` (`hlift`): it returns when the flags are there, and calls `Once::call` when
they are not. -/
theorem once_init_to (hp : Placed code k) {σ : RtState} {n : Nat} {fp : Option (BitVec 64 × Nat)}
    {m0 : MachineData} (h : OnceInitPre rt (initStack Sc) σ n fp m0)
    {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (onceInitRd Sc m0) (onceInitWr Sc m0) Host.exe s P → Eventually tr P s) :
    Eventually tr (fun st ↦ (fp ≠ none ∧ RetOf (OnceInitPost rt (initStack Sc) σ n fp) m0 st) ∨
      (fp = none ∧ AtCall m0 st.data ∧ st.pc = Kraken.label! onceCallLabel ∧
        retOf st.data = Host.addrOf (k + b3Offset))) ⟨m0, Kraken.label! onceInitLabel⟩ := by
  obtain ⟨hT, htop, hreg, -⟩ := nums h
  obtain ⟨hLw, hLo⟩ := hreg _ List.mem_cons_self
  simp only at hLw hLo
  have hB := base_toNat h
  have hwf : (env0 k m0).WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ smap h (frame_scratch h (o := 0) (len := 56) (by omega)
      (by rw [off, BitVec.add_zero]; exact inRange_add hi (by omega))), ?_⟩, ⟨h.2.2.2.1, hLw⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · show (stackBelow m0 48).toNat + 56 ≤ 2 ^ 64; omega
    · rw [List.mem_singleton] at he; subst he
      show (stackBelow m0 48).toNat + 56 ≤ (reg m0 .rdi).toNat ∨ (reg m0 .rdi).toNat + 24 ≤ (stackBelow m0 48).toNat
      omega
  have hm0 : Match (env0 k m0) eS m0 := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf m0 = (stackBelow m0 48) + BitVec.ofInt 64 48
      rw [show BitVec.ofInt 64 48 = 48#64 by decide]
      exact (BitVec.sub_add_cancel _ _).symm
    · show (reg m0 .rdi) = (reg m0 .rdi) + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  -- `b0`: the test of the word.
  rw [show onceInitLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine (exec_thenAcc (R := fun st ↦ Match (env0 k m0) q0.out st.data ∧
      PcOk (env0 k m0) q0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 q0.run hwf.toWFRo
    (fun _ h ↦ by rw [q0_exit] at h; cases h) hm0 (frame_in h).1 (frame_in h).2
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift fun st1 ⟨hm1, hpc1⟩ ↦ ?_
  rw [q0_exit] at hpc1
  simp only [PcOk] at hpc1
  have hlock := h.2.2.2.2.1
  cases fp with
  | some fv =>
    -- The flags are there: `b1` returns.
    obtain ⟨f, nf⟩ := fv
    rw [wordNe_eval (env := env0 k m0) (v := 0) hlock.1 (.inl rfl)] at hpc1
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [Nat.add_assoc, b0_next] at hpc1
    have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine (exec_atAcc (R := fun st ↦ Match (env0 k m0) q1.out st.data ∧
        PcOk (env0 k m0) q1.exit (Host.addrOf (k + b1Offset + b1.length)) st) hk1 q1.run hwf.toWFRo
      (fun _ h ↦ by rw [q1_exit] at h; cases h) hpc1 hm1 (frame_in h).1 (frame_in h).2
      fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift fun st2 ⟨hm2, hpc2⟩ ↦
        .done _ (.inl ⟨Option.some_ne_none _, ?_⟩)
    rw [q1_exit] at hpc2
    simp only [PcOk] at hpc2
    have hd2 : st2.data.dmem = m0.dmem := hm2.dmem_eq hwf q1_mem
    have hsv : Saved m0 st2.data := hm0.saved hm2 hwf rfl q1_keeps
    refine ⟨?_, ?_, σ, (f, nf), ?_, fun x hx ↦ (lock_off h hx).1, fun _ h ↦ h, hm2.df.trans h.2.1,
      by rw [hd2]; exact hlock, fun h ↦ absurd h (Option.some_ne_none _), fun _ h ↦ Option.some.inj h,
      fun _ _ hn ↦ by rwa [hd2]⟩
    · rw [hpc2]
      exact load_ret (F := 48) (rest := [(reg m0 .rdi, 24)])
        (StackOk.mono h.1.1 (Nat.le_trans (by decide : 48 ≤ 192) (Nat.le_add_left 192 Sc))) fun _ _ ↦ rfl
    · show st2.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ q1_rsp]
      exact frame_rsp (m := m0) (rest := [(reg m0 .rdi, 24)]) 48 8
    · exact RtPost.of_frame_rt hsv.1 ((Frame.refl h.1).congr hd2) (W := fun _ ↦ False) (fun _ h ↦ h.elim)
        fun q _ hm ↦ by rw [hd2]; exact hm
  | none =>
    -- The word `3`: `b2` calls `Once::call`.
    rw [wordNe_eval (env := env0 k m0) (v := 3) (by exact hlock) (.inr rfl)] at hpc1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, decide_true, ↓reduceIte] at hpc1
    rw [hp.label label_1_at, label_1_eq] at hpc1
    have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine (exec_atAcc (R := fun st ↦ Match (env0 k m0) q2.out st.data ∧
        PcOk (env0 k m0) q2.exit (Host.addrOf (k + b2Offset + b2.length)) st) hk2 q2.run hwf.toWFRo
      (fun _ _ ↦ rfl) hpc1 hm1 (frame_in h).1 (frame_in h).2 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift
      fun st2 ⟨hm2, hpc2⟩ ↦ ?_
    rw [q2_exit] at hpc2
    simp only [PcOk] at hpc2
    have a := at_call h hwf hm0 hm2 (hm2.df.trans h.2.1)
    exact .done _ (.inr ⟨rfl, a, hpc2.1, by rw [hpc2.2, Nat.add_assoc, b2_next]⟩)

/-- **`initialize`'s run**, under any step relation `tr` that takes each step within `onceInitRd` and
`onceInitWr` (`hlift`) and in which `Once::call`, called with the word `3`, returns as its contract states it
(`hcall`). -/
theorem once_init_run (hp : Placed code k) {σ : RtState} {n : Nat} {fp : Option (BitVec 64 × Nat)}
    {m0 : MachineData} (h : OnceInitPre rt (initStack Sc) σ n fp m0)
    {tr : MachineState → (MachineState → Prop) → Prop} {Stp : MachineState → Prop}
    (hlift : ∀ s P, step1Acc (onceInitRd Sc m0) (onceInitWr Sc m0) Host.exe s P → Eventually tr P s)
    (hcall : fp = none → ∀ st2 : MachineState, AtCall m0 st2.data → st2.pc = Kraken.label! onceCallLabel →
      Eventually tr (fun st ↦ RetOf (CallRet rt Sc n σ m0) st2.data st ∨ Stp st) st2) :
    Eventually tr (fun st ↦ RetOf (OnceInitPost rt (initStack Sc) σ n fp) m0 st ∨ Stp st)
      ⟨m0, Kraken.label! onceInitLabel⟩ := by
  refine (once_init_to hp h hlift).bindR fun st2 hs ↦ ?_
  rcases hs with ⟨-, hs⟩ | ⟨rfl, a, hpc, hret⟩
  · exact .done _ (.inl hs)
  · exact call_step hp hlift h a hret (hcall rfl st2 a hpc)

/-- **`OnceLock::initialize` meets `OnceInitSpec`**, from `Once::call`'s contract and the closure's, at the
stack the closure, `Once::call` and `initialize`'s 48 bytes take. -/
theorem once_init_spec (hp : Placed code k) (honce : OnceCallSpec rt (Sc + closureFrame))
    (hcl : ClosureSpec rt Sc) : OnceInitSpec rt (Sc + closureFrame + onceFrame + 48) := by
  intro σ n fp m0 h
  change OnceInitPre rt (initStack Sc) σ n fp m0 at h
  refine once_init_run hp h (fun _ _ h ↦ Kraken.Effects.AllAcc.step1 h) fun hfp st2 a hpc ↦ ?_
  subst hfp
  refine eventually_at hpc ((honce AtStop σ (Kraken.label! claimOnceClosureLabel) (fun m ↦ m = st2.data)
    (fun _ m1 m2 ↦ ClosurePost rt Sc σ (off (stackBelow m0 48) 24) (reg m0 .rdi) n m1 m2) ?_ st2.data
    (by obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := once_pre h a
        exact ⟨rfl, h1, h2, h3, .inl h4, h5, h6, h7, h8, h9⟩)).mono
      fun _ h' ↦ h'.imp_right And.left)
  rintro m rfl m1 hcb1
  exact (hcl σ (off (stackBelow m0 48) 24) (reg m0 .rsi) (reg m0 .rdi) n m1 (closure_pre h a hcb1)).mono fun st h' ↦
    h'.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, closure_ret h a hcb1 h3, h3⟩) fun h ↦ ⟨h, h⟩

/-- **`OnceLock::initialize`'s contract, its accesses confined**: `OnceInitSpec` at the stack `initStack Sc`,
each step reading only `onceInitRd` and writing only `onceInitWr` of the entry state, `Once::call` taken as
one step within them (`OnceCallIn`), the closure it calls within them too. -/
@[expose] def OnceInitSpecIn (rt : Runtime) (Sc : Nat) : Prop :=
  ∀ σ n fp m, rt.pre σ → OnceInitPre rt (initStack Sc) σ n fp m →
    Eventually (SegStepIn Host.exe rt (onceInitRd Sc m) (onceInitWr Sc m))
      (fun st ↦ RetOf (OnceInitPost rt (initStack Sc) σ n fp) m st ∨ AtStop st) ⟨m, Kraken.label! onceInitLabel⟩

/-- **`initialize`'s `Once::call` as one step** (`OnceCallIn`) within `initialize`'s accesses, from its entry `st2`
with the word `3`, the closure's accesses within them: it returns as its contract states it, or stops. -/
theorem once_call_in (hcl : Once.ClosureSpecIn rt Sc) {σ : RtState} {n : Nat} {m0 : MachineData} (hσ : rt.pre σ)
    (h : OnceInitPre rt (initStack Sc) σ n none m0) {st2 : MachineState} (a : AtCall m0 st2.data)
    (hpc : st2.pc = Kraken.label! onceCallLabel) :
    OnceCallIn Host.exe rt (onceInitRd Sc m0) (onceInitWr Sc m0) st2
      (fun st ↦ RetOf (CallRet rt Sc n σ m0) st2.data st ∨ AtStop st) := by
  obtain ⟨hpreO, hdf2, h16, hw3, hnwW, hwOff, hgotW, hvt2, hvnw⟩ := once_pre h a
  obtain ⟨hRd, hWr⟩ := call_in h a
  refine ⟨Sc + closureFrame, σ, Kraken.label! claimOnceClosureLabel, onceInitRd Sc m0,
    onceInitWr Sc m0, fun _ m1 m2 ↦ ClosurePost rt Sc σ (off (stackBelow m0 48) 24) (reg m0 .rdi) n m1 m2,
    hpc, ⟨hσ, hpreO, hdf2, h16, .inl hw3, hnwW, hwOff, hgotW, hvt2, hvnw⟩, fun q hq ↦ hRd q hq, fun q hq ↦ hWr q hq,
    fun _ m1 hcb1 ↦ ?_, fun _ h ↦ h⟩
  obtain ⟨hcRd, hcWr⟩ := closure_in h a hcb1
  exact ((hcl σ (off (stackBelow m0 48) 24) (reg m0 .rsi) (reg m0 .rdi) n m1 hσ (closure_pre h a hcb1)).of_imp
    fun _ _ h ↦ Keccak.X64.step0In_mono hcRd hcWr h).monoR fun st h' ↦
      h'.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, closure_ret h a hcb1 h3, h3⟩) id

/-- **`OnceLock::initialize` meets its contract, its accesses confined**, from the closure's confined
contract: `Once::call` one step (`once_call_in`) within `initialize`'s accesses, the closure's within them. -/
theorem once_init_specIn (hp : Placed code k) (hcl : Once.ClosureSpecIn rt Sc) : OnceInitSpecIn rt Sc := by
  intro σ n fp m0 hσ h
  refine once_init_run hp h (fun _ _ h ↦ .single (.inl (.inl (step1Acc_iff.mp h)))) fun hfp st2 a hpc ↦ ?_
  subst hfp
  exact .step _ _ (.inr (once_call_in hcl hσ h a hpc)) fun _ h ↦ .done _ h

end Entry

end

#guard_axioms once_init_spec
#guard_axioms once_init_specIn

end ProverAsm.Commit.X64.OnceInit
