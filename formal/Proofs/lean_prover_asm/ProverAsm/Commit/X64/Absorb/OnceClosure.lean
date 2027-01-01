module

public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Runtime.Hole
public import ProverAsm.Bus.X64.Coarsen.Exit
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Keccak.X64.HashManyIn
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure02
public import ProverAsm.Runtime.X64.CallRule
public import ProverAsm.Runtime.X64.ClaimEnds
public import ProverAsm.Runtime.X64.FailCall

/-!
# The closure that allocates the Merkle builder's flags (x86-64)

`call_once_force`'s closure in `OnceLock<Box<[AtomicBool]>>::initialize`, the `call_mut` of the vtable
`claimOnceVtableLabel` that `Once::call` calls, ingested as `ProverX64V3Clmul.Commit.MerkleProgressClosure02`.
Its data at RDI points to `c`, the `Option` of the initializer's captures: the pointer `nptr` to the flags'
count `n` and the `OnceLock`'s value slot `lock`. It takes the `Option` (`c`'s first word `0`), allocates
`n` clear bytes (`calloc(n, 1)` through the GOT) and writes the box (pointer, `n`) to `lock`.

- `b0`: three pushes, the loads through RDI, the store of `0`, the test of `nptr` (`b9`, `unwrap_failed`,
  on `0`);
- `b1`: the load of `n`, its sign (`b2`, `capacity_overflow`, when negative); `b3`: `n = 0` (`b7`, the
  dangling pointer `1`, which `0 < n` excludes);
- `b4`: `calloc(n, 1)`; `b5`: its result (`b6`, `handle_error`, on `0`);
- `b8`: the box written to `lock`, the pops, `ret`.

`closure_front` is its run up to the call of `calloc` (`AtCalloc`), and `closure_back` its run from right after
`calloc`, in any memory that holds its frame (`AtBack`), to its return (`BoxRet`). On the pool's machine `calloc` ends
a segment, so other claims move before `closure_back`.

`closure_run` is the whole run under any step relation that confines each step to what the closure reads
(`closureRd`) and writes (`closureWr`) and in which `calloc` meets its contract: `closure_spec` proves its
contract (`ClosureSpec`) from `calloc`'s (`CallocSpec`), `closure_specIn` its confined contract
(`ClosureSpecIn`), `calloc` one step within them (`LeafCallIn`). The direction flag is the entry's at each
block, its environment's (`Match.df`).
-/

namespace ProverAsm.Commit.X64.Once

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Runtime
open ProverAsm.Bus.X64.Coarsen (usize_leaf load_usize)
open ProverAsm.Bus.X64 (bytes_of_usizeAt gotAt_of_regions UsizeAt.of_eq)
open ProverX64V3Clmul.Commit.MerkleProgressClosure02

@[expose] public section

/-- The closure's stack above `calloc`'s: three pushes and `calloc`'s return slot. -/
def closureFrame : Nat := 32

/-- The closure's entry state, with the runtime at `σ` and `Sc` bytes of stack for `calloc`: the calling rule
; at RDI the pointer to `c`, the `Option` of the captures, which holds `nptr` (the flags' count `n > 0`)
and `lock` (the `OnceLock`'s 16-byte value slot, data memory). The data word, `c`'s 16 bytes, `n` and `lock`
are apart, off the stack, none of the runtime's and apart from its GOT slots. -/
def ClosurePre [Host] (rt : Runtime) (Sc : Nat) (σ : RtState) (c nptr lock : BitVec 64) (n : Nat)
    (m : MachineData) : Prop :=
  RtPre rt (Sc + closureFrame) σ m ∧ CallRule m ∧
    UsizeAt m.dmem (reg m .rdi) c.toNat ∧ UsizeAt m.dmem c nptr.toNat ∧ UsizeAt m.dmem (off c 8) lock.toNat ∧
    UsizeAt m.dmem nptr n ∧ 0 < n ∧ Mapped m.dmem lock 16 ∧
    Regions σ m (Sc + closureFrame) [(reg m .rdi, 8), (c, 16), (nptr, 8), (lock, 16)]

/-- The closure's return: the direction flag clear; the runtime from `σ` to `σ'`, given nothing, memory
changed only in its memory, the scratch stack, `c`'s first word and `lock`; a fresh live block of `n` clear
bytes at `p`, which `lock` holds with `n`; the hole left alone (`HoleKept`: its writes are to mapped bytes,
and `calloc`'s contract keeps the hole). -/
def ClosurePost [Host] (rt : Runtime) (Sc : Nat) (σ : RtState) (c lock : BitVec 64) (n : Nat)
    (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ σ' p, RtPost rt (Sc + closureFrame) σ σ' (fun q ↦ InRange c 8 q ∨ InRange lock 16 q) m m' ∧
    NoGift σ σ' m ∧ Handed (Sc + closureFrame) σ σ' (fun _ ↦ False) m m' p n ∧ σ'.live = (p, n) :: σ.live ∧
    (∀ g < n, m'.dmem.get? (p + BitVec.ofNat 64 g) = some 0) ∧
    UsizeAt m'.dmem lock p.toNat ∧ UsizeAt m'.dmem (off lock 8) n ∧ HoleKept m m'

/-- **The closure's contract.** -/
def ClosureSpec [Host] (rt : Runtime) (Sc : Nat) : Prop :=
  ∀ σ c nptr lock n, SpecOrStop (Kraken.label! claimOnceClosureLabel) (ClosurePre rt Sc σ c nptr lock n)
    (ClosurePost rt Sc σ c lock n)

/-- **What the closure writes**, entered at `m`: its stack and `calloc`'s (`Sc + closureFrame` bytes and the return
address), `c` and `lock`. `calloc`'s effects on the runtime's memory and on what is not data memory, the block it hands
out included, are the runtime's (`CallocIn`), not the closure's: `ClosurePost` states them. -/
def closureWr (Sc : Nat) (c lock : BitVec 64) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m (Sc + closureFrame) q ∨ InRange c 16 q ∨ InRange lock 16 q

/-- **What the closure reads**: what it writes, the data word at RDI, the count at `nptr` and `calloc`'s GOT
slot. -/
def closureRd [Host] (Sc : Nat) (c nptr lock : BitVec 64) (m : MachineData)
    (q : BitVec 64) : Prop :=
  closureWr Sc c lock m q ∨ InRange (reg m .rdi) 8 q ∨ InRange nptr 8 q ∨ InRange (gotAddr "calloc") 8 q

/-- **The call by which the closure can fail**, the closure at `k`: `calloc`. It answers 0, and the closure is then at `handle_error` with the
alignment in RDI. -/
def boxCalls [Host] (k : Nat) : List LibSite := [⟨"calloc", Host.addrOf (k + b5Offset), (· = 0), VecExit, fun _ _ ↦ True⟩]

/-- **The closure's contract, its accesses confined**: `ClosureSpec`, each step of the run reading only
`closureRd` and writing only `closureWr` of the entry state, `calloc` taken as one step within them
(`step0In`), as `Once::call`'s contract runs a closure (`OnceCallIn`). -/
def ClosureSpecIn [Host] (rt : Runtime) (Sc : Nat) : Prop :=
  ∀ σ c nptr lock n m, rt.pre σ → ClosurePre rt Sc σ c nptr lock n m →
    Eventually (step0In Host.exe rt (closureRd Sc c nptr lock m) (closureWr Sc c lock m))
      (fun st ↦ RetOf (ClosurePost rt Sc σ c lock n) m st ∨ AtStop st) ⟨m, Kraken.label! claimOnceClosureLabel⟩

/-- The state at entry: region 0 the frame (the pushes, `calloc`'s return slot, the return address), 1 the
data word at RDI, 2 `c`, 3 `n`, 4 `lock`, 5 `calloc`'s GOT slot, the closure writing neither 1, 3 nor 5; the
words the closure loads known. -/
def entryS : SState :=
  (((({ init [40, 8, 16, 8, 16, 8] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)] [] []
    [(.label "calloc@GOTPCREL", 5, 0)] with roRegions := [1, 3, 5] }).withKnownBytes 5 0 8
    (.label "calloc")).withKnownBytes 1 0 8
    (.ptr 2 0)).withKnownBytes 2 0 8 (.ptr 3 0)).withKnownBytes 2 8 8 (.ptr 4 0)

/-- The state at `calloc`'s return: region 0 the frame, RSP 8 into it, 1 `lock` in R14. -/
def backS : SState := init [40, 16] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

end

set_option Elab.async false

sym_part q0 := exec b0 entryS
sym_part q1 := exec b1 q0.out
sym_part q3 := exec b3 q1.out
sym_part q4 := exec b4 q3.out
sym_part q5 := exec b5 backS
sym_part q8 := exec b8 q5.out

sym_walk w2 := run code (jumpTable code) [] b2Offset stopS
sym_walk w6 := run code (jumpTable code) [] b6Offset stopS
sym_walk w9 := run code (jumpTable code) [] b9Offset stopS

public section

theorem q0_exit : q0.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.ptr 3 0) (.ptr 3 0)) (.lit 0)) label_6 := by
  decide +kernel
theorem q0_rsp : q0.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem q1_rsp : q1.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem q0_mem : q0.out.mem = [⟨2, 0, 8, .lit 0⟩, ⟨0, 8, 8, .reg .rax⟩, ⟨0, 16, 8, .reg .rbx⟩,
    ⟨0, 24, 8, .reg .r14⟩] := by decide +kernel
theorem q1_exit : q1.exit = .cond (.not (.msb .W64 (.bin .and .W64 (.load 3 0 8) (.load 3 0 8)))) label_2 := by
  decide +kernel
theorem q1_mem : q1.out.mem = q0.out.mem := by decide +kernel
theorem q3_exit : q3.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 3 0 8) (.load 3 0 8)) (.lit 0)) label_3 := by
  decide +kernel
theorem q4_exit : q4.exit = .call "calloc" := by decide +kernel
theorem q4_mem : q4.out.mem = ⟨0, 0, 8, .retAddr⟩ :: q0.out.mem := by decide +kernel
theorem q4_regs : q4.out.reg .rsp = some (.ptr 0 0) ∧ q4.out.reg .rdi = some (.load 3 0 8) ∧
    q4.out.reg .rsi = some (.lit 1) ∧ q4.out.reg .rbx = some (.load 3 0 8) ∧
    q4.out.reg .r14 = some (.ptr 4 0) := by decide +kernel
theorem q4_keeps : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], q4.out.reg r = some (.reg r) := by decide +kernel
theorem q5_rsp : q5.out.reg .rsp = some (.ptr 0 8) ∧ q5.out.mem = [] := by decide +kernel
theorem q5_exit : q5.exit = .cond (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)))
    label_5 := by decide +kernel
theorem q8_exit : q8.exit = .ret (.load 0 32 8) := by decide +kernel
theorem q8_mem : q8.out.mem = [⟨1, 8, 8, .reg .rbx⟩, ⟨1, 0, 8, .reg .rax⟩] := by decide +kernel
theorem q8_regs : q8.out.reg .rsp = some (.ptr 0 40) ∧ q8.out.reg .rbx = some (.load 0 16 8) ∧
    q8.out.reg .r14 = some (.load 0 24 8) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], q8.out.reg r = some (.reg r) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b3Offset := by decide +kernel
theorem label_3_eq : label_3Offset = b7Offset := by decide +kernel
theorem label_5_eq : label_5Offset = b8Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b9Offset := by decide +kernel

end

/-! ## The proof -/

public section

/-- `x & x = 0`, the test of a register against itself. -/
theorem test_eval [Host] (env : Env) (x : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = (x.eval env == 0) := by
  simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext]

/-- `x & x ≠ 0`. -/
theorem ntest_eval [Host] (env : Env) (x : Sym) :
    (SBool.not (.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0))).eval env = !(x.eval env == 0) := by
  simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext]

/-- The sign of `x & x` clear. -/
theorem nsign_eval [Host] (env : Env) (x : Sym) :
    (SBool.not (.msb .W64 (.bin .and .W64 x x))).eval env = !(x.eval env).msb := by
  simp [SBool.eval, Sym.eval, BinOp.apply, low, ext]

/-- A known word read from a `usize` in the entry memory. -/
theorem known_usize [Host] {env : Env} {r o : Nat} {v : Sym} {x : BitVec 64} (hv : v.eval env = x)
    (h : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 o) x.toNat) :
    ∀ i < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i)) = some (byteOf (v.eval env) i) := by
  intro i hi
  rw [← addr_add, bytes_of_usizeAt h i hi, hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable [Host] {k : Nat}
/-- **The closure at its call of `calloc`**, entered at `m`: `n` and `1` its arguments, the return to `b5`, RSP 32 below
`m`'s, `n` in RBX and `lock` in R14, the other callee-saved registers `m`'s. The frame holds `m`'s RBX and R14; memory
changed only there and in `c`'s first word. -/
structure AtCalloc (k : Nat) (c lock : BitVec 64) (n : Nat) (m : MachineData) (s : MachineState) : Prop where
  pc : s.pc = Kraken.label! "calloc"
  ret : retOf s.data = Host.addrOf (k + b5Offset)
  rsp : rspOf s.data = stackBelow m 32
  rdi : reg s.data .rdi = BitVec.ofNat 64 n
  rsi : reg s.data .rsi = 1#64
  rbx : reg s.data .rbx = BitVec.ofNat 64 n
  r14 : reg s.data .r14 = lock
  regs : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], s.data.regs.get64 r = m.regs.get64 r
  df : s.data.df = m.df
  kept : Kept m.dmem s.data.dmem
  same : SameOutside m.dmem s.data.dmem fun q ↦ InRange (stackBelow m 32) 32 q ∨ InRange c 8 q
  oldRbx : UsizeAt s.data.dmem (stackBelow m 32 + BitVec.ofNat 64 16) (reg m .rbx).toNat
  oldR14 : UsizeAt s.data.dmem (stackBelow m 32 + BitVec.ofNat 64 24) (reg m .r14).toNat

/-- **The closure right after `calloc`**, entered at `m`, in the memory there: what the rest of its code needs. Of
memory it asks only for the closure's own frame (`m`'s RBX and R14, and the return address) and that `lock` is
mapped. -/
structure AtBack (k : Nat) (lock : BitVec 64) (m : MachineData) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + b5Offset)
  rsp : rspOf s.data = stackBelow m 32 + 8#64
  r14 : reg s.data .r14 = lock
  regs : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], s.data.regs.get64 r = m.regs.get64 r
  oldRbx : UsizeAt s.data.dmem (stackBelow m 32 + BitVec.ofNat 64 16) (reg m .rbx).toNat
  oldR14 : UsizeAt s.data.dmem (stackBelow m 32 + BitVec.ofNat 64 24) (reg m .r14).toNat
  ret : ∀ j < 8, s.data.dmem.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j)
  frame : Mapped s.data.dmem (stackBelow m 32) 40
  slot : Mapped s.data.dmem lock 16

/-- **The closure's return**, entered at `m`, from the state `m5` right after `calloc`, which gave a block: the box
(`m5`'s RAX and RBX) written to `lock`, no other byte changed. -/
structure BoxRet (lock : BitVec 64) (m m5 : MachineData) (s : MachineState) : Prop where
  block : reg m5 .rax ≠ 0
  pc : s.pc = retOf m
  rsp : rspOf s.data = rspOf m + 8#64
  saved : ∀ r, calleeSaved r = true → s.data.regs.get64 r = m.regs.get64 r
  df : s.data.df = m5.df
  kept : Kept m5.dmem s.data.dmem
  same : SameOutside m5.dmem s.data.dmem (InRange lock 16)
  ptr : UsizeAt s.data.dmem lock (reg m5 .rax).toNat
  len : UsizeAt s.data.dmem (off lock 8) (reg m5 .rbx).toNat

/-- What the closure reads and writes after `calloc`: its frame, the return address included, and `lock`. -/
@[expose] def backSet (lock : BitVec 64) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (stackBelow m 32) 40 q ∨ InRange lock 16 q

/-- **The closure up to its call of `calloc`**, or a panic for no captures or a count from `2 ^ 63` on, under any step
relation `tr` that takes each step within `closureRd` and `closureWr` (`hlift`). -/
theorem closure_front (hp : Placed code k) {rt : Runtime} {Sc : Nat} {σ : RtState} {c nptr lock : BitVec 64}
    {n : Nat} {m : MachineData} (hpre : ClosurePre rt Sc σ c nptr lock n m)
    {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (closureRd Sc c nptr lock m) (closureWr Sc c lock m) Host.exe s P → Eventually tr P s) :
    Eventually tr (fun st ↦ AtCalloc k c lock n m st ∨ (AtStop st ∧ (nptr = 0 ∨ 2 ^ 63 ≤ n)))
      ⟨m, Kraken.label! claimOnceClosureLabel⟩ := by
  obtain ⟨hrt, -, hwd, hwc, hwl, hwn, hn0, hlm, hreg⟩ := hpre
  rw [show claimOnceClosureLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  set S := Sc + closureFrame with hSdef
  have hst := hrt.1
  have hS : S ≤ (rspOf m).toNat := hst.1
  have htop : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hcf : closureFrame = 32 := rfl
  have hS32 : 32 ≤ S := by omega
  set F0 := stackBelow m 32 with hF0def
  have hF0 : F0.toNat = (rspOf m).toNat - 32 := stackBelow_toNat (by omega)
  have hRS : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := toNat_sub_of_le hS
  -- the regions
  have hfil : ([(reg m .rdi, 8), (c, 16), (nptr, 8), (lock, 16)] : List (BitVec 64 × Nat)).filter
      (fun r ↦ 0 < r.2) = [(reg m .rdi, 8), (c, 16), (nptr, 8), (lock, 16)] := rfl
  obtain ⟨hgot, -⟩ := gotAt_of_regions (syms := ["calloc"]) hrt hreg (by decide)
  rw [hfil] at hgot
  have hgl : ("calloc" : Label) ∈ ["calloc"] := List.mem_singleton_self _
  obtain ⟨-, hgnw, hgs, hga⟩ := hgot.1 "calloc" hgl
  obtain ⟨hrs, hpw⟩ := hreg
  have hoff : ∀ r ∈ ([(reg m .rdi, 8), (c, 16), (nptr, 8), (lock, 16)] : List (BitVec 64 × Nat)),
      r.1.toNat + r.2 ≤ 2 ^ 64 ∧ (r.1.toNat + r.2 ≤ (rspOf m).toNat - S ∨ (rspOf m).toNat + 8 ≤ r.1.toNat) := by
    intro r hr
    obtain ⟨⟨hnw, hap⟩, -⟩ := hrs r hr
    unfold NoWrap at hnw; unfold Apart at hap; rw [hRS] at hap
    exact ⟨hnw, by omega⟩
  have musz : ∀ {a : BitVec 64} {v : Nat}, UsizeAt m.dmem a v → Mapped m.dmem a 8 := fun h i hi ↦ by
    rw [bytes_of_usizeAt h i hi]; rfl
  have hfm : Mapped m.dmem F0 40 := fun i hi ↦ by
    have := hst.2.2 (S - 32 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 32 + i) = F0 + BitVec.ofNat 64 i from
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_of_lt (by rw [hRS]; omega), hRS, toNat_add_of_lt (by rw [hF0]; omega), hF0]
        omega)] at this
  have hcm : Mapped m.dmem c 16 := fun i hi ↦ by
    rcases Nat.lt_or_ge i 8 with h | h
    · exact musz hwc i h
    · have := musz hwl (i - 8) (by omega)
      rwa [off, addr_add, show 8 + (i - 8) = i by omega] at this
  -- the environment at the entry
  let rest : List (BitVec 64 × Nat) :=
    [(reg m .rdi, 8), (c, 16), (nptr, 8), (lock, 16), (gotAddr "calloc", 8)]
  let env : Env := { Env.ofMachine m ((F0, 40) :: rest) (fun _ ↦ 0)
    (Host.addrOf (k + b4Offset + b4.length)).toBitVec with roRegions := [1, 3, 5] }
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hfm, ?_⟩, ⟨musz hwd, (hoff _ (by simp)).1⟩, ⟨hcm, (hoff _ (by simp)).1⟩,
      ⟨musz hwn, (hoff _ (by simp)).1⟩, ⟨hlm, (hoff _ (by simp)).1⟩, ⟨hgot.mapped hgl, hgnw⟩, trivial⟩ ?_
    · show F0.toNat + 40 ≤ 2 ^ 64; omega
    refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, ?_⟩
    · show F0.toNat + 40 ≤ e.1.toNat ∨ e.1.toNat + e.2 ≤ F0.toNat
      simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · have := (hoff (reg m .rdi, 8) (by simp)).2; dsimp only at this ⊢; omega
      · have := (hoff (c, 16) (by simp)).2; dsimp only at this ⊢; omega
      · have := (hoff (nptr, 8) (by simp)).2; dsimp only at this ⊢; omega
      · have := (hoff (lock, 16) (by simp)).2; dsimp only at this ⊢; omega
      · have := hgs; unfold Apart at this; rw [hRS] at this; dsimp only; omega
    · show List.Pairwise _ ([(reg m .rdi, 8), (c, 16), (nptr, 8), (lock, 16)] ++ [(gotAddr "calloc", 8)])
      refine List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      exact Or.symm (hga a ha)
  have hm : Match env entryS m := by
    have hb := match_ofMachine_ro (m := m) (regions := (F0, 40) :: rest) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + b4Offset + b4.length)).toBitVec) (ro := [1, 3, 5]) (sregions := [40, 8, 16, 8, 16, 8])
      (known := [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.label "calloc@GOTPCREL", 5, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨by
        show rspOf m = stackBelow m 32 + BitVec.ofInt 64 32
        rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 by decide, stackBelow, BitVec.sub_add_cancel],
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine (((hb.withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_
    · intro i hi
      show m.dmem.get? (gotAddr "calloc" + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (Kraken.label! "calloc").toBitVec i)
      rw [Nat.zero_add]
      exact hgot.byte hgl hi
    · exact known_usize (x := c) (by show c + BitVec.ofInt 64 0 = c; simp)
        (by show UsizeAt m.dmem (reg m .rdi + BitVec.ofNat 64 0) c.toNat; rw [BitVec.add_zero]; exact hwd)
    · exact known_usize (x := nptr) (by show nptr + BitVec.ofInt 64 0 = nptr; simp)
        (by show UsizeAt m.dmem (c + BitVec.ofNat 64 0) nptr.toNat; rw [BitVec.add_zero]; exact hwc)
    · exact known_usize (x := lock) (by show lock + BitVec.ofInt 64 0 = lock; simp) hwl
  -- the regions, within what the closure reads and writes
  have hscr : ∀ q, scratchRet m S q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 :=
    fun q ↦ scratchRet_iff hS htop
  have hfr : ∀ i < 40, closureWr Sc c lock m (F0 + BitVec.ofNat 64 i) := fun i hi ↦
    .inl ((hscr _).mpr (by rw [toNat_add_of_lt (by rw [hF0]; omega), hF0]; omega))
  have hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ i < n,
      closureWr Sc c lock m (b + BitVec.ofNat 64 i) := fun r b n hb hr i hi ↦ by
    match r, hb with
    | 0, hb => cases hb; exact hfr i hi
    | 1, _ => exact (hr (by show (1 : Nat) ∈ [1, 3, 5]; decide)).elim
    | 2, hb => cases hb; exact .inr (.inl (inRange_base_add hi))
    | 3, _ => exact (hr (by show (3 : Nat) ∈ [1, 3, 5]; decide)).elim
    | 4, hb => cases hb; exact .inr (.inr (inRange_base_add hi))
    | 5, _ => exact (hr (by show (5 : Nat) ∈ [1, 3, 5]; decide)).elim
    | _ + 6, hb => simp [env, rest] at hb
  have hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      closureRd Sc c nptr lock m (b + BitVec.ofNat 64 i) := fun r b n hb i hi ↦ by
    match r, hb with
    | 0, hb => cases hb; exact .inl (hfr i hi)
    | 1, hb => cases hb; exact .inr (.inl (inRange_base_add hi))
    | 2, hb => exact .inl (hWr 2 b n hb (by show (2 : Nat) ∉ [1, 3, 5]; decide) i hi)
    | 3, hb => cases hb; exact .inr (.inr (.inl (inRange_base_add hi)))
    | 4, hb => exact .inl (hWr 4 b n hb (by show (4 : Nat) ∉ [1, 3, 5]; decide) i hi)
    | 5, hb => cases hb; exact .inr (.inr (.inr (inRange_base_add hi)))
    | _ + 6, hb => simp [env, rest] at hb
  -- `b0`: the pushes, the loads, the test of `nptr`
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine (exec_thenAcc (R := fun st ↦ Match env q0.out st.data ∧
      PcOk env q0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 q0.run hwf.toWFRo
    (fun _ h ↦ by rw [q0_exit] at h; cases h) hm hRd hWr fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift
    fun st1 ⟨hm1, hpc1⟩ ↦ ?_
  rw [q0_exit] at hpc1
  simp only [PcOk, test_eval] at hpc1
  have hk01 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hrsp1 : rspOf st1.data = F0 + 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ q0_rsp]; rfl
  have hF8 : (F0 + 8#64).toNat = F0.toNat + 8 := toNat_add_of_lt (by omega)
  -- a stop call from RSP 8 into the frame
  have hF0own : ∀ i < 40, ¬σ.own (F0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq : (F0 + BitVec.ofNat 64 i).toNat = F0.toNat + i := toNat_add_of_lt (by omega)
    exact hrt.2.2.2.1 _ ((hscr _).mpr (by omega))
  have hstk : ∀ st : MachineState, rspOf st.data = F0 + 8#64 → KeptOff σ.own m.dmem st.data.dmem →
      8 ≤ (rspOf st.data).toNat ∧ Mapped st.data.dmem (rspOf st.data - 8#64) 8 := fun st hr hk ↦ by
    rw [hr, BitVec.add_sub_cancel]
    exact ⟨by rw [hF8]; omega, fun i hi ↦ hk _ (hF0own i (by omega)) (hfm i (by omega))⟩
  have hstop : ∀ {d d' : Nat} {lv : List Leaf}, run code (jumpTable code) [] d stopS = some lv →
      (∀ lf ∈ lv, ∃ l ∈ stopEntries, lf.stop = .call l d') → ∀ st : MachineState,
      st.pc = Host.addrOf (k + d) → rspOf st.data = F0 + 8#64 → KeptOff σ.own m.dmem st.data.dmem →
      nptr = 0 ∨ 2 ^ 63 ≤ n →
      Eventually tr (fun st ↦ AtCalloc k c lock n m st ∨ (AtStop st ∧ (nptr = 0 ∨ 2 ^ 63 ≤ n))) st :=
    fun hw hl st hpc hr hk hwhy ↦ by
      obtain ⟨h8, hmap⟩ := hstk st hr hk
      have hb : ∀ i < 8, closureWr Sc c lock m (rspOf st.data - 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
        rw [hr, BitVec.add_sub_cancel]; exact hfr i (by omega)
      exact ((stop_callAcc hp hw hl hpc h8 hmap (fun i hi ↦ .inl (hb i hi)) hb).of_lift hlift).monoR
        fun _ h ↦ .inr ⟨h, hwhy⟩
  have e3 : (Sym.ptr 3 0).eval env = nptr := by show nptr + BitVec.ofInt 64 0 = nptr; simp
  by_cases hz : nptr = 0
  · -- `unwrap_failed`
    have hpc : st1.pc = Host.addrOf (k + b9Offset) := by
      rw [hpc1, e3, hz]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hp.label label_6_at, label_6_eq]
    exact hstop w9 (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) st1 hpc hrsp1
        (Kept.off hk01) (.inl hz)
  have hpc1' : st1.pc = Host.addrOf (k + b1Offset) := by
    rw [hpc1, e3]; simp only [beq_iff_eq, hz, ↓reduceIte]; rw [Nat.add_assoc, b0_next]
  -- `b1`: `n` and its sign
  have en : (Sym.load 3 0 8).eval env = BitVec.ofNat 64 n :=
    load_usize (b := nptr) (n := 8) rfl
      (by show UsizeAt m.dmem (nptr + BitVec.ofNat 64 0) n; simpa using hwn)
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine (exec_atAcc (R := fun st ↦ Match env q1.out st.data ∧
      PcOk env q1.exit (Host.addrOf (k + b1Offset + b1.length)) st) hk1 q1.run hwf.toWFRo
    (fun _ h ↦ by rw [q1_exit] at h; cases h) hpc1' hm1 hRd hWr fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift
    fun st2 ⟨hm2, hpc2⟩ ↦ ?_
  rw [q1_exit] at hpc2
  simp only [PcOk, nsign_eval, en] at hpc2
  by_cases hneg : (BitVec.ofNat 64 n).msb = true
  · -- `capacity_overflow`
    have hpc : st2.pc = Host.addrOf (k + b2Offset) := by
      rw [hpc2]; simp only [hneg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [Nat.add_assoc, b1_next]
    have hrsp2 : rspOf st2.data = F0 + 8#64 := by
      show st2.data.regs.get64 .rsp = _
      rw [hm2.regs _ _ q1_rsp]; rfl
    exact hstop w2 (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) st2 hpc hrsp2
      (Kept.off (hm2.kept hwf)) (.inr (by
        rwa [BitVec.msb_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwn.1] at hneg))
  have hpc2' : st2.pc = Host.addrOf (k + b3Offset) := by
    rw [hpc2]; simp only [hneg, Bool.not_false, ↓reduceIte]; rw [hp.label label_2_at, label_2_eq]
  have hn64 : n < 2 ^ 64 := hwn.1
  have hnz : (BitVec.ofNat 64 n == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
    have h0 : BitVec.toNat (0 : BitVec 64) = 0 := rfl
    omega
  -- `b3`: `n ≠ 0`
  have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine (exec_atAcc (R := fun st ↦ Match env q3.out st.data ∧
      PcOk env q3.exit (Host.addrOf (k + b3Offset + b3.length)) st) hk3 q3.run hwf.toWFRo
    (fun _ h ↦ by rw [q3_exit] at h; cases h) hpc2' hm2 hRd hWr fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift
    fun st3 ⟨hm3, hpc3⟩ ↦ ?_
  rw [q3_exit] at hpc3
  simp only [PcOk, test_eval, en, hnz, Bool.false_eq_true, ↓reduceIte] at hpc3
  rw [Nat.add_assoc, b3_next] at hpc3
  -- `b4`: `calloc(n, 1)`
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine (exec_atAcc (R := fun st ↦ Match env q4.out st.data ∧
      PcOk env q4.exit (Host.addrOf (k + b4Offset + b4.length)) st) hk4 q4.run hwf.toWFRo
    (fun _ _ ↦ rfl) hpc3 hm3 hRd hWr fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift
    fun st4 ⟨hm4, hpc4⟩ ↦ ?_
  rw [q4_exit] at hpc4
  obtain ⟨hrsp4, hrdi4, hrsi4, hrbx4, hr144⟩ := q4_regs
  have hk04 : Kept m.dmem st4.data.dmem := hm4.kept hwf
  have ersp4 : rspOf st4.data = F0 := by
    show st4.data.regs.get64 .rsp = _
    rw [hm4.regs _ _ hrsp4]; exact BitVec.add_zero _
  have erdi4 : reg st4.data .rdi = BitVec.ofNat 64 n := by
    show st4.data.regs.get64 .rdi = _
    rw [hm4.regs _ _ hrdi4]; exact en
  have ersi4 : reg st4.data .rsi = 1#64 := by
    show st4.data.regs.get64 .rsi = _
    rw [hm4.regs _ _ hrsi4]; rfl
  have er144 : reg st4.data .r14 = lock := by
    show st4.data.regs.get64 .r14 = _
    rw [hm4.regs _ _ hr144]; show lock + BitVec.ofInt 64 0 = lock; simp
  -- what the blocks wrote: the frame and `c`'s first word
  have hso4 : SameOutside m.dmem st4.data.dmem (fun q ↦ InRange F0 32 q ∨ InRange c 8 q) := by
    intro q hq
    refine hm4.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q4_mem, q0_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl <;> cases hbs <;> simp only at h1 h2
    all_goals first
      | exact .inl ((inRange_num hF0 (by omega)).mpr (by omega))
      | exact .inr ((inRange_num rfl (by have := (hoff (c, 16) (by simp)).1; simp only at this; omega)).mpr
          (by omega))
  have hb0 : env.regions[0]? = some (F0, 40) := rfl
  refine .done _ (.inl ⟨hpc4.1, by rw [hpc4.2, Nat.add_assoc, b4_next], ersp4, erdi4, ersi4, ?_, er144, fun r hr ↦ ?_,
    hm4.df, hk04, hso4, ?_, ?_⟩)
  · show st4.data.regs.get64 .rbx = _
    rw [hm4.regs _ _ hrbx4]; exact en
  · rw [hm4.regs _ _ (q4_keeps r hr)]; rfl
  · exact usize_leaf hm4 hb0 (off := 16) (v := .reg .rbx) (by omega) (by rw [q4_mem, q0_mem]; decide)
  · exact usize_leaf hm4 hb0 (off := 24) (v := .reg .r14) (by omega) (by rw [q4_mem, q0_mem]; decide)

/-- `lock` does not wrap around and is off the closure's frame. -/
theorem lock_nums {rt : Runtime} {Sc : Nat} {σ : RtState} {c nptr lock : BitVec 64} {n : Nat} {m : MachineData}
    (hpre : ClosurePre rt Sc σ c nptr lock n m) : lock.toNat + 16 ≤ 2 ^ 64 ∧
      ((rspOf m).toNat + 8 ≤ lock.toNat ∨ lock.toNat + 16 ≤ (rspOf m).toNat - (Sc + closureFrame)) := by
  obtain ⟨hrt, -, -, -, -, -, -, -, hrs, -⟩ := hpre
  obtain ⟨⟨hnw, hap⟩, -⟩ := hrs (lock, 16) (by simp)
  have hS := hrt.1.1
  unfold NoWrap at hnw; unfold Apart at hap
  rw [show (rspOf m - BitVec.ofNat 64 (Sc + closureFrame)).toNat = (rspOf m).toNat - (Sc + closureFrame) from
    toNat_sub_of_le hrt.1.1] at hap
  simp only at hnw hap
  exact ⟨hnw, by omega⟩

/-- **`calloc`'s precondition at the call**, with the runtime at the closure's `σ`: its stack is in the closure's. -/
theorem AtCalloc.pre {rt : Runtime} {Sc : Nat} {σ : RtState} {c nptr lock : BitVec 64} {n : Nat} {m : MachineData}
    {s : MachineState} (h : AtCalloc k c lock n m s) (hpre : ClosurePre rt Sc σ c nptr lock n m) :
    RtPre rt Sc σ s.data ∧ (reg s.data .rdi).toNat * (reg s.data .rsi).toNat = n ∧ ProverAsm.Runtime.CallRule s.data ∧
      ∀ q, scratchRet s.data Sc q → scratchRet m (Sc + closureFrame) q := by
  obtain ⟨hrt, hdf, -, -, -, hwn, -, -, hrs, -⟩ := hpre
  have hcf : closureFrame = 32 := rfl
  have hS : Sc + closureFrame ≤ (rspOf m).toNat := hrt.1.1
  have htop : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hrt.1.2.1
  have hF0 : (stackBelow m 32).toNat = (rspOf m).toNat - 32 := stackBelow_toNat (by omega)
  have hInR : ∀ {a q : BitVec 64} {len : Nat}, InRange a len q → ∃ i < len, q = off a i := fun {a q len} h ↦
    ⟨(q - a).toNat, h, by
      show q = a + BitVec.ofNat 64 (q - a).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  refine ⟨RtPre.of_pushW (j := 32) hrt (by rw [h.rsp]; rfl) h.kept h.same (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_, ?_,
    ProverAsm.Runtime.CallRule.sub (n := 32) hdf (by rw [h.rsp]; rfl) (by decide) (h.df.trans hdf.df), fun q hq ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hInR hq; exact (hrs (c, 16) (by simp)).2.1 i (by omega)
  · exact (hrs (c, 16) (by simp)).2.2 l hl i hi (show InRange c 16 _ by unfold InRange at hq ⊢; omega)
  · rw [h.rdi, h.rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwn.1]; exact Nat.mul_one n
  · rw [scratchRet_iff (by rw [h.rsp, hF0]; omega) (by rw [h.rsp, hF0]; omega), h.rsp, hF0] at hq
    exact (scratchRet_iff hS htop).mpr (by omega)

/-- **`calloc` leaves the closure's frame and `lock` alone**: a byte of data memory at `m` that is none of the runtime's
and not on `calloc`'s stack is as at the call. -/
theorem calloc_same {rt : Runtime} {Sc : Nat} {σ σ' : RtState} {c nptr lock : BitVec 64} {n : Nat} {m d : MachineData}
    {s : MachineState} (h : AtCalloc k c lock n m s) (hpre : ClosurePre rt Sc σ c nptr lock n m)
    (hpost : RtPost rt Sc σ σ' (fun _ ↦ False) s.data d) {q : BitVec 64} (hq : (m.dmem.get? q).isSome = true)
    (ho : ¬σ.own q) (hs : ¬((rspOf m).toNat - 32 - Sc ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 32)) :
    d.dmem.get? q = s.data.dmem.get? q := by
  obtain ⟨hrt, -⟩ := hpre
  have hcf : closureFrame = 32 := rfl
  have hS : Sc + closureFrame ≤ (rspOf m).toNat := hrt.1.1
  have htop : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hrt.1.2.1
  have hF0 : (stackBelow m 32).toNat = (rspOf m).toNat - 32 := stackBelow_toNat (by omega)
  refine hpost.2.2.2.1 q fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact ho hx
  · rw [scratch_iff (by rw [h.rsp, hF0]; omega), h.rsp, hF0] at hx
    exact hs hx
  · exact hx
  · exact not_isNone_of_isSome (h.kept q hq) hx

/-- **After `calloc`** the closure is at `AtBack`. -/
theorem AtCalloc.back {rt : Runtime} {Sc : Nat} {σ σ' : RtState} {c nptr lock : BitVec 64} {n : Nat} {m : MachineData}
    {s s5 : MachineState} (h : AtCalloc k c lock n m s) (hpre : ClosurePre rt Sc σ c nptr lock n m)
    (hpc : s5.pc = Host.addrOf (k + b5Offset)) (hrsp : rspOf s5.data = rspOf s.data + 8#64)
    (hpost : RtPost rt Sc σ σ' (fun _ ↦ False) s.data s5.data) : AtBack k lock m s5 := by
  obtain ⟨hlN, hlA⟩ := lock_nums hpre
  have hsm := fun q ↦ calloc_same h hpre hpost (q := q)
  obtain ⟨hrt, -, -, -, -, -, -, hlm, hrs, -⟩ := hpre
  have hcf : closureFrame = 32 := rfl
  have hS : Sc + closureFrame ≤ (rspOf m).toNat := hrt.1.1
  have htop : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hrt.1.2.1
  have hF0 : (stackBelow m 32).toNat = (rspOf m).toNat - 32 := stackBelow_toNat (by omega)
  have hRS : (rspOf m - BitVec.ofNat 64 (Sc + closureFrame)).toNat = (rspOf m).toNat - (Sc + closureFrame) :=
    toNat_sub_of_le hS
  have hk : KeptOff σ.own m.dmem s5.data.dmem := (Kept.off h.kept).step hpost.keepOff fun _ h ↦ .inl h
  have hscr : ∀ q, scratchRet m (Sc + closureFrame) q ↔
      (rspOf m).toNat - (Sc + closureFrame) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q ↦ scratchRet_iff hS htop
  -- a byte of the frame, the return address included, but for `calloc`'s return slot
  have hF : ∀ i < 40, ((stackBelow m 32) + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 32 + i := fun i hi ↦ by
    rw [toNat_add_of_lt (by omega), hF0]
  have hown : ∀ i < 40, ¬σ.own (stackBelow m 32 + BitVec.ofNat 64 i) := fun i hi ↦
    hrt.2.2.2.1 _ ((hscr _).mpr (by rw [hF i hi]; omega))
  have hmap : ∀ i < 40, (m.dmem.get? (stackBelow m 32 + BitVec.ofNat 64 i)).isSome = true := fun i hi ↦ by
    have := hrt.1.2.2 (Sc + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 (Sc + closureFrame) + BitVec.ofNat 64 (Sc + i) =
        stackBelow m 32 + BitVec.ofNat 64 i from
      BitVec.eq_of_toNat_eq (by rw [toNat_add_of_lt (by rw [hRS]; omega), hRS, hF i hi]; omega)] at this
  have hsame : ∀ i < 40, s5.data.dmem.get? (stackBelow m 32 + BitVec.ofNat 64 i) =
      s.data.dmem.get? (stackBelow m 32 + BitVec.ofNat 64 i) := fun i hi ↦
    hsm _ (hmap i hi) (hown i hi) (by rw [hF i hi]; omega)
  have hra : ∀ j, rspOf m + BitVec.ofNat 64 j = stackBelow m 32 + BitVec.ofNat 64 (32 + j) := fun j ↦ by
    rw [← addr_add, stackBelow, BitVec.sub_add_cancel]
  refine ⟨hpc, by rw [hrsp, h.rsp], (hpost.1.1 .r14 rfl).trans h.r14, fun r hr ↦ (hpost.1.1 r ?_).trans (h.regs r hr),
    UsizeAt.of_eq h.oldRbx fun i hi ↦ ?_, UsizeAt.of_eq h.oldR14 fun i hi ↦ ?_, fun j hj ↦ ?_,
    fun i hi ↦ hk _ (hown i hi) (hmap i hi), fun i hi ↦ hk _ ((hrs (lock, 16) (by simp)).2.1 i hi) (hlm i hi)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl
  · rw [addr_add]; exact hsame _ (by omega)
  · rw [addr_add]; exact hsame _ (by omega)
  · rw [hra, hsame _ (by omega)]
    refine h.same _ fun hx ↦ ?_
    rcases hx with hx | hx
    · rw [inRange_num hF0 (by omega), hF _ (by omega)] at hx; omega
    · -- `c` is off the stack
      obtain ⟨⟨hnw, hap⟩, -⟩ := hrs (c, 16) (by simp)
      unfold NoWrap at hnw; unfold Apart at hap; rw [hRS] at hap
      simp only at hnw hap
      rw [inRange_num rfl (by omega), hF _ (by omega)] at hx
      omega

/-- The closure's call ends the process when it fails. -/
theorem boxCalls_exits : AllocExits (boxCalls k) := fun s hs st h _ ↦ by
  rw [List.mem_singleton.mp hs] at h
  exact FailStop.alloc h

/-- **The closure from right after `calloc`, in any memory** that holds its frame (`AtBack`): the box written to `lock`
and the return (`BoxRet`), or `handle_error` when `calloc` gave no block, a stop that names this call. It reads and
writes only its frame and `lock`. -/
theorem closure_back (hp : Placed code k) {lock : BitVec 64} {m : MachineData} (hst : StackOk m 32)
    (hlN : lock.toNat + 16 ≤ 2 ^ 64)
    (hlA : (rspOf m).toNat + 8 ≤ lock.toNat ∨ lock.toNat + 16 ≤ (rspOf m).toNat - 32) {s : MachineState}
    (h : AtBack k lock m s) (href : reg s.data .rax = 0 → Host.refuses) :
    Eventually (step1Acc (backSet lock m) (backSet lock m) Host.exe)
      (fun st ↦ BoxRet lock m s.data st ∨ (reg s.data .rax = 0 ∧ ClaimNull (boxCalls k) st)) s := by
  have hF0 : (stackBelow m 32).toNat = (rspOf m).toNat - 32 := stackBelow_toNat hst.1
  have h32 := hst.1
  have htop := hst.2.1
  have hx : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  let env2 := frameEnv m s.data 32 [(lock, 16)]
  have hwf2 : env2.WF := by
    refine Env.wf_of ⟨⟨h.frame, by show (stackBelow m 32).toNat + 40 ≤ 2 ^ 64; omega⟩,
      ⟨h.slot, show lock.toNat + 16 ≤ 2 ^ 64 from hlN⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    show (stackBelow m 32).toNat + 40 ≤ lock.toNat ∨ lock.toNat + 16 ≤ (stackBelow m 32).toNat
    omega
  have hA : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env2.regions[r]? = some (b, n) → ∀ i < n,
      backSet lock m (b + BitVec.ofNat 64 i) := fun r b n hb i hi ↦ by
    match r, hb with
    | 0, hb => cases hb; exact .inl (inRange_base_add hi)
    | 1, hb => cases hb; exact .inr (inRange_base_add hi)
    | _ + 2, hb => simp [env2] at hb
  have hm5 : Match env2 backS s.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf s.data = stackBelow m 32 + BitVec.ofInt 64 8
      rw [h.rsp, show BitVec.ofInt 64 8 = 8#64 by decide]
    · show reg s.data .r14 = lock + BitVec.ofInt 64 0
      rw [h.r14]; simp
  -- `b5`: the result tested
  have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine (eventually_reachesAcc (Q := fun st ↦ BoxRet lock m s.data st ∨ (reg s.data .rax = 0 ∧ FailStop st)) ?_).monoR
    fun st h' ↦ h'.1.imp_right fun h1 ↦ ⟨h1.1, _, List.mem_singleton_self _, s, h.pc, h1.1, h'.2, h1.2, h1.2.2.2⟩
  refine exec_atAcc hk5 q5.run hwf2.toWFRo (fun _ h ↦ by rw [q5_exit] at h; cases h) h.pc hm5 hA
    (fun r b n hb _ ↦ hA r b n hb) fun st6 hm6 hpc6 ↦ ?_
  rw [q5_exit] at hpc6
  simp only [PcOk, ntest_eval] at hpc6
  have hd6 : st6.data.dmem = s.data.dmem := hm6.dmem_eq hwf2 q5_rsp.2
  by_cases hp0 : reg s.data .rax = 0
  · -- `handle_error`
    have hpc : st6.pc = Host.addrOf (k + b6Offset) := by
      rw [hpc6]
      simp only [show (Sym.reg .rax).eval env2 = reg s.data .rax from rfl, hp0, beq_self_eq_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_assoc, b5_next]
    have hrsp6 : rspOf st6.data = stackBelow m 32 + 8#64 := by
      show st6.data.regs.get64 .rsp = _
      rw [hm6.regs _ _ q5_rsp.1]; rfl
    have hb : ∀ i < 8, backSet lock m (rspOf st6.data - 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [hrsp6, BitVec.add_sub_cancel]; exact .inl (inRange_base_add (by omega))
    refine (fail_callAcc hp w6 (c := 1) (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨rfl, by decide +kernel⟩) (by decide) hpc
      (by rw [hrsp6, show (stackBelow m 32 + 8#64).toNat = (stackBelow m 32).toNat + 8 from
        toNat_add_of_lt (by omega)]; omega) ?_ hb hb (href hp0)).monoR fun _ h ↦ .inr ⟨hp0, h⟩
    rw [hrsp6, BitVec.add_sub_cancel, hd6]
    exact fun i hi ↦ h.frame i (by omega)
  -- `b8`: the box written to `lock`, `ret`
  have hpc6' : st6.pc = Host.addrOf (k + b8Offset) := by
    have hc : (!((Sym.reg .rax).eval env2 == 0)) = true := by
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hp0
    rw [hpc6]; simp only [hc, ↓reduceIte]
    rw [hp.label label_5_at, label_5_eq]
  have hk8 : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atAcc hk8 q8.run hwf2.toWFRo (fun _ h ↦ by rw [q8_exit] at h; cases h) hpc6' hm6 hA
    (fun r b n hb _ ↦ hA r b n hb) fun st7 hm7 hpc7 ↦ .done _ (.inl ?_)
  rw [q8_exit] at hpc7
  simp only [PcOk] at hpc7
  obtain ⟨hrsp8, hrbx8, hr148, hkeep8⟩ := q8_regs
  refine ⟨hp0, ?_, ?_, fun r hr ↦ ?_, hm7.df, hm7.kept hwf2, fun q hq ↦ ?_, ?_, ?_⟩
  · rw [hpc7]
    exact load_ret (F := 32) (rest := [(lock, 16)]) hst h.ret
  · show st7.data.regs.get64 .rsp = _
    rw [hm7.regs _ _ hrsp8]
    exact frame_rsp (m := s.data) (rest := [(lock, 16)]) 32 8
  · have hkr : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], st7.data.regs.get64 r = m.regs.get64 r := fun r hr' ↦
      (hm7.regs _ _ (hkeep8 r hr')).trans (h.regs r hr')
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · rw [hm7.regs _ _ hrbx8]
      exact (load_usize (b := stackBelow m 32) (n := 40) rfl h.oldRbx).trans (hx _)
    · exact hkr _ (by simp)
    · exact hkr _ (by simp)
    · exact hkr _ (by simp)
    · rw [hm7.regs _ _ hr148]
      exact (load_usize (b := stackBelow m 32) (n := 40) rfl h.oldR14).trans (hx _)
    · exact hkr _ (by simp)
  · refine hm7.get?_mem0 hwf2 fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q8_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;> cases hbs <;> simp only at h1 h2 <;>
      exact (inRange_num rfl hlN).mpr (by omega)
  · have := usize_leaf hm7 (r := 1) (b := lock) (n := 16) (off := 0) (v := .reg .rax) rfl (by omega)
      (by rw [q8_mem]; decide)
    rwa [show lock + BitVec.ofNat 64 0 = lock from BitVec.add_zero lock] at this
  · exact usize_leaf hm7 (r := 1) (b := lock) (n := 16) (off := 8) (v := .reg .rbx) rfl (by omega)
      (by rw [q8_mem]; decide)

/-- **The closure's run**, under any step relation `tr` that takes each step within `closureRd` and
`closureWr` (`hlift`) and in which `calloc` of `n` bytes meets its contract when called within them (`hcal`), and fails
only if `Full` holds. The closure stops only then, a stop that names `calloc`'s call, or for no captures, or for a count
from `2 ^ 63` on. -/
theorem closure_run (hp : Placed code k) {Full : Prop} {rt : Runtime} {Sc : Nat} {σ : RtState} {c nptr lock : BitVec 64}
    {n : Nat} {m : MachineData} (hpre : ClosurePre rt Sc σ c nptr lock n m)
    {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (closureRd Sc c nptr lock m) (closureWr Sc c lock m) Host.exe s P → Eventually tr P s)
    (hcal : SpecR tr (Kraken.label! "calloc")
      (fun m' ↦ RtPre rt Sc σ m' ∧ (reg m' .rdi).toNat * (reg m' .rsi).toNat = n ∧ ProverAsm.Runtime.CallRule m' ∧
        ∀ q, scratchRet m' Sc q →
          closureRd Sc c nptr lock m q ∧ closureWr Sc c lock m q)
      (fun m m' ↦ CallocPost rt Sc σ m m' Host.refuses ∧ m'.df = false ∧ (reg m' .rax = 0 → Full))) :
    Eventually tr (fun st ↦ RetOf (ClosurePost rt Sc σ c lock n) m st ∨
        (AtStop st ∧ (nptr = 0 ∨ 2 ^ 63 ≤ n ∨ (Full ∧ ClaimNull (boxCalls k) st))))
      ⟨m, Kraken.label! claimOnceClosureLabel⟩ := by
  have hlA := lock_nums hpre
  refine (closure_front hp hpre hlift).thenR (fun _ _ h ↦ .single h) fun st4 hs4 ↦ ?_
  rcases hs4 with hc4 | hs4
  swap
  · exact .done _ (.inr ⟨hs4.1, hs4.2.imp_right .inl⟩)
  obtain ⟨hpre4, hnn, hdf4, hsr4⟩ := hc4.pre hpre
  refine call_thenR (env := Env.ofMachine m []) (l := "calloc") (next := Host.addrOf (k + b5Offset))
    ⟨hc4.pc, hc4.ret⟩ hcal ⟨hpre4, hnn, hdf4, fun q hq ↦ ?_⟩ fun st5 hpc5 hrsp5 ⟨hcp, hdf5, hfull⟩ ↦ ?_
  · have hw : closureWr Sc c lock m q := .inl (hsr4 q hq)
    exact ⟨.inl hw, hw⟩
  obtain ⟨σ', ⟨hpost, halloc, hhk45⟩, hzero⟩ := hcp
  simp only [hnn] at halloc hzero
  have hB := hc4.back hpre hpc5 hrsp5 hpost
  obtain ⟨hrt, -, -, hwc, hwl, hwn, -, hlm, hreg⟩ := hpre
  obtain ⟨hrs, -⟩ := hreg
  set S := Sc + closureFrame with hSdef
  have hst := hrt.1
  have hS : S ≤ (rspOf m).toNat := hst.1
  have htop : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hcf : closureFrame = 32 := rfl
  set F0 := stackBelow m 32 with hF0def
  have hF0 : F0.toNat = (rspOf m).toNat - 32 := stackBelow_toNat (by omega)
  have hRS : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := toNat_sub_of_le hS
  have hn64 : n < 2 ^ 64 := hwn.1
  have hscr : ∀ q, scratchRet m S q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 :=
    fun q ↦ scratchRet_iff hS htop
  have hst32 : StackOk m 32 := StackOk.mono hst (by omega)
  refine (closure_back hp hst32 hlA.1 (by omega) hB fun h0 ↦ halloc.elim (·.2.2) fun h ↦ absurd h0 h.1).thenR (fun s P h ↦ ?_) fun st7 hs7 ↦ ?_
  · have hT : ∀ q, backSet lock m q → closureWr Sc c lock m q := fun q hq ↦ hq.elim
      (fun hq ↦ .inl ((hscr q).mpr (by rw [inRange_num hF0 (by omega)] at hq; omega))) fun hq ↦ .inr (.inr hq)
    exact hlift s P (Kraken.Effects.AllAcc.mono (fun q hq ↦ .inl (hT q hq)) hT h)
  rcases hs7 with hr7 | hs7
  swap
  · exact .done _ (.inr ⟨(hs7.2.alloc boxCalls_exits).atStop, .inr (.inr ⟨hfull hs7.1, hs7.2⟩)⟩)
  refine .done _ (.inl ?_)
  have hk04 : Kept m.dmem st4.data.dmem := hc4.kept
  have hso4 : SameOutside m.dmem st4.data.dmem (fun q ↦ InRange F0 32 q ∨ InRange c 8 q) := hc4.same
  have hk57 : Kept st5.data.dmem st7.data.dmem := hr7.kept
  have hso57 : SameOutside st5.data.dmem st7.data.dmem (InRange lock 16) := hr7.same
  have hk05 : KeptOff σ.own m.dmem st5.data.dmem := (Kept.off hk04).step hpost.keepOff fun _ h ↦ .inl h
  have ersp4 : rspOf st4.data = F0 := hc4.rsp
  have musz : ∀ {a : BitVec 64} {v : Nat}, UsizeAt m.dmem a v → Mapped m.dmem a 8 := fun h i hi ↦ by
    rw [bytes_of_usizeAt h i hi]; rfl
  have hfm : Mapped m.dmem F0 40 := fun i hi ↦ by
    have := hst.2.2 (S - 32 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 32 + i) = F0 + BitVec.ofNat 64 i from
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_of_lt (by rw [hRS]; omega), hRS, toNat_add_of_lt (by rw [hF0]; omega), hF0]
        omega)] at this
  have hcm : Mapped m.dmem c 16 := fun i hi ↦ by
    rcases Nat.lt_or_ge i 8 with h | h
    · exact musz hwc i h
    · have := musz hwl (i - 8) (by omega)
      rwa [off, addr_add, show 8 + (i - 8) = i by omega] at this
  have hsmap : ∀ q, scratchRet m S q → (m.dmem.get? q).isSome = true := fun q hq ↦ by
    have := hst.2.2 (q.toNat - ((rspOf m).toNat - S)) (by rw [hscr] at hq; omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (q.toNat - ((rspOf m).toNat - S)) = q from
      BitVec.eq_of_toNat_eq (by rw [hscr] at hq; rw [toNat_add_of_lt (by rw [hRS]; omega), hRS]; omega)] at this
  have hsown : ∀ q, scratchRet m S q → ¬σ.own q := hrt.2.2.2.1
  have hInR : ∀ {a q : BitVec 64} {len : Nat}, InRange a len q → ∃ i < len, q = off a i := fun {a q len} h ↦
    ⟨(q - a).toNat, h, by
      show q = a + BitVec.ofNat 64 (q - a).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  have hcown : ∀ q, InRange c 8 q → ¬σ.own q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := hInR hq; exact (hrs (c, 16) (by simp)).2.1 i (by omega)
  have hlown : ∀ q, InRange lock 16 q → ¬σ.own q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := hInR hq; exact (hrs (lock, 16) (by simp)).2.1 i hi
  have hlmap : ∀ q, InRange lock 16 q → (m.dmem.get? q).isSome = true := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := hInR hq; exact hlm i hi
  have hFR : ∀ q, InRange F0 32 q ↔ F0.toNat ≤ q.toNat ∧ q.toNat < F0.toNat + 32 :=
    fun q ↦ inRange_num rfl (by omega)
  have hlgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InRange lock 16 (gotAddr l + BitVec.ofNat 64 i) :=
    (hrs (lock, 16) (by simp)).2.2
  have hsc4 : ∀ q, scratch st4.data Sc q → F0.toNat - Sc ≤ q.toNat ∧ q.toNat < F0.toNat := fun q hq ↦ by
    rw [scratch_iff (by rw [ersp4, hF0]; simp only [hSdef, closureFrame] at hS; omega), ersp4] at hq
    exact hq
  set pp := reg st5.data .rax with hpp
  have hp0 : pp ≠ 0 := hr7.block
  rcases halloc with ⟨h0, -⟩ | ⟨-, hhand, -, hlive⟩
  · exact absurd h0 hp0
  obtain ⟨-, hz5⟩ := hzero hp0
  -- the runtime's memory is what it was, or was not data memory
  have hown' : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone = true := fun q hq ↦ by
    rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact .inl h
    · exact .inr (isNone_of_kept hk04 h)
    · exact h.elim
  have hlown' : ∀ q, InRange lock 16 q → ¬σ'.own q := fun q hq ho ↦ by
    rcases hown' q ho with h | h
    · exact hlown q hq h
    · exact not_isNone_of_isSome (hlmap q hq) h
  refine ⟨hr7.pc, hr7.rsp, hr7.df.trans hdf5, σ', pp,
    ⟨⟨hr7.saved, (hk05.trans_kept hk57).mono fun _ ↦ .inl⟩, ?_, LiveApart.of_kept hpost.2.2.1 hk57, ?_, ?_, ?_,
      hpost.threads⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rt.inv_frame σ' _ _ hpost.2.1 fun q hq ↦ hso57 q fun hl ↦ hlown' q hl hq
  · -- memory: the runtime's, the scratch stack, `c`, `lock`, the unmapped
    intro q hq
    rw [hso57 q fun h ↦ hq (.inr (.inr (.inl (.inr h))))]
    refine (hpost.2.2.2.1 q fun h ↦ ?_).trans (hso4 q fun h ↦ ?_)
    · rcases h with h | h | h | h
      · exact hq (.inl h)
      · have := hsc4 q h
        exact hq (.inr (.inl ((scratch_iff hS).mpr (by omega))))
      · exact h.elim
      · exact hq (.inr (.inr (.inr (isNone_of_kept hk04 h))))
    · rcases h with h | h
      · rw [hFR] at h
        exact hq (.inr (.inl ((scratch_iff hS).mpr (by omega))))
      · exact hq (.inr (.inr (.inl (.inl h))))
  · exact fun q ho ↦ (hown' q ho).elim .inl fun h ↦ .inr (.inl h)
  · exact GotSlots.of_sameOutside hpost.got hso57 hlgot
  · exact hown'
  · -- the block, handed out
    obtain ⟨hmap, hnw, hall⟩ := hhand
    refine ⟨fun i hi ↦ hk57 _ (hmap i hi), hnw, fun i hi ↦ ?_⟩
    obtain ⟨h1, h2, -⟩ := hall i hi
    have h1' : σ.own (pp + BitVec.ofNat 64 i) ∨ (m.dmem.get? (pp + BitVec.ofNat 64 i)).isNone = true := by
      rcases h1 with h | h | h
      · exact .inl h
      · exact .inr (isNone_of_kept hk04 h)
      · exact h.elim
    refine ⟨h1'.elim .inl fun h ↦ .inr (.inl h), h2, fun hs ↦ ?_⟩
    rcases h1' with h | h
    · exact hsown _ hs h
    · exact not_isNone_of_isSome (hsmap _ hs) h
  · exact hlive
  · -- its bytes clear
    intro g hg
    obtain ⟨-, -, hall⟩ := hhand
    rw [hso57 _ fun hl ↦ ?_]
    · have := hz5 g (by simp only [List.length_replicate]; exact hg)
      simpa using this
    · rcases (hall g hg).1 with h | h | h
      · exact hlown _ hl h
      · exact not_isNone_of_isSome (hk04 _ (hlmap _ hl)) h
      · exact h
  · exact hr7.ptr
  · have hb : reg st5.data .rbx = BitVec.ofNat 64 n := (hpost.1.1 .rbx rfl).trans hc4.rbx
    have := hr7.len
    rw [hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
    exact this
  · -- the hole: the frame and `c`'s word, then `calloc`'s, then `lock`, all mapped bytes
    refine ((HoleKept.of_sameOutside hso4 fun q hq ↦ ?_).trans hhk45).trans
      (HoleKept.of_sameOutside hso57 fun q hq ↦ hk05 q (hlown q hq) (hlm.isSome_of_inRange hq))
    rcases hq with hq | hq
    · exact hfm.isSome_of_inRange (by unfold InRange at hq ⊢; omega)
    · exact hcm.isSome_of_inRange (by unfold InRange at hq ⊢; omega)
/-- **The closure meets its contract**, using `calloc`'s. -/
theorem closure_spec (hp : Placed code k) {rt : Runtime} {Sc : Nat} (hcal : CallocSpec rt Sc) :
    ClosureSpec rt Sc :=
  fun σ _ _ _ _ _ hpre ↦ (closure_run (Full := True) hp hpre (fun _ _ h ↦ Kraken.Effects.AllAcc.step1 h)
    fun m' ⟨h1, h2, h3, _⟩ ↦ (hcal σ m' ⟨h1, by rw [h2]; exact hpre.2.2.2.2.2.2.1, h3⟩).mono
      fun _ ⟨h4, h5, h6, h7⟩ ↦ ⟨h4, h5, h6, h7, fun _ ↦ trivial⟩).mono fun _ h ↦ h.imp_right And.left

/-- **The closure from the runtime state `σ`, for `n` flags, with its stops**: it stops only in `Stp`. -/
@[expose] def ClosureAt (rt : Runtime) (Sc : Nat) (σ : RtState) (n : Nat) (Stp : MachineState → Prop) : Prop :=
  ∀ c nptr lock m, nptr ≠ 0 → ClosurePre rt Sc σ c nptr lock n m →
    Eventually (step1 Host.exe) (fun st ↦ RetOf (ClosurePost rt Sc σ c lock n) m st ∨ (AtStop st ∧ Stp st))
      ⟨m, Kraken.label! claimOnceClosureLabel⟩

/-- `ClosureAt` from a `calloc` of `n` bytes that fails only if `Full` holds. The stop names this call. -/
theorem closure_at (hp : Placed code k) {Full : Prop} {rt : Runtime} {Sc : Nat} {σ : RtState} {n : Nat}
    (hn : n < 2 ^ 63) (hcal : Spec (Kraken.label! "calloc")
      (fun m ↦ RtPre rt Sc σ m ∧ (reg m .rdi).toNat * (reg m .rsi).toNat = n ∧ ProverAsm.Runtime.CallRule m)
      (fun m m' ↦ CallocPost rt Sc σ m m' Host.refuses ∧ m'.df = false ∧ (reg m' .rax = 0 → Full))) :
    ClosureAt rt Sc σ n fun st ↦ Full ∧ ClaimNull (boxCalls k) st :=
  fun _ _ _ _ hz hpre ↦ (closure_run hp hpre (fun _ _ h ↦ Kraken.Effects.AllAcc.step1 h)
    fun m' ⟨h1, h2, h3, _⟩ ↦ hcal m' ⟨h1, h2, h3⟩).mono fun _ h ↦
      h.imp_right fun ⟨h, hf⟩ ↦ ⟨h, (hf.resolve_left hz).resolve_left (by omega)⟩

/-- `ClosureAt` from `calloc`'s contract, which does not say when it fails: the stop names the call. -/
theorem closure_at_spec (hp : Placed code k) {rt : Runtime} {Sc : Nat} (hcal : CallocSpec rt Sc) {σ : RtState}
    {n : Nat} (hn : n < 2 ^ 63) (h0 : 0 < n) : ClosureAt rt Sc σ n (ClaimNull (boxCalls k)) :=
  fun c nptr lock m hz hpre ↦ (closure_at (Full := True) hp hn (fun m' ⟨h1, h2, h3⟩ ↦
    (hcal σ m' ⟨h1, by rw [h2]; exact h0, h3⟩).mono fun _ ⟨h4, h5, h6, h7⟩ ↦ ⟨h4, h5, h6, h7, fun _ ↦ trivial⟩)
      c nptr lock m hz hpre).mono fun _ h ↦ h.imp_right fun h ↦ ⟨h.1, h.2.2⟩

/-- **The closure meets its contract, its accesses confined**: `calloc`, called within them, one step. -/
theorem closure_specIn (hp : Placed code k) {rt : Runtime} {Sc : Nat} (hb : rt.budget ≤ Sc) : ClosureSpecIn rt Sc :=
  fun σ _ _ _ _ _ hσ hpre ↦ (closure_run (Full := True) hp hpre (fun _ _ h ↦ .single (.inl (step1Acc_iff.mp h)))
    fun _ ⟨h1, h2, h3, h4⟩ ↦ .step _ _ (.inr (.inr
      ⟨Sc, σ, ⟨hb, hσ⟩, rfl, h1, by rw [h2]; exact hpre.2.2.2.2.2.2.1, h3, h4, fun _ h ↦ h⟩))
      fun _ ⟨h5, h6, h7, h8⟩ ↦ .done _ ⟨h5, h6, h7, h8, fun _ ↦ trivial⟩).monoR fun _ h ↦ h.imp_right And.left

end

end ProverAsm.Commit.X64.Once
