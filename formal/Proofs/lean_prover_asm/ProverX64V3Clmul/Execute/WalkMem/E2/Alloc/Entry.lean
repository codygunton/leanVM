module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Model
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Chain
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.Exit
public import ProverX64V3Clmul.Execute.WalkMem.E2.Post
public import ProverX64V3Clmul.Execute.WalkMem.E1.Arith

/-!
# `walk::<Mem>`'s `Alloc*` hints (x86-64): the allocation's checks

`AllocAt`: at the allocation (`.LBB484_405`, 2450), the loop at `s` by a step from the handler's
entry (`PutSt`), R15 `ptr`, R13 `size`, RBP the `Mem`. The model's `allocate s.mem s.r ptr size`
is the hint's `runHint` (`hrun`).

- `entry_step`: the pointer cell `fp + ptr` past `MAX_CELLS` is `OutOfMemory` (the error exit),
  else on at 2469 with R14 the cell.
- `run_step`: from 2469, `next_free + size` past `MAX_CELLS` is `OutOfMemory`; else its stride
  not covered goes to `GPow::extend` (3023), and the strides covering it to 2484; `next_free`'s
  stride not covered (3034) is then impossible.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Alloc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (sLimb limb_match putS0_match)
open ProverAsm.Model.Execute (RHint Fault runHint allocate maxCells)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 s : LS} {L i n : Nat} {hp sp : BitVec 64} {h : RHint}
  {sid : Nat} {m0 : MachineData}

/-- **A fault from a state of the handler** (`PutSt`): `HintPost`'s error branch when `runHint`
fails. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.E2.PutSt.faultPost {rs : List Reg64}
    {m1 m : MachineData} (P : PutSt c true s0 L m0 rs m1 s m) {f : Fault}
    (hrun : runHint s0.mem s0.r h sid = .error f) {st : MachineState}
    {ft : Nat} (hP : FaultPost c k s L ft m st) (htf : ft = SegWalk.faultTag f := by rfl) :
    HintPost c k s0 L h sid m0 st :=
  hintPost_of_fault P.on0 P.on P.step P.keeps P.same.2.1 P.same.2.2.1 hrun hP htf

/-- **At the allocation** (2450): the loop at `s` by a step from the entry `m0`, R15 `ptr`, R13
`size`, RBP the `Mem`. -/
structure AllocAt (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (ptr size : Nat) (s : LS)
    (m : MachineData) : Prop where
  put : PutSt c true s0 L m0 [] m s m
  r15 : reg m .r15 = BitVec.ofNat 64 ptr
  r13 : reg m .r13 = BitVec.ofNat 64 size
  rbp : reg m .rbp = c.ma
  ptrLt : ptr < 2 ^ 32
  sizeLt : size < 2 ^ 32

/-- The iteration's locals at a state of the handler. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.E2.PutSt.iter {rs : List Reg64} {m1 m : MachineData}
    (P : PutSt c true s0 L m0 rs m1 s m) (H : HintPre c s0 L i n hp sp h sid m0) :
    IterLocals c s.r.pc s.r.steps s.r.fp m.dmem := by
  rw [P.same.1]; exact IterLocals.keep H.iter P.keeps

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
/-- A 64-bit sum of two small values. -/
theorem add_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) :
    (Sym.bin .add .W64 a b).eval env = BitVec.ofNat 64 (x + y) := by
  show BinOp.apply .add .W64 (a.eval env) (b.eval env) = _
  rw [ha, hb]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

omit [Host] in
/-- `jae`'s condition on two small values. -/
theorem geC_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (geC .W64 a b).eval env = !decide (x < y) := by
  show (!CmpOp.apply .ult .W64 (a.eval env) (b.eval env)) = _
  rw [ha, hb]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
    E1.toNat_ofNat_lt hx, E1.toNat_ofNat_lt hy]

omit [Host] in
/-- A 32-bit truncation of a small value. -/
theorem trunc_eval {a : Sym} {x : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (Sym.un .trunc .W32 a).eval env = BitVec.ofNat 64 x := by
  show UnOp.apply .trunc .W32 (a.eval env) = _
  rw [ha]
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, low, ext, Width.bits]
  omega

omit [Host] in
/-- A shift right by `6` of a small value. -/
theorem shr6_eval {a : Sym} {w : Width} (hw : w = .W32 ∨ w = .W64) {x : Nat}
    (ha : a.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (Sym.bin .shr w a (.lit 6)).eval env = BitVec.ofNat 64 (x / 64) := by
  show BinOp.apply .shr w (a.eval env) (BitVec.ofNat 64 6) = _
  rw [ha]
  apply BitVec.eq_of_toNat_eq
  rcases hw with rfl | rfl <;>
    simp [BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, Nat.shiftRight_eq_div_pow] <;>
    omega

end

/-! ## The pointer cell -/

/-- **The pointer cell** (2450): `fp + ptr` past `MAX_CELLS`, `OutOfMemory` and the error exit;
else on at 2469 with the loop as before, R14 the cell, R13 `size`, RBP the `Mem`. -/
theorem entry_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (H : HintPre c s0 L i n hp sp h sid m0) {ptr size : Nat} {st : MachineState}
    (A : AllocAt c s0 L m0 ptr size s st.data)
    (hrun : runHint s0.mem s0.r h sid = allocate s.mem s.r ptr size)
    (hpc : st.pc = Host.addrOf (k + 2450))
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 2469) →
      PutSt c true s0 L m0 [] st'.data s st'.data → reg st'.data .r13 = BitVec.ofNat 64 size →
      reg st'.data .rbp = c.ma → reg st'.data .r14 = BitVec.ofNat 64 (s.r.fp + ptr) →
      s.r.fp + ptr < maxCells → Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st') :
    Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st := by
  have P := A.put
  have hon := P.on
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sLimb st.data := limb_match hon A.rbp
  have hit := P.iter H
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt hon.held.fp; simpa using this
  have hcell : cellS.eval env = BitVec.ofNat 64 (s.r.fp + ptr) :=
    add_eval (E1.env_fp hit.2.2.2.2.1) (show env.regs .r15 = _ from A.r15)
  have hc := geC_eval (env := env) hcell (show (Sym.lit 268435456).eval env = _ from rfl)
    (by have := A.ptrLt; omega) (by decide)
  obtain ⟨h0mem, h0rsp, h1mem, h1rsp, h14, h13, hbp⟩ := t2450_leaves
  refine walk_then hpl t2450_eq hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- Past `MAX_CELLS`: `OutOfMemory`.
    have hc1' : (geC .W64 cellS (.lit 268435456)).eval env = true := hc1
    rw [hc] at hc1'
    have hge : ¬ s.r.fp + ptr < maxCells := by simpa [maxCells] using hc1'
    obtain ⟨P1, -⟩ := P.quiet hwf hm1 (rs' := []) (by simp [quietLeaf, keepsRegs, h0mem, h0rsp])
      (fun _ h ↦ absurd h List.not_mem_nil)
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf h0mem
    have hrunE : runHint s0.mem s0.r h sid = .error .outOfMemory := by
      rw [hrun, E1.allocate_eq]; simp [hge]
    refine (oom_exit hpl hE babyBlocksPos tOom tOom_leaf tOomR_eq tOomR_leaf P1.on hpc1 ?_).mono
      fun st2 h2 ↦ P1.faultPost hrunE h2
    show (c.env st1.data [] [] _).load 0 80 8 = _
    rw [E3.slot_load (o := 72) (by rw [hd1]; exact hit.2.2.2.2.2.1)]
    simp
  · -- Below: on at 2469.
    have hc1' : (geC .W64 cellS (.lit 268435456)).eval env = false := hc1
    rw [hc] at hc1'
    have hlt : s.r.fp + ptr < maxCells := by simpa [maxCells] using hc1'
    obtain ⟨P1, hk1⟩ := P.quiet hwf hm1 (rs' := [.r13])
      (by simp [quietLeaf, keepsRegs, h1mem, h1rsp, h13]) (fun _ h ↦ absurd h List.not_mem_nil)
    refine cont st1 hpc1 P1.rebase ((hk1 .r13 (by simp)).trans A.r13) ?_ ?_ hlt
    · exact (hm1.regs .rbp _ hbp).trans FieldLimbs.ptr2_eval
    · exact (hm1.regs .r14 _ h14).trans hcell

#guard_axioms entry_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Alloc
