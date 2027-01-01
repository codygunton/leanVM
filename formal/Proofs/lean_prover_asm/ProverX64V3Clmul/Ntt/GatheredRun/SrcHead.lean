module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcGather
public import ProverX64V3Clmul.Ntt.GatheredRun.LoopHead
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.LoopWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in the window: to its loop over tasks, and through the jump table

- `win_head`: from directive 87 (`Sized`) to the head of the claim's first task (`AtTaskW`, 166).
- `task_jump`: from the head of a task to 461 for a source in place, 459 for a row-major message, 178 for replicas. The code
  jumps through the table `.LJTI627_0` on
  the source's tag.

The loop writes the current task at offset 64 of the frame, where the prologue put the claim's start. So `WLoop` has the
frame's words after the borrow but this one (`keptWords`), and the word at 64 on its own.

**The premises** are `WinOk`: a row has a word, and a window with the stream byte is on 64-byte lines, in rows of whole
lines. A window with the stream byte has the two alignment words 0. The code reads them only then.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverAsm.Contract.Commit.TransformJobs (gpassWords)

set_option Elab.async false

@[expose] public section

/-- **A window as the closure reads it.** -/
structure WinOk {κ : SrcKind} (y : GJob κ) : Prop where
  pos : 0 < y.gp.numNtts
  eight : y.stream = true → y.gp.numNtts % 8 = 0
  align : y.stream = true → y.w.toNat % 64 = 0

/-- The words of a group in the window: `2 ^ g` rows. -/
def GJob.winGroup {κ : SrcKind} (y : GJob κ) : Nat := 2 ^ y.gp.g * y.gp.numNtts

/-- The stage's words, for a source in the window. -/
def GJob.stageLen {κ : SrcKind} (y : GJob κ) : Nat :=
  match κ with
  | .copy _ => y.winGroup
  | _ => 0

/-- The scratch's words, for a source in the window. -/
def GJob.scrLen {κ : SrcKind} (y : GJob κ) : Nat :=
  match κ with
  | .copy _ => if decide (1 < y.gp.held / y.gp.B) then y.winGroup else 0
  | _ => y.winGroup

/-- The frame's words after the borrow but the claim's start, by offset. -/
def keptWords {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64) : List (Nat × BitVec 64) :=
  [(32, y.pass), (152, cell), (168, y.ntt), (200, y.basep), (216, reg m0 .rdx), (224, y.win), (464, reg m0 .rbx),
    (472, reg m0 .r12), (480, reg m0 .r13), (488, reg m0 .r14), (496, reg m0 .r15), (504, reg m0 .rbp)]

/-- **The frame's words in the loop over tasks**, by offset, that no task changes: the stage's address and length, the
scratch's, the address of the pass's source record, both lengths in lines, and the words after the borrow. -/
def winWords {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat) :
    List (Nat × BitVec 64) :=
  (56, line.1) :: (72, line.1 + BitVec.ofNat 64 (8 * y.stageLen)) :: (80, BitVec.ofNat 64 y.stageLen) ::
    (104, BitVec.ofNat 64 y.scrLen) :: (176, y.pass + 8#64) :: (184, BitVec.ofNat 64 (y.scrLen / 8)) ::
    (248, BitVec.ofNat 64 (y.stageLen / 8)) :: keptWords y m0 cell

/-- **The frame in the loop over tasks**, at task `t`: its words, the stream byte, the alignment words of a window that
streams, the closure's return address. -/
structure WLoop {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat) (t : Nat)
    (d : DataMem) : Prop where
  words : ∀ w ∈ winWords y m0 cell line, WordAt d (fr m0 w.1) 8 w.2.toNat
  task : WordAt d (fr m0 64) 8 t
  strm : d.get? (fr m0 23) = some (if y.stream then 1 else 0)
  scrAl : y.stream = true → WordAt d (fr m0 192) 8 0
  stageAl : y.stream = true → WordAt d (fr m0 256) 8 0
  ret : ∀ j < 8, d.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)

/-- **At the head of task `t`** (166), with `v12` in R12. -/
structure AtTaskW [Host] (k : Nat) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len t : Nat) (v12 : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 166)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  r15 : reg st.data .r15 = y.pass
  r12 : reg st.data .r12 = v12
  loop : WLoop y m0 cell line t st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len

/-- The directive to which the jump on the source's tag goes: 461 for a source in place, 459 for a row-major message, 178
for replicas. -/
def GJob.armDir {κ : SrcKind} (_y : GJob κ) : Nat :=
  match κ with
  | .inPlace => 461
  | .rows => 459
  | _ => 178

/-- **After the jump on the source's tag**, from the state `st` at the head of the task: memory is `st`'s. -/
structure AtSource [Host] (k : Nat) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (st s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + y.armDir)
  rsp : rspOf s.data = fr m0 8
  df : s.data.df = false
  r15 : reg s.data .r15 = y.pass
  r12 : reg s.data .r12 = reg st.data .r12
  rax : reg s.data .rax = y.basep
  rcx : reg s.data .rcx = BitVec.ofNat 64 y.gp.numNtts
  r10 : reg s.data .r10 = BitVec.ofNat 64 y.gp.firstRow
  rdi : reg s.data .rdi = BitVec.ofNat 64 (y.gp.firstBlock * y.gp.B)
  mem : ∀ q, s.data.dmem.get? q = st.data.dmem.get? q

/-- **The regions that a task's head reads**: they do not wrap, and are off the claim's stack. -/
structure WinReads [Kraken.Labels] {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (N : Nat) (d : DataMem)
    (Rd : BitVec 64 → Prop) : Prop where
  pass : Mapped d y.pass 193 ∧ NoWrap y.pass 193
  recd : Mapped d y.win 40 ∧ NoWrap y.win 40
  base : Mapped d y.basep 8 ∧ NoWrap y.basep 8
  table : Mapped d (addrOf srcTable) 16 ∧ SrcTableAt d
  off : ∀ q, (InRange y.pass 193 q ∨ InRange y.win 40 q ∨ InRange y.basep 8 q ∨ InRange (addrOf srcTable) 16 q) →
    ¬ scratchRet m0 N q ∧ Rd q

/-- The environment of a task's head. -/
def envTW [Kraken.Labels] {κ : SrcKind} (y : GJob κ) (m0 d : MachineData) : Env :=
  { Env.ofMachine d [(fr m0 0, 520), (y.pass, 193), (y.win, 40), (y.basep, 8), (addrOf srcTable, 16)] with
    roRegions := [1, 2, 3, 4] }

end

public section

variable {κ : SrcKind} {y : GJob κ}

/-! ## The numbers -/

/-- The need is the stage and the scratch. -/
theorem GJob.need_parts (hκ : κ ≠ .lanes) : y.need = y.stageLen + y.scrLen := by
  cases κ with
  | lanes => exact absurd rfl hκ
  | copy _ => rfl
  | replicas =>
    show srcNeed y.gp false = 0 + 2 ^ y.gp.g * y.gp.numNtts
    unfold srcNeed
    simp

/-- In rows of whole lines the stage and the scratch are whole lines. -/
theorem GJob.parts_mod (h : y.gp.numNtts % 8 = 0) : y.stageLen % 8 = 0 ∧ y.scrLen % 8 = 0 := by
  have e : y.winGroup % 8 = 0 := by
    unfold GJob.winGroup
    rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]
  cases κ with
  | lanes => exact ⟨rfl, e⟩
  | copy _ =>
    refine ⟨e, ?_⟩
    show (if decide (1 < y.gp.held / y.gp.B) then y.winGroup else 0) % 8 = 0
    split
    · exact e
    · rfl
  | replicas => exact ⟨rfl, e⟩

/-- **The pass's words that the closure reads on the way to its loop over tasks.** -/
theorem GJob.Inv.whead [Kraken.Labels] {d : DataMem} (h : y.Inv d) (hκ : κ ≠ .lanes) :
    WordAt d (y.pass + BitVec.ofNat 64 160) 8 y.stageLen ∧ WordAt d (y.pass + BitVec.ofNat 64 32) 8 0 ∧
      d.get? (y.pass + BitVec.ofNat 64 192) = some (if y.stream then 1 else 0) := by
  obtain ⟨⟨-, -, -, -, -, hw, hs, -⟩, -⟩ := h
  have w : ∀ (i o v : Nat), (gpassWords y.gp y.src y.stream)[i]? = some (o, v) →
      WordAt d (y.pass + BitVec.ofNat 64 o) 8 v := fun i o v hi =>
    ProverAsm.Bus.X64.wordAt_of_usizeAt (hw (o, v) (List.mem_of_getElem? hi))
  have e := hs 0 (by simp)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
  rcases κ with _ | (_ | _) | _
  · exact absurd rfl hκ
  · exact ⟨w 14 160 _ rfl, w 18 32 _ rfl, e⟩
  · exact ⟨w 14 160 _ rfl, w 18 32 _ rfl, e⟩
  · exact ⟨w 14 160 _ rfl, w 18 32 _ rfl, e⟩

/-- **The words that a task's head reads**: the first block and a block's rows in the pass, the window's row width and
its first row in the window's record. -/
theorem GJob.Inv.wtask [Kraken.Labels] {d : DataMem} (h : y.Inv d) :
    WordAt d (y.pass + BitVec.ofNat 64 104) 8 y.gp.firstBlock ∧ WordAt d (y.pass + BitVec.ofNat 64 128) 8 y.gp.B ∧
      WordAt d (y.pass + BitVec.ofNat 64 0) 8 y.src.tag ∧ WordAt d (y.win + BitVec.ofNat 64 16) 8 y.gp.numNtts ∧
      WordAt d (y.win + BitVec.ofNat 64 24) 8 y.gp.firstRow := by
  obtain ⟨⟨-, -, -, -, -, hw, -, -, -, w3, w4, -⟩, -⟩ := h
  have w : ∀ (i o v : Nat), (gpassWords y.gp y.src y.stream)[i]? = some (o, v) →
      WordAt d (y.pass + BitVec.ofNat 64 o) 8 v := fun i o v hi =>
    ProverAsm.Bus.X64.wordAt_of_usizeAt (hw (o, v) (List.mem_of_getElem? hi))
  exact ⟨w 7 104 _ rfl, w 10 128 _ rfl, w 0 0 _ rfl, ProverAsm.Bus.X64.wordAt_of_usizeAt w3,
    ProverAsm.Bus.X64.wordAt_of_usizeAt w4⟩

/-- **The alignment word is 0** for a length that is a multiple of 8 and an address that is one of 64. -/
theorem alignS_eight [Kraken.Labels] {env : Env} {len addr : Sym} (hl : (len.eval env).toNat % 8 = 0)
    (ha : (addr.eval env).toNat % 64 = 0) : (alignS len addr).eval env = 0#64 := by
  show BinOp.apply .or .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (len.eval env)) (BitVec.ofNat 64 7))
    (BinOp.apply .and .W32 (addr.eval env) (BitVec.ofNat 64 56)) = _
  have e : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (len.eval env)) (BitVec.ofNat 64 7) = 0#64 :=
    BitVec.eq_of_toNat_eq ((and7_apply _).trans hl)
  rw [e, and_low_zero (by decide) ha]
  decide

/-- The labels of the arms, by the source's tag. -/
theorem src_arm (hκ : κ ≠ .lanes) : y.src.tag < 4 ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[y.armDir]? = some (.label (srcArm y.src.tag)) := by
  rcases κ with _ | (_ | _) | _
  · exact absurd rfl hκ
  · refine ⟨show 1 < 4 by decide, ?_⟩
    show ProverX64V3Clmul.Ntt.RunClosure0.code[461]? = some (.label ".LRunClosure0_56")
    decide +kernel
  · refine ⟨show 2 < 4 by decide, ?_⟩
    show ProverX64V3Clmul.Ntt.RunClosure0.code[459]? = some (.label ".LRunClosure0_55")
    decide +kernel
  · refine ⟨show 0 < 4 by decide, ?_⟩
    show ProverX64V3Clmul.Ntt.RunClosure0.code[178]? = some (.label ".LRunClosure0_20")
    decide +kernel

/-! ## The runs -/

section
variable [Host] {k N : Nat} {m0 : MachineData} {cell : BitVec 64} {line : BitVec 64 × Nat} {len : Nat}
  {Rd Wr : BitVec 64 → Prop} {st : MachineState}

/-- **From 87 to the head of the first task**, for a claim that is not empty. -/
theorem win_head (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hκ : κ ≠ .lanes) (hO : WinOk y)
    (hg : y.need ≤ 2 ^ 58) (h0 : StackOk m0 N) (hN : 512 ≤ N)
    (hst : ∀ q, scratchRet m0 N q → (st.data.dmem.get? q).isSome)
    (hap : ∀ q, InRange cell scratchCellBytes q → ¬ scratchRet m0 N q) (hI : y.Inv st.data.dmem)
    (hpm : Mapped st.data.dmem y.pass 193) (hpn : NoWrap y.pass 193)
    (hpo : ∀ q, InRange y.pass 193 q → ¬ scratchRet m0 N q ∧ ¬ InRange cell scratchCellBytes q)
    (hc : (reg m0 .rsi).toNat < (reg m0 .rdx).toNat) (A : Sized k y m0 cell line len st)
    (hRd : ∀ q, scratchRet m0 N q ∨ InRange cell scratchCellBytes q ∨ InRange y.pass 193 q → Rd q)
    (hWr : ∀ q, scratchRet m0 N q → Wr q) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (scratchRet m0 N) ∧
      AtTaskW k y m0 cell line len (reg m0 .rsi).toNat y.ntt s) st := by
  obtain ⟨S0, S1, S2, S3, S4, hw, hs3, hstr, hr3⟩ := wWin_run
  have hsplit := GJob.need_parts (y := y) hκ
  have hal : line.1.toNat % 64 = 0 := A.scr.2.2.2.2.2.1
  have hlnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := A.scr.2.2.2.2.2.2.1
  have hle : len ≤ line.2 := A.scr.2.2.2.1.2
  have hen := A.enough
  have hcm := A.scr.2.2.2.2.2.2.2.2.1
  have hcn := A.scr.2.2.2.2.2.2.2.2.2
  obtain ⟨i1, i3, i4⟩ := hI.whead hκ
  have hwf : (envH m0 cell y.pass st.data).WFRo :=
    wf3 ⟨fun i hi => hst _ (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)), frame_nw h0 hN⟩ ⟨hcm, hcn⟩ ⟨hpm, hpn⟩
      (frame_apart h0 hN (by decide) hap) (frame_apart h0 hN (by decide) fun q hq => (hpo q hq).1)
      (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin =>
        (hpo _ (ProverAsm.Runtime.inRange_ofLt hi)).2 hin)
  have hb0 : (envH m0 cell y.pass st.data).regions[0]? = some (fr m0 0, 520) := rfl
  -- the words that the code reads
  have word : ∀ w ∈ bodyWords y m0 cell, (envH m0 cell y.pass st.data).load 0 w.1 8 = w.2 := fun w hw => by
    have e : (envH m0 cell y.pass st.data).load 0 w.1 8 = BitVec.ofNat 64 w.2.toNat :=
      ProverX64V3Clmul.Trace.eval_load (by
        show WordAt st.data.dmem (fr m0 0 + BitVec.ofNat 64 w.1) 8 w.2.toNat
        rw [fr_add, Nat.zero_add]
        exact A.frame.words w hw)
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  have e160 : stageS.eval (envH m0 cell y.pass st.data) = BitVec.ofNat 64 y.stageLen :=
    ProverX64V3Clmul.Trace.eval_load i1
  have eptr : ptrS.eval (envH m0 cell y.pass st.data) = line.1 := by
    have e : ptrS.eval (envH m0 cell y.pass st.data) = BitVec.ofNat 64 line.1.toNat :=
      ProverX64V3Clmul.Trace.eval_load A.scr.2.2.1
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  have ersi : (envH m0 cell y.pass st.data).regs .rsi = BitVec.ofNat 64 y.need := A.rsi
  have erbx : (envH m0 cell y.pass st.data).regs .rbx = BitVec.ofNat 64 (8 * len) := A.rbx
  have erest : restS.eval (envH m0 cell y.pass st.data) = BitVec.ofNat 64 y.scrLen := by
    show BinOp.apply .sub .W64 ((envH m0 cell y.pass st.data).regs .rsi)
      (stageS.eval (envH m0 cell y.pass st.data)) = _
    rw [ersi, e160]
    simp only [BinOp.apply, low_W64, ext_W64]
    change BitVec.ofNat 64 y.need - BitVec.ofNat 64 y.stageLen = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have escr : scrS.eval (envH m0 cell y.pass st.data) = line.1 + BitVec.ofNat 64 (8 * y.stageLen) := by
    show BinOp.apply .add .W64 (ptrS.eval (envH m0 cell y.pass st.data))
      (BinOp.apply .mul .W64 (stageS.eval (envH m0 cell y.pass st.data)) (BitVec.ofNat 64 8)) = _
    rw [ProverX64V3Clmul.Trace.add_apply, eptr, e160]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  -- the alignment of a window that streams
  have al : y.stream = true → (stageS.eval (envH m0 cell y.pass st.data)).toNat % 8 = 0 ∧
      (restS.eval (envH m0 cell y.pass st.data)).toNat % 8 = 0 ∧
      (ptrS.eval (envH m0 cell y.pass st.data)).toNat % 64 = 0 ∧
      (scrS.eval (envH m0 cell y.pass st.data)).toNat % 64 = 0 := fun hy => by
    obtain ⟨m1, m2⟩ := GJob.parts_mod (y := y) (hO.eight hy)
    rw [e160, erest, eptr, escr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hm0 : Match (envH m0 cell y.pass st.data) sH st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
      rw [show reg st.data .rsp = _ from A.rsp]
      exact (fr_add m0 0 8).symm
    · show reg st.data .r15 = y.pass + BitVec.ofInt 64 0
      rw [A.r15, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show (envH m0 cell y.pass st.data).load 0 152 8 = cell + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact word (152, cell) (by simp [bodyWords])
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    (fun r b n hb i hi => ?_) (fun r b n hb hr i hi => ?_) A.pc hm0 ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rcases r with _ | _ | _ | r
    · cases hb
      exact hRd _ (.inl (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)))
    · cases hb
      exact hRd _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi)))
    · cases hb
      exact hRd _ (.inr (.inr (ProverAsm.Runtime.inRange_ofLt hi)))
    · simp [envH, Env.ofMachine] at hb
  · rcases r with _ | _ | _ | r
    · cases hb
      exact hWr _ (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi))
    · exact absurd List.mem_cons_self hr
    · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
    · simp [envH, Env.ofMachine] at hb
  · -- the lines hold the need
    rintro s ⟨-, hcs, -⟩
    exfalso
    have h : ((!((low .W64 ((envH m0 cell y.pass st.data).regs .rsi)).ult
        (low .W64 ((envH m0 cell y.pass st.data).regs .rbx)))) &&
      (!(low .W64 ((envH m0 cell y.pass st.data).regs .rsi) ==
        low .W64 ((envH m0 cell y.pass st.data).regs .rbx)))) = true := hcs.1
    rw [low_W64, low_W64, ersi, erbx, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    have h1 : ¬ (BitVec.ofNat 64 y.need).toNat < (BitVec.ofNat 64 (8 * len)).toNat := of_decide_eq_false h.1
    refine h.2 (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1 ⊢
    omega
  · -- the need holds the stage
    rintro s ⟨-, hcs, -⟩
    exfalso
    have h : (low .W64 ((envH m0 cell y.pass st.data).regs .rsi)).ult
      (low .W64 (stageS.eval (envH m0 cell y.pass st.data))) = true := hcs.1
    rw [low_W64, low_W64, ersi, e160] at h
    have h1 : (BitVec.ofNat 64 y.need).toNat < (BitVec.ofNat 64 y.stageLen).toNat := of_decide_eq_true h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
    omega
  · -- the claim is not empty
    rintro s ⟨-, hcs, -⟩
    exfalso
    have h : (!((low .W64 ((envH m0 cell y.pass st.data).load 0 64 8)).ult
      (low .W64 ((envH m0 cell y.pass st.data).load 0 216 8)))) = true := hcs.1
    have e1 : (envH m0 cell y.pass st.data).load 0 64 8 = reg m0 .rsi :=
      word (64, reg m0 .rsi) (by simp [bodyWords, proWords])
    have e2 : (envH m0 cell y.pass st.data).load 0 216 8 = reg m0 .rdx :=
      word (216, reg m0 .rdx) (by simp [bodyWords, proWords])
    rw [low_W64, low_W64, e1, e2, Bool.not_eq_true'] at h
    exact of_decide_eq_false h hc
  · -- the head of the first task
    rintro s ⟨hm, -, hpc⟩
    have hm : Match (envH m0 cell y.pass st.data) S3 s.data := hm
    obtain ⟨gs, gw, gm⟩ := slots_get hs3
    simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr3
    obtain ⟨r1, r2, r3⟩ := hr3
    have hsame : SameOutside st.data.dmem s.data.dmem (scratchRet m0 N) := fun q hq => by
      refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr b sz hb hin => hq ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb0] at hb
      cases hb
      exact frame_in h0 hN hin
    have hkept : Kept st.data.dmem s.data.dmem := hm.kept_ro hwf
    -- a word that the code wrote
    have wr : ∀ (o : Nat) (e : Sym) (v : BitVec 64), (o, e) ∈ winSyms → o + 8 ≤ 520 →
        e.eval (envH m0 cell y.pass st.data) = v → WordAt s.data.dmem (fr m0 o) 8 v.toNat := fun o e v hmem ho he => by
      have h := wrote_word hm hb0 ho (gs (o, e) hmem) he
      rwa [fr_add, Nat.zero_add] at h
    -- a byte of the frame that it did not write
    have calm : ∀ o, o < 520 → ((24 ≤ o ∧ o < 56) ∨ (64 ≤ o ∧ o < 72) ∨ (112 ≤ o ∧ o < 176) ∨ (200 ≤ o ∧ o < 248) ∨
        264 ≤ o) → s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o ho h => by
      have h' := keep_byte hm hb0 gm ho (by
        simp only [winSyms, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false]
        rintro ab (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only <;> omega)
      rwa [fr_add, Nat.zero_add] at h'
    have hold : ∀ w ∈ bodyWords y m0 cell, (∀ i < 8, (24 ≤ w.1 + i ∧ w.1 + i < 56) ∨ (64 ≤ w.1 + i ∧ w.1 + i < 72) ∨
        (112 ≤ w.1 + i ∧ w.1 + i < 176) ∨ (200 ≤ w.1 + i ∧ w.1 + i < 248) ∨ 264 ≤ w.1 + i) →
        WordAt s.data.dmem (fr m0 w.1) 8 w.2.toNat := fun w hw hc => by
      refine (A.frame.words w hw).of_agree fun i hi => ?_
      have := bodyWords_at hw
      rw [fr_add]
      exact calm _ (by omega) (hc i hi)
    refine .done _ ⟨hkept, hsame, hpc, (hm.regs .rsp _ r1).trans (fr_add m0 0 8), hm.df.trans A.df,
      (hm.regs .r15 _ r2).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _), (hm.regs .r12 _ r3).trans A.r12,
      ⟨fun w hw => ?_, ?_, ?_, fun hy => ?_, fun hy => ?_, fun j hj => ?_⟩, ?_⟩
    · simp only [winWords, List.mem_cons] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hw
      · exact wr 56 _ _ (by simp [winSyms]) (by decide) eptr
      · exact wr 72 _ _ (by simp [winSyms]) (by decide) escr
      · exact wr 80 _ _ (by simp [winSyms]) (by decide) e160
      · exact wr 104 _ _ (by simp [winSyms]) (by decide) erest
      · exact wr 176 (.ptr 2 8) _ (by simp [winSyms]) (by decide) rfl
      · exact wr 184 _ _ (by simp [winSyms]) (by decide) (shr3_eval erest (by omega))
      · exact wr 248 _ _ (by simp [winSyms]) (by decide) (shr3_eval e160 (by omega))
      · have hb : w ∈ bodyWords y m0 cell := by
          simp only [keptWords, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [bodyWords, proWords]
        refine hold w hb fun i hi => ?_
        simp only [keptWords, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    · refine hold (64, reg m0 .rsi) (by simp [bodyWords, proWords]) fun i hi => ?_
      simp only
      omega
    · -- the stream byte
      have h := hm.mem 0 (fr m0 0) 520 hb0 23 (by decide)
      unfold memByte at h
      rw [show findWrite 0 23 S3.mem = some (streamS, 0) from
        ProverX64V3Clmul.Runtime.wroteAt_get hstr 0 (by decide), fr_add, Nat.zero_add] at h
      refine h.trans ?_
      have hld : (envH m0 cell y.pass st.data).load 2 192 1 = BitVec.ofNat 64 (if y.stream then 1 else 0) := by
        refine ProverX64V3Clmul.Trace.eval_load (wordAt_of_digits (by split <;> decide) fun i hi => ?_)
        obtain rfl : i = 0 := by omega
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        refine i4.trans ?_
        cases y.stream <;> decide
      show some (Sym.byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32
        ((envH m0 cell y.pass st.data).load 2 192 1))) 0) = _
      rw [hld]
      cases y.stream <;> decide
    · obtain ⟨-, a2, -, a4⟩ := al hy
      exact wr 192 _ 0#64 (by simp [winSyms]) (by decide) (alignS_eight a2 a4)
    · obtain ⟨a1, -, a3, -⟩ := al hy
      exact wr 256 _ 0#64 (by simp [winSyms]) (by decide) (alignS_eight a1 a3)
    · have h := calm (512 + j) (by omega) (by omega)
      rw [← fr_add, fr_top] at h
      exact h.trans (A.frame.ret j hj)
    · exact scratchF_congr A.scr (fun q hq => hsame q (hap q hq)) fun i hi => hkept _ (A.scr.2.2.2.2.2.2.2.1 i hi)
  · -- the pass has no stage tag
    rintro s ⟨-, hcs, -⟩
    exfalso
    have h : (low .W64 ((envH m0 cell y.pass st.data).load 2 32 8) == low .W64 (BitVec.ofNat 64 0)) = false := hcs.1
    rw [show (envH m0 cell y.pass st.data).load 2 32 8 = BitVec.ofNat 64 0 from
      ProverX64V3Clmul.Trace.eval_load i3, beq_self_eq_true] at h
    exact Bool.false_ne_true h.symm

/-- **From the head of a task through the jump table**. The code writes nothing. -/
theorem task_jump (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hκ : κ ≠ .lanes)
    (h0 : StackOk m0 N) (hN : 512 ≤ N) (hst : ∀ q, scratchRet m0 N q → (st.data.dmem.get? q).isSome)
    (hI : y.Inv st.data.dmem) (E : WinReads y m0 N st.data.dmem Rd) {t : Nat} {v12 : BitVec 64}
    (A : AtTaskW k y m0 cell line len t v12 st)
    (hRd : ∀ q, scratchRet m0 N q → Rd q) (hWr : ∀ q, scratchRet m0 N q → Wr q) :
    Eventually (step1Acc Rd Wr Host.exe) (AtSource k y m0 st) st := by
  obtain ⟨S, hw, hs, hr⟩ := wWTask_run
  obtain ⟨-, gw, gm⟩ := slots_get hs
  simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hr
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI.wtask
  have hb0 : (envTW y m0 st.data).regions[0]? = some (fr m0 0, 520) := rfl
  have hwf : (envTW y m0 st.data).WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi => hst _ (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)), frame_nw h0 hN⟩,
      E.pass, E.recd, E.base, ⟨E.table.1, E.table.2.1⟩, trivial⟩ fun r r' x x' n n' hr hne h1 h2 => ?_
    have h3 : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
    have h4 : r' < 5 := (List.getElem?_eq_some_iff.mp h2).1
    have hr : r ∉ [1, 2, 3, 4] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain rfl : r = 0 := by omega
    cases h1
    rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 by omega) with rfl | rfl | rfl | rfl
    · cases h2
      exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inl hq)).1
    · cases h2
      exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inr (.inl hq))).1
    · cases h2
      exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inr (.inr (.inl hq)))).1
    · cases h2
      exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inr (.inr (.inr hq)))).1
  have word : ∀ w ∈ winWords y m0 cell line, (envTW y m0 st.data).load 0 w.1 8 = w.2 := fun w hw => by
    have e : (envTW y m0 st.data).load 0 w.1 8 = BitVec.ofNat 64 w.2.toNat :=
      ProverX64V3Clmul.Trace.eval_load (by
        show WordAt st.data.dmem (fr m0 0 + BitVec.ofNat 64 w.1) 8 w.2.toNat
        rw [fr_add, Nat.zero_add]
        exact A.loop.words w hw)
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  obtain ⟨htag, harm⟩ := src_arm (y := y) hκ
  have etag : (envTW y m0 st.data).load 1 0 8 = BitVec.ofNat 64 y.src.tag := ProverX64V3Clmul.Trace.eval_load i3
  have hm0 : Match (envTW y m0 st.data) sTaskW st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, trivial⟩
      ⟨?_, ?_, trivial⟩
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
      rw [show reg st.data .rsp = _ from A.rsp]
      exact (fr_add m0 0 8).symm
    · show reg st.data .r15 = y.pass + BitVec.ofInt 64 0
      rw [A.r15, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show ((envTW y m0 st.data).load 1 0 8).toNat < 4
      rw [etag, BitVec.toNat_ofNat]
      omega
    · show (envTW y m0 st.data).load 0 224 8 = y.win + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact word (224, y.win) (by simp [winWords, keptWords])
    · show (envTW y m0 st.data).load 0 200 8 = y.basep + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact word (200, y.basep) (by simp [winWords, keptWords])
  -- the table's entry
  have etgt : Int64.ofBitVec (srcTarget.eval (envTW y m0 st.data)) = Host.addrOf (k + y.armDir) := by
    obtain ⟨v, hv, he⟩ := E.table.2.2 y.src.tag htag
    have hload : (envTW y m0 st.data).load 4 (0 + 4 * y.src.tag) 4 = BitVec.ofNat 64 v :=
      ProverX64V3Clmul.Trace.eval_load (by
        rw [Nat.zero_add]
        exact hv)
    have hoff : (BinOp.apply .mul .W64 ((envTW y m0 st.data).load 1 0 8) (BitVec.ofNat 64 4)).toNat =
        4 * y.src.tag := by
      rw [etag]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat]
      omega
    have hlow : low .W32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_low]
      simp only [BitVec.toNat_ofNat, Width.bits]
      rw [Nat.mod_mod_of_dvd _ (by decide)]
    have e : srcTarget.eval (envTW y m0 st.data) = addrOf (srcArm y.src.tag) := by
      show BinOp.apply .add .W64 (addrOf srcTable) (ext .W64 ((low .W32 ((envTW y m0 st.data).load 4 (0 +
        (BinOp.apply .mul .W64 ((envTW y m0 st.data).load 1 0 8) (BitVec.ofNat 64 4)).toNat) 4)).signExtend 64)) = _
      rw [ProverX64V3Clmul.Trace.add_apply, hoff, hload, hlow, ext_W64, BitVec.add_comm]
      exact he
    rw [e]
    show Int64.ofBitVec (Kraken.label! (srcArm y.src.tag)).toBitVec = _
    rw [Int64.ofBitVec_toBitVec]
    exact hk.label harm
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial⟩ (fun r b n hb i hi => ?_) (fun r b n hb hr i hi => ?_) A.pc hm0
    ⟨?_, trivial⟩
  · rcases r with _ | _ | _ | _ | _ | r
    · cases hb
      exact hRd _ (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi))
    · cases hb
      exact (E.off _ (.inl (ProverAsm.Runtime.inRange_ofLt hi))).2
    · cases hb
      exact (E.off _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi)))).2
    · cases hb
      exact (E.off _ (.inr (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi))))).2
    · cases hb
      exact (E.off _ (.inr (.inr (.inr (ProverAsm.Runtime.inRange_ofLt hi))))).2
    · simp [envTW, Env.ofMachine] at hb
  · have hr : r ∉ [1, 2, 3, 4] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases r with _ | r
    · cases hb
      exact hWr _ (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi))
    · have h3 : r + 1 < 5 := (List.getElem?_eq_some_iff.mp hb).1
      omega
  · rintro s ⟨hm, -, hpc⟩
    have hm : Match (envTW y m0 st.data) S s.data := hm
    have hpc : s.pc = Int64.ofBitVec (srcTarget.eval (envTW y m0 st.data)) := hpc
    refine .done _ ⟨hpc.trans etgt, (hm.regs .rsp _ r1).trans (fr_add m0 0 8), hm.df.trans A.df,
      (hm.regs .r15 _ r2).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _), hm.regs .r12 _ r3,
      (hm.regs .rax _ r4).trans (word (200, y.basep) (by simp [winWords, keptWords])),
      (hm.regs .rcx _ r5).trans (ProverX64V3Clmul.Trace.eval_load i4),
      (hm.regs .r10 _ r6).trans (ProverX64V3Clmul.Trace.eval_load i5), (hm.regs .rdi _ r7).trans ?_, fun q => ?_⟩
    · show BinOp.apply .mul .W64 ((envTW y m0 st.data).load 1 104 8) ((envTW y m0 st.data).load 1 128 8) = _
      rw [show (envTW y m0 st.data).load 1 104 8 = _ from ProverX64V3Clmul.Trace.eval_load i1,
        show (envTW y m0 st.data).load 1 128 8 = _ from ProverX64V3Clmul.Trace.eval_load i2]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.ofNat_mul _ _).symm
    · by_cases hin : InRange (fr m0 0) 520 q
      · have h := keep_byte hm hb0 (ws := []) gm (o := (q - fr m0 0).toNat) hin fun ab hab =>
          absurd hab List.not_mem_nil
        rwa [BarFix.at_off] at h
      · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr b n hb hin' => ?_
        obtain rfl := List.mem_singleton.mp hr
        rw [hb0] at hb
        cases hb
        exact hin hin'

end

end

#guard_axioms win_head
#guard_axioms task_jump

end ProverX64V3Clmul.Ntt.GatheredRun
