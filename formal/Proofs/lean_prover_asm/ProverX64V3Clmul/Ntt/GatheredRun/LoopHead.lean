module

public import ProverX64V3Clmul.Ntt.GatheredRun.LoopWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.Resize
import all ProverX64V3Clmul.Ntt.GatheredRun.LoopWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: to its loop over tasks, and from the loop to the return

- `head_run`: from directive 87 (`Sized`) to the head of the loop over the groups of eight lanes (`AtOctet`, at group
  0). The stage is the first `GJob.group` words of the lines, the scratch the words after it.
- `tail_run`: from the loop's end (`AtDone`) to the claim's return (`TaskEnd`).

**The premises** are `LaneOk`: the shape of a lane-major message, that its address is not 0, that a window with the
stream byte is on 64-byte lines, and where the records and the tables are. The code reads the address as the tag of an
option: with the address 0 it takes the path of a pass that has no stage. A streaming store (`vmovntdq`) faults at an
address off its 32 bytes.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverAsm.Contract.Commit.TransformJobs (gpassWords)

set_option Elab.async false

@[expose] public section

/-- **A lane-major message as the closure reads it**: at an address that is not 0, `nLanes` blocks of `B` words, at
least one, in rows of `numNtts` lanes, a multiple of 8; residues in batches of 8; a window in the domain, on 64-byte
lines if it streams. The window's record, the word with the window's address, the table's header and the read-only
tables do not wrap around, and the read-only tables are aligned. -/
structure LaneOk [Kraken.Labels] (y : GJob) : Prop where
  ptr : y.msgPtr ≠ 0#64
  eight : y.gp.numNtts % 8 = 0
  pos : 0 < y.gp.numNtts
  lanes : y.nLanes ≤ y.gp.numNtts
  data : 0 < y.nLanes
  words : y.len = y.nLanes * y.gp.B
  step : 8 ≤ y.gp.step
  dim : y.gp.D ≤ 63
  dom : y.gp.firstRow + y.gp.held ≤ 2 ^ y.gp.D
  align : y.stream = true → y.w.toNat % 64 = 0
  winRec : NoWrap y.win windowBytes
  base : NoWrap y.basep 8
  ntt : NoWrap y.ntt nttBytes
  tabs : ∀ t ∈ transformTables, NoWrap (addrOf t.1) t.2.length ∧ (addrOf t.1).toNat % tableAlign t.1 = 0

/-- The words of a group: the stage's, and the scratch's if the window has more than one block. -/
def GJob.group (y : GJob) : Nat := 2 ^ y.gp.g * 64

/-- The scratch's words. -/
def GJob.rest (y : GJob) : Nat := if decide (1 < y.gp.held / y.gp.B) then y.group else 0

/-- **The frame's words in the loop**, by offset, that no turn of the loop changes: the stage's address and length, the
scratch's, the groups of eight lanes, the address of the pass's stage record, both lengths in lines, the two alignment
words (0), and the frame's words after the borrow. -/
def loopWords (y : GJob) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat) : List (Nat × BitVec 64) :=
  (56, line.1) :: (72, line.1 + BitVec.ofNat 64 (8 * y.group)) :: (80, BitVec.ofNat 64 y.group) ::
    (104, BitVec.ofNat 64 y.rest) :: (376, BitVec.ofNat 64 (y.gp.numNtts / 8)) :: (392, y.pass + 32#64) ::
    (416, BitVec.ofNat 64 (y.group / 8)) :: (424, BitVec.ofNat 64 (y.rest / 8)) :: (432, 0#64) :: (440, 0#64) ::
    bodyWords y m0 cell

/-- **The frame in the loop**: its words, the stream byte, the closure's return address. -/
structure Loop (y : GJob) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat) (d : DataMem) : Prop where
  words : ∀ w ∈ loopWords y m0 cell line, WordAt d (fr m0 w.1) 8 w.2.toNat
  strm : d.get? (fr m0 23) = some (if y.stream then 1 else 0)
  ret : ∀ j < 8, d.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)

/-- **At the head of the loop over the groups of eight lanes** (941), at group `t`: RAX is `t`, the word at 240 is
`64 * t`. -/
structure AtOctet [Host] (k : Nat) (y : GJob) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (len t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 941)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  rax : reg st.data .rax = BitVec.ofNat 64 t
  r15 : reg st.data .r15 = y.pass
  r12 : reg st.data .r12 = y.ntt
  loop : Loop y m0 cell line st.data.dmem
  byte : WordAt st.data.dmem (fr m0 240) 8 (64 * t)
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len

/-- **At the loop's end** (1516), the tasks run from the memory `d`: the claim's rows are written, in its footprint. -/
structure AtDone [Host] (k : Nat) (D : Disp) (y : GJob) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1516)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  frame : Frame y m0 (cellOf D c) st.data.dmem
  scr : ∃ len, ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (jWr D True y.W c m0 γ)
  rows : ∀ q, y.W c q → st.data.dmem.get? q = (y.eff c D.m.dmem).get? q

/-- **At the return of claim `c`**, whose tasks ran from the memory `d` with the lines `line`: the ABI's registers, the
scratch at rest with the same block, memory changed in the claim's footprint only, and the claim's rows. -/
structure TaskEnd [Kraken.Labels] (D : Disp) {κ : SrcKind} (y : GJob κ) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  regs : ∀ g, calleeSaved g = true → reg st.data g = reg m0 g
  df : st.data.df = false
  scr : ScratchAt st.data.dmem (cellOf D c) line
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (jWr D True y.W c m0 γ)
  rows : ∀ q, y.W c q → st.data.dmem.get? q = (y.eff c D.m.dmem).get? q

/-- The environment of `wH`: the frame, the cell and the pass. -/
def envH (m0 : MachineData) (cell pass : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(fr m0 0, 520), (cell, scratchCellBytes), (pass, 193)] with roRegions := [1, 2] }

/-- The environment of `wTail`: the frame, read, and the cell. -/
def envT (m0 : MachineData) (cell : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(fr m0 0, 520), (cell, scratchCellBytes)] with roRegions := [0] }

end

public section

/-! ## The numbers -/

theorem GJob.need_split (y : GJob) : y.need = y.group + y.rest := rfl

/-- The group and the rest are multiples of 64, small for a pass of at most 18 layers. -/
theorem GJob.group_bounds {y : GJob} (hg : y.gp.g ≤ 18) : y.group % 64 = 0 ∧ 64 ≤ y.group ∧ y.group ≤ 2 ^ 24 ∧
    y.rest % 64 = 0 ∧ y.rest ≤ 2 ^ 24 := by
  have h1 : 0 < 2 ^ y.gp.g := Nat.two_pow_pos _
  have h2 : 2 ^ y.gp.g ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hg
  unfold GJob.rest GJob.group
  split <;> omega

/-- **The pass's words that the closure reads on the way to its loop.** -/
theorem GJob.Inv.head [Kraken.Labels] {y : GJob} {d : DataMem} (h : y.Inv d) :
    WordAt d (y.pass + BitVec.ofNat 64 160) 8 y.group ∧ WordAt d (y.pass + BitVec.ofNat 64 96) 8 y.gp.numNtts ∧
      WordAt d (y.pass + BitVec.ofNat 64 32) 8 y.msgPtr.toNat ∧
      d.get? (y.pass + BitVec.ofNat 64 192) = some (if y.stream then 1 else 0) := by
  obtain ⟨⟨-, -, -, -, -, hw, hs, -⟩, -⟩ := h
  have w : ∀ (i o v : Nat), (gpassWords y.gp y.src y.stream)[i]? = some (o, v) →
      WordAt d (y.pass + BitVec.ofNat 64 o) 8 v := fun i o v hi =>
    ProverAsm.Bus.X64.wordAt_of_usizeAt (hw (o, v) (List.mem_of_getElem? hi))
  refine ⟨w 14 160 _ rfl, w 6 96 _ rfl, w 21 32 _ rfl, ?_⟩
  have e := hs 0 (by simp)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e

/-- `low 32 bits & c`, for `c` below `2 ^ 6`, is 0 on a multiple of 64. -/
theorem and_low_zero {x : BitVec 64} {c : Nat} (hc : c < 64) (hx : x.toNat % 64 = 0) :
    BinOp.apply .and .W32 x (BitVec.ofNat 64 c) = 0#64 := by
  have a6 : ∀ a : Nat, a % 64 = 0 → a &&& c = 0 := fun a ha => by
    have h1 : a &&& c = (a &&& c) &&& 63 := by
      rw [Nat.and_assoc, show c &&& 63 = c by
        rw [show c &&& 63 = c % 64 from Nat.and_two_pow_sub_one_eq_mod c 6]
        exact Nat.mod_eq_of_lt hc]
    rw [h1, Nat.and_assoc, Nat.and_comm c 63, ← Nat.and_assoc,
      show a &&& 63 = a % 64 from Nat.and_two_pow_sub_one_eq_mod a 6, ha, Nat.zero_and]
  have h1 : c % 18446744073709551616 % 4294967296 = c := by omega
  have h2 := a6 (x.toNat % 4294967296) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.reducePow, h1, h2, Nat.zero_mod]

theorem trunc32_mod {x : BitVec 64} (hx : x.toNat % 64 = 0) : (UnOp.apply .trunc .W32 x).toNat % 64 = 0 := by
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, Nat.reducePow]
  omega

/-- **The alignment word is 0** for a length and an address that are multiples of 64. -/
theorem alignS_eval [Kraken.Labels] {env : Env} {len addr : Sym} (hl : (len.eval env).toNat % 64 = 0)
    (ha : (addr.eval env).toNat % 64 = 0) : (alignS len addr).eval env = 0#64 := by
  show BinOp.apply .or .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (len.eval env)) (BitVec.ofNat 64 7))
    (BinOp.apply .and .W32 (addr.eval env) (BitVec.ofNat 64 56)) = _
  rw [and_low_zero (by decide) (trunc32_mod hl), and_low_zero (by decide) ha]
  decide

theorem shr3_eval [Kraken.Labels] {env : Env} {v : Sym} {n : Nat} (hv : v.eval env = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) : (Sym.bin .shr .W64 v (.lit 3)).eval env = BitVec.ofNat 64 (n / 8) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hv]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
  change BitVec.ofNat 64 n >>> 3 = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- A word that a leaf wrote. -/
theorem wrote_word [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r n : Nat}
    {b v : BitVec 64} (hb : env.regions[r]? = some (b, n)) {o : Nat} (ho : o + 8 ≤ n) {e : Sym}
    (hw : ProverX64V3Clmul.Runtime.wroteAt r o 8 e S.mem = true) (he : e.eval env = v) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) 8 v.toNat := by
  have h := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
    (hm.bytesAt_write hb ho (ProverX64V3Clmul.Runtime.wroteAt_get hw))
  rwa [he] at h

/-- The frame in the loop is the frame. -/
theorem Loop.frame {y : GJob} {m0 : MachineData} {cell : BitVec 64} {line : BitVec 64 × Nat} {d : DataMem}
    (h : Loop y m0 cell line d) : Frame y m0 cell d :=
  ⟨fun w hw => h.words w (by simp only [loopWords, List.mem_cons, hw, or_true]), h.ret⟩

/-! ## The runs -/

section
variable [Host] {k N : Nat} {y : GJob} {m0 : MachineData} {cell : BitVec 64} {line : BitVec 64 × Nat} {len : Nat}
  {Rd Wr : BitVec 64 → Prop} {st : MachineState}

/-- **From 87 to the head of the loop**, for a claim that is not empty. -/
theorem head_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hL : LaneOk y)
    (hg : y.gp.g ≤ 18) (h0 : StackOk m0 N) (hN : 512 ≤ N) (hst : ∀ q, scratchRet m0 N q → (st.data.dmem.get? q).isSome)
    (hap : ∀ q, InRange cell scratchCellBytes q → ¬ scratchRet m0 N q) (hI : y.Inv st.data.dmem)
    (hpm : Mapped st.data.dmem y.pass 193) (hpn : NoWrap y.pass 193)
    (hpo : ∀ q, InRange y.pass 193 q → ¬ scratchRet m0 N q ∧ ¬ InRange cell scratchCellBytes q)
    (hc : (reg m0 .rsi).toNat < (reg m0 .rdx).toNat) (A : Sized k y m0 cell line len st)
    (hRd : ∀ q, scratchRet m0 N q ∨ InRange cell scratchCellBytes q ∨ InRange y.pass 193 q → Rd q)
    (hWr : ∀ q, scratchRet m0 N q → Wr q) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (scratchRet m0 N) ∧ AtOctet k y m0 cell line len 0 s) st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := GJob.group_bounds hg
  have hsplit := y.need_split
  have hal : line.1.toNat % 64 = 0 := A.scr.2.2.2.2.2.1
  have hlnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := A.scr.2.2.2.2.2.2.1
  have hle : len ≤ line.2 := A.scr.2.2.2.1.2
  have hen := A.enough
  have hcm := A.scr.2.2.2.2.2.2.2.2.1
  have hcn := A.scr.2.2.2.2.2.2.2.2.2
  obtain ⟨i1, i2, i3, i4⟩ := hI.head
  have hnt : y.gp.numNtts < 2 ^ 64 := ProverX64V3Clmul.Trace.lt_of_wordAt i2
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
  have e160 : stageS.eval (envH m0 cell y.pass st.data) = BitVec.ofNat 64 y.group :=
    ProverX64V3Clmul.Trace.eval_load i1
  have e96 : (Sym.load 2 96 8).eval (envH m0 cell y.pass st.data) = BitVec.ofNat 64 y.gp.numNtts :=
    ProverX64V3Clmul.Trace.eval_load i2
  have eptr : ptrS.eval (envH m0 cell y.pass st.data) = line.1 := by
    have e : ptrS.eval (envH m0 cell y.pass st.data) = BitVec.ofNat 64 line.1.toNat :=
      ProverX64V3Clmul.Trace.eval_load A.scr.2.2.1
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  have ersi : (envH m0 cell y.pass st.data).regs .rsi = BitVec.ofNat 64 y.need := A.rsi
  have erbx : (envH m0 cell y.pass st.data).regs .rbx = BitVec.ofNat 64 (8 * len) := A.rbx
  have erest : restS.eval (envH m0 cell y.pass st.data) = BitVec.ofNat 64 y.rest := by
    show BinOp.apply .sub .W64 ((envH m0 cell y.pass st.data).regs .rsi)
      (stageS.eval (envH m0 cell y.pass st.data)) = _
    rw [ersi, e160]
    simp only [BinOp.apply, low_W64, ext_W64]
    change BitVec.ofNat 64 y.need - BitVec.ofNat 64 y.group = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have escr : scrS.eval (envH m0 cell y.pass st.data) = line.1 + BitVec.ofNat 64 (8 * y.group) := by
    show BinOp.apply .add .W64 (ptrS.eval (envH m0 cell y.pass st.data))
      (BinOp.apply .mul .W64 (stageS.eval (envH m0 cell y.pass st.data)) (BitVec.ofNat 64 8)) = _
    rw [ProverX64V3Clmul.Trace.add_apply, eptr, e160]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have m1 : (stageS.eval (envH m0 cell y.pass st.data)).toNat % 64 = 0 := by
    rw [e160, BitVec.toNat_ofNat]
    omega
  have m2 : (restS.eval (envH m0 cell y.pass st.data)).toNat % 64 = 0 := by
    rw [erest, BitVec.toNat_ofNat]
    omega
  have m3 : (ptrS.eval (envH m0 cell y.pass st.data)).toNat % 64 = 0 := by rw [eptr]; exact hal
  have m4 : (scrS.eval (envH m0 cell y.pass st.data)).toNat % 64 = 0 := by
    rw [escr, BitVec.toNat_add, BitVec.toNat_ofNat]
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
  refine walk_thenAcc hk wH hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    (fun r b n hb i hi => ?_) (fun r b n hb hr i hi => ?_) A.pc hm0 ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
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
    have h1 : (BitVec.ofNat 64 y.need).toNat < (BitVec.ofNat 64 y.group).toNat := of_decide_eq_true h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
    omega
  · -- the pass has a stage
    rintro s ⟨-, hcs, -⟩
    exfalso
    have h : (low .W64 ((envH m0 cell y.pass st.data).load 2 32 8) == low .W64 (BitVec.ofNat 64 0)) = true := hcs.1
    have e : (envH m0 cell y.pass st.data).load 2 32 8 = BitVec.ofNat 64 y.msgPtr.toNat :=
      ProverX64V3Clmul.Trace.eval_load i3
    rw [low_W64, low_W64, e, ProverX64V3Clmul.Trace.ofNat_toNat', beq_iff_eq] at h
    exact hL.ptr h
  · -- it has eight lanes or more
    rintro s ⟨-, hcs, -⟩
    exfalso
    have h : (low .W64 (octetsS.eval (envH m0 cell y.pass st.data)) == low .W64 (BitVec.ofNat 64 0)) = true := hcs.1
    rw [low_W64, low_W64, show octetsS.eval (envH m0 cell y.pass st.data) = _ from shr3_eval e96 hnt, beq_iff_eq] at h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
    have := hL.pos
    have := hL.eight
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
  · -- the head of the loop
    rintro s ⟨hm, -, hpc⟩
    have hm : Match (envH m0 cell y.pass st.data) wH.S5 s.data := hm
    obtain ⟨r1, r2, r3, r4⟩ := wH_regs
    obtain ⟨w1, w2⟩ := wH_mem
    have hsame : SameOutside st.data.dmem s.data.dmem (scratchRet m0 N) := fun q hq => by
      refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf w1 fun r hr b sz hb hin => hq ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb0] at hb
      cases hb
      exact frame_in h0 hN hin
    have hkept : Kept st.data.dmem s.data.dmem := hm.kept_ro hwf
    -- a word that the code wrote
    have wr : ∀ (o : Nat) (e : Sym) (v : BitVec 64), (o, e) ∈ headSyms → o + 8 ≤ 520 →
        e.eval (envH m0 cell y.pass st.data) = v → WordAt s.data.dmem (fr m0 o) 8 v.toNat := fun o e v hmem ho he => by
      have h := wrote_word hm hb0 ho (List.all_eq_true.mp wH_words (o, e) hmem) he
      rwa [fr_add, Nat.zero_add] at h
    -- a byte of the frame that it did not write
    have keep : ∀ o, o < 520 → (∀ ab ∈ headRanges, ¬ (ab.1 ≤ o ∧ o < ab.2)) →
        s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o ho hn => by
      have h := keep_byte hm hb0 w2 ho hn
      rwa [fr_add, Nat.zero_add] at h
    have calm : ∀ o, o < 520 → ((24 ≤ o ∧ o < 56) ∨ (64 ≤ o ∧ o < 72) ∨ (112 ≤ o ∧ o < 240) ∨ 448 ≤ o) →
        s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o ho h => keep o ho (by
      simp only [headRanges, headSyms, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro ab (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only <;> omega)
    refine .done _ ⟨hkept, hsame, hpc, (hm.regs .rsp _ r1).trans (fr_add m0 0 8), hm.df.trans A.df,
      hm.regs .rax _ r4, (hm.regs .r15 _ r2).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _),
      (hm.regs .r12 _ r3).trans A.r12, ⟨fun w hw => ?_, ?_, fun j hj => ?_⟩, ?_, ?_⟩
    · simp only [loopWords, List.mem_cons] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hw
      · exact wr 56 _ _ (by simp [headSyms]) (by decide) eptr
      · exact wr 72 _ _ (by simp [headSyms]) (by decide) escr
      · exact wr 80 _ _ (by simp [headSyms]) (by decide) e160
      · exact wr 104 _ _ (by simp [headSyms]) (by decide) erest
      · exact wr 376 octetsS _ (by simp [headSyms]) (by decide) (shr3_eval e96 hnt)
      · exact wr 392 (.ptr 2 32) _ (by simp [headSyms]) (by decide) rfl
      · exact wr 416 _ _ (by simp [headSyms]) (by decide) (shr3_eval e160 (by omega))
      · exact wr 424 _ _ (by simp [headSyms]) (by decide) (shr3_eval erest (by omega))
      · exact wr 432 _ _ (by simp [headSyms]) (by decide) (alignS_eval m1 m3)
      · exact wr 440 _ _ (by simp [headSyms]) (by decide) (alignS_eval m2 m4)
      · refine (A.frame.words w hw).of_agree fun i hi => ?_
        rw [fr_add]
        simp only [bodyWords, proWords, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact calm _ (by simp only; omega) (by simp only; omega)
    · -- the stream byte
      have h := hm.mem 0 (fr m0 0) 520 hb0 23 (by decide)
      unfold memByte at h
      rw [show findWrite 0 23 wH.S5.mem = some (streamS, 0) from
        ProverX64V3Clmul.Runtime.wroteAt_get wH_stream 0 (by decide), fr_add, Nat.zero_add] at h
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
    · have h := calm (512 + j) (by omega) (by omega)
      rw [← fr_add, fr_top] at h
      exact h.trans (A.frame.ret j hj)
    · exact wr 240 (.lit 0) 0#64 (by simp [headSyms]) (by decide) rfl
    · exact scratchF_congr A.scr (fun q hq => hsame q (hap q hq)) fun i hi => hkept _ (A.scr.2.2.2.2.2.2.2.1 i hi)

/-- **From the loop's end to the return.** -/
theorem tail_run {D : Disp} {c : Claim} {γ : Ghost} {d : DataMem}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (h0 : StackOk m0 N) (hN : 512 ≤ N) (hst : ∀ q, scratchRet m0 N q → (st.data.dmem.get? q).isSome)
    (hap : ∀ q, InRange (cellOf D c) scratchCellBytes q → ¬ scratchRet m0 N q)
    (hrow : ∀ q, y.W c q → ¬ InRange (cellOf D c) scratchCellBytes q) (A : AtDone k D y c m0 γ line d st)
    (hRd : ∀ q, scratchRet m0 N q ∨ InRange (cellOf D c) scratchCellBytes q → Rd q)
    (hWr : ∀ q, InRange (cellOf D c) scratchCellBytes q → Wr q) :
    Eventually (step1Acc Rd Wr Host.exe) (TaskEnd D y c m0 γ line d) st := by
  obtain ⟨len, hF⟩ := A.scr
  have hcm := hF.2.2.2.2.2.2.2.2.1
  have hcn := hF.2.2.2.2.2.2.2.2.2
  have hfm : Mapped st.data.dmem (fr m0 0) 520 := fun i hi =>
    hst _ (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi))
  have hac := frame_apart h0 hN (b := cellOf D c) (n := scratchCellBytes) (by decide) hap
  have hwf : (envT m0 (cellOf D c) st.data).WFRo := by
    refine Env.wf_of_ro ⟨⟨hfm, frame_nw h0 hN⟩, ⟨hcm, hcn⟩, trivial⟩ fun r r' b b' n n' hr hne h1 h2 => ?_
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    rcases (show r = 0 ∨ (r = 1 ∧ r' = 0) by omega) with rfl | ⟨rfl, rfl⟩
    · exact absurd List.mem_cons_self hr
    · cases h1
      cases h2
      unfold Apart at hac ⊢
      omega
  have hb0 : (envT m0 (cellOf D c) st.data).regions[0]? = some (fr m0 0, 520) := rfl
  have hb1 : (envT m0 (cellOf D c) st.data).regions[1]? = some (cellOf D c, scratchCellBytes) := rfl
  have word : ∀ w ∈ bodyWords y m0 (cellOf D c), (envT m0 (cellOf D c) st.data).load 0 w.1 8 = w.2 := fun w hw => by
    have e : (envT m0 (cellOf D c) st.data).load 0 w.1 8 = BitVec.ofNat 64 w.2.toNat :=
      ProverX64V3Clmul.Trace.eval_load (by
        show WordAt st.data.dmem (fr m0 0 + BitVec.ofNat 64 w.1) 8 w.2.toNat
        rw [fr_add, Nat.zero_add]
        exact A.frame.words w hw)
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  have hm0 : Match (envT m0 (cellOf D c) st.data) sT st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
      rw [show reg st.data .rsp = _ from A.rsp]
      exact (fr_add m0 0 8).symm
    · show (envT m0 (cellOf D c) st.data).load 0 152 8 = cellOf D c + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact word (152, cellOf D c) (by simp [bodyWords])
  -- the return address
  have hret : Int64.ofBitVec ((envT m0 (cellOf D c) st.data).load 0 512 8) = retOf m0 := by
    have hm : Mapped m0.dmem (rspOf m0) 8 := fun j hj => by
      rw [← A.frame.ret j hj, ← fr_top, fr_add]
      have h := hfm (512 + j) (by omega)
      rwa [fr_add, Nat.zero_add] at h
    have e : (envT m0 (cellOf D c) st.data).load 0 512 8 = (retOf m0).toBitVec :=
      ReservePcsSeg.load_w8 hb0 (by
        rw [fr_add, Nat.zero_add, fr_top]
        exact (ReservePcsSeg.W8.of_ret hm).move fun j hj => A.frame.ret j hj)
    rw [e]
    exact Int64.ofBitVec_toBitVec _
  have hflag : backS.eval (envT m0 (cellOf D c) st.data) = 0#64 := by
    have e : (envT m0 (cellOf D c) st.data).load 1 0 8 = BitVec.ofNat 64 (2 ^ 64 - 1) :=
      ProverX64V3Clmul.Trace.eval_load (by
        show WordAt st.data.dmem (cellOf D c + BitVec.ofNat 64 0) 8 _
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hF.1)
    show BinOp.apply .add .W64 ((envT m0 (cellOf D c) st.data).load 1 0 8) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, e]
    decide
  -- a leaf
  have fin : ∀ (S : SState) (s : MachineState), Match (envT m0 (cellOf D c) st.data) S s.data → backOk S = true →
      s.pc = Int64.ofBitVec ((envT m0 (cellOf D c) st.data).load 0 512 8) → TaskEnd D y c m0 γ line d s := by
    intro S s hm hok hpc
    simp only [backOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hpop, hwi⟩, hkeep⟩, hwr⟩ := hok
    have pop : ∀ (g : Reg64) (e : Sym), (g, e) ∈ popSyms → reg s.data g = e.eval (envT m0 (cellOf D c) st.data) :=
      fun g e hmem => hm.regs g e (of_decide_eq_true (List.all_eq_true.mp hpop (g, e) hmem))
    have hkept : Kept st.data.dmem s.data.dmem := hm.kept_ro hwf
    have hsame : SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) := fun q hq => by
      refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin => hq ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb1] at hb
      cases hb
      exact hin
    have hw0 : WordAt s.data.dmem (cellOf D c) 8 0 := by
      have h := wrote_word hm hb1 (o := 0) (by decide) hwr hflag
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    have hF' : ScratchF s.data.dmem (cellOf D c) line 0 len :=
      hF.setFlag hkept (R := fun q => s.data.dmem.get? q ≠ st.data.dmem.get? q) (fun q hq => Classical.not_not.mp hq)
        (fun i h8 hi hne => hne (keep_byte hm hb1 hkeep hi (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro ab rfl
          simp only
          omega))) hw0
    refine ⟨hpc.trans hret, ?_, fun g hg => ?_, hm.df.trans A.df, hF'.scratchAt,
      fun q hq => hkept q (A.kept q hq), fun q hq => ?_, fun q hq => (hsame q (hrow q hq)).trans (A.rows q hq)⟩
    · refine (pop .rsp (.ptr 0 520) (by simp [popSyms])).trans ?_
      show fr m0 0 + BitVec.ofInt 64 520 = _
      rw [← fr_top, fr_add]
      exact fr_add m0 0 520
    · have back : ∀ (o : Nat) (r : Reg64), (r, Sym.load 0 o 8) ∈ popSyms → (o, reg m0 r) ∈ bodyWords y m0 (cellOf D c) →
          reg s.data r = reg m0 r := fun o r h1 h2 => (pop r _ h1).trans (word (o, reg m0 r) h2)
      have b1 := back 464 .rbx (by simp [popSyms]) (by simp [bodyWords, proWords])
      have b2 := back 472 .r12 (by simp [popSyms]) (by simp [bodyWords, proWords])
      have b3 := back 480 .r13 (by simp [popSyms]) (by simp [bodyWords, proWords])
      have b4 := back 488 .r14 (by simp [popSyms]) (by simp [bodyWords, proWords])
      have b5 := back 496 .r15 (by simp [popSyms]) (by simp [bodyWords, proWords])
      have b6 := back 504 .rbp (by simp [popSyms]) (by simp [bodyWords, proWords])
      cases g <;> first
        | assumption
        | exact absurd hg (by decide)
    · exact (hsame q fun h => hq (.inr (.inr (.inl ⟨trivial, h⟩)))).trans (A.same q hq)
  refine walk_thenAcc hk wTail hwf ⟨trivial, trivial, trivial⟩ (fun r b n hb i hi => ?_) (fun r b n hb hr i hi => ?_)
    A.pc hm0 ⟨?_, ?_, trivial⟩
  · rcases r with _ | _ | r
    · cases hb
      exact hRd _ (.inl (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)))
    · cases hb
      exact hRd _ (.inr (ProverAsm.Runtime.inRange_ofLt hi))
    · simp [envT, Env.ofMachine] at hb
  · rcases r with _ | _ | r
    · exact absurd List.mem_cons_self hr
    · cases hb
      exact hWr _ (ProverAsm.Runtime.inRange_ofLt hi)
    · simp [envT, Env.ofMachine] at hb
  · rintro s ⟨hm, -, hpc⟩
    exact .done _ (fin _ s hm wTail_ok hpc)
  · rintro s ⟨hm, -, hpc⟩
    exact .done _ (fin _ s hm wTail_ok hpc)

end

end

#guard_axioms head_run
#guard_axioms tail_run

end ProverX64V3Clmul.Ntt.GatheredRun
