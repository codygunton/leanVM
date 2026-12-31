module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.SegWalk.ErrCallees
public import ProverX64V3Clmul.Execute.WalkMem.CalleesBare
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Closure20
public import Bridge.ProverX64V3Clmul.Code.Execute.MemConflict
public meta import Bridge.ProverX64V3Clmul.Code.Execute.MemConflict
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Mem::conflict` (x86-64)

`Mem::conflict(out, self, cell, &v)` (`execute.rs:643`), ingested as
`ProverX64V3Clmul.Execute.MemConflict`: `sub $72, %rsp`; the cell's word (`Mem::word`: its page's
cell below `used`, else `Cell::UNWRITTEN`'s, a bounds check on the page table); the fault
`Conflict { cell, had, new: v, hint }` in the frame (the tag `0` at `RSP`, the cell at `4`, `had` at
`8`, `v` at `32`, the hint at `56`); `ExecError::new(out, self.program, self.dbg_pc, &fault)`;
`add $72, %rsp`; `ret`.

`memConflict_spec`: from `ExecError::new`'s contract with `S` bytes of stack, `Mem::conflict` meets
`MemConflictBareSpec` with `S + 80`. The walks: `wEnt` from the entry to the `cmov` (directive 21), the
cell's address computed (the path past `used` is refuted by `cell < used`; the bounds check's panic
is a stop); `wMid` from there to the call, the cell (a region at the `cmov`'s value) read;
`wRet` from the return.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Conflict

open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.MemConflict ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.SegRun (cellAddr pageCells cellBytes)
open ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The cell, a `u32` (EDX). -/
def c32 : Sym := .un .trunc .W32 (.reg .rdx)

/-- The page's entry in the table, as the code computes it. -/
def entryA : Sym :=
  .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.bin .shr .W32 c32 (.lit 16)) (.lit 8))

/-- At the entry: region 0 the frame and the return address, 1 the `Mem`, 2 the page's entry. -/
def entS : SState :=
  initRo [1, 2] [88, memBytes, 8] [(.rsp, .ptr 0 80), (.rsi, .ptr 1 0)] [] [] [(entryA, 2, 0)]

/-- At the `cmov`'s load: region 0 the frame, 1 the `Mem`, 2 the cell's word, 3 `v`. -/
def midS : SState :=
  initRo [1, 2, 3] [88, memBytes, 24, 24]
    [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.rax, .ptr 2 0), (.rcx, .ptr 3 0)]

/-- At the call's return: the frame. -/
def retS : SState := init [88] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) [21] 0 entS
sym_walk wMid := run code (jumpTable code) [] 21 midS
sym_walk wRet := run code (jumpTable code) [] 38 retS

public section

/-! ## The walks' leaves -/

/-- The test `used ≤ cell`. -/
def pastUsed : SBool :=
  (SBool.cmp .ult .W64 (.load 1 736 8) c32).or (SBool.cmp .eq .W64 (.load 1 736 8) c32)

/-- The bounds check, past the table. -/
def pastTable : SBool := (SBool.cmp .ult .W64 (.bin .shr .W32 c32 (.lit 16)) (.load 1 16 8)).not

/-- The cell's address, as the code computes it. -/
def cellA : Sym := .bin .add .W64 (.load 2 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 c32) (.lit 5))

/-- `Cell::UNWRITTEN`, the `cmov`'s other operand. -/
def unwrittenL : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.58"

/-- RAX after the `cmov`: the cell, unless its address is null. -/
def raxV : Sym :=
  .ite (SBool.cmp .eq .W64 (.bin .and .W64 cellA cellA) (.lit 0)).not cellA (.label unwrittenL)

theorem ent_rax : wEnt.S2.reg .rax = some raxV := by decide +kernel
theorem ent_keeps : keeps entS wEnt.S2 = true := by decide +kernel

theorem ent_leaves : wEnt.S2.reg .r8 = some cellA ∧ wEnt.S2.reg .rsp = some (.ptr 0 8) ∧
    wEnt.S2.reg .rsi = some (.ptr 1 0) ∧ wEnt.S2.reg .rcx = some (.reg .rcx) ∧
    wEnt.S2.reg .rdi = some (.reg .rdi) ∧ wEnt.S2.reg .rdx = some (.reg .rdx) ∧
    wEnt.S2.mem = [] := by decide +kernel

theorem mid_leaf : wMid.S0.reg .rsp = some (.ptr 0 0) ∧ wMid.S0.reg .rsi = some (.load 1 728 8) ∧
    wMid.S0.reg .rdx = some (.load 1 764 4) ∧ wMid.S0.reg .rcx = some (.ptr 0 8) ∧
    wMid.S0.reg .rdi = some (.reg .rdi) := by decide +kernel
theorem mid_mem : wMid.S0.mem.head? = some ⟨0, 0, 8, .retAddr⟩ ∧
    findWrite 0 8 wMid.S0.mem = some (.lit 0, 0) ∧ findWrite 0 9 wMid.S0.mem = some (.lit 0, 1) ∧
    findWrite 0 10 wMid.S0.mem = some (.lit 0, 2) ∧ findWrite 0 11 wMid.S0.mem = some (.lit 0, 3) ∧
    ∀ w ∈ wMid.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 80 := by decide +kernel
theorem mid_keeps : keeps midS wMid.S0 = true := by decide +kernel
theorem ret_leaf : wRet.S0.mem = [] ∧ wRet.S0.reg .rsp = some (.ptr 0 88) := by decide +kernel
theorem ret_keeps : keeps retS wRet.S0 = true := by decide +kernel
theorem entry_zero : entryOffset = 0 := by decide +kernel

end

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- A sub-range of a range apart from another is apart from it. -/
theorem apart_sub {a b c : BitVec 64} {n n' l : Nat} (h : Apart a n c l)
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + n' ≤ a.toNat + n) : Apart b n' c l := by
  unfold Apart at *
  omega

omit [Kraken.Labels] in
/-- The cell (`u32`), as the code reads it from EDX. -/
theorem c32_eval (x : BitVec 64) :
    UnOp.apply .trunc .W32 x = BitVec.ofNat 64 ((x.setWidth 32).toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, low, ext]

omit [Kraken.Labels] in
/-- `cell >> 16`, in 32 bits. -/
theorem page_eval (c : Nat) (hc : c < 2 ^ 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 c) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (c / 65536) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, shiftCount, shiftMask, low, ext, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

end

/-! ## The contract -/

section
variable [Host] {k : Nat}

/-- **`Mem::conflict` meets `MemConflictSpecOf B`**, for each fact `B` of the program that reads only its sites, from `ExecError::new`'s contract. -/
public theorem memConflict_specOf {B : DataMem → BitVec 64 → Prop} (hp : Placed code k) {rt : Runtime} {S : Nat}
    (hB : Framed B) (he : ExecErrorNewSpecOf B rt S) : MemConflictSpecOf B rt (S + 80) := by
  intro σ hm x tb v m hpre
  obtain ⟨P, hargs, hc⟩ := hpre
  change Eventually _ _ ({ data := m, pc := Kraken.label! entryLabel } : MachineState)
  rw [hp.label entry_at, entry_zero]
  have H := P.held
  have hrt := P.rt
  set ma := reg m .rsi with hma
  set c := u32Arg m .rdx with hcdef
  have hT : S + 80 ≤ (rspOf m).toNat := hrt.1.1
  have htop : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hrt.1.2.1
  have hst : StackOk m 80 := StackOk.mono hrt.1 (by omega)
  have hbN : (stackBelow m 80).toNat = (rspOf m).toNat - 80 := stackBelow_toNat hst.1
  -- A range apart from the call's stack is apart from the frame.
  have hfr : ∀ a n, Apart a n (rspOf m - BitVec.ofNat 64 (S + 80)) (S + 80 + 8) →
      Apart (stackBelow m 80) 88 a n := fun a n h ↦ by
    unfold Apart at *
    rw [KeccakGkr.toNat_sub_of_le hT] at h
    rw [hbN]
    omega
  -- A block of the `Mem`: live, mapped, not wrapping, nonzero, apart from the call's stack.
  have hblk : ∀ b ∈ hm.blocks x, Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧
      Apart b.1 b.2 (rspOf m - BitVec.ofNat 64 (S + 80)) (S + 80 + 8) := fun b hb ↦ by
    obtain ⟨hl, hmap, hnw⟩ := H.live b hb
    exact ⟨hmap, hnw, (hrt.2.2.1.2.2 b hl).2.2.1, P.stack b (List.mem_cons_of_mem _ hb)⟩
  -- The cell's page is in the table.
  have hcl : c < pageCells * x.pages := lt_of_lt_of_le hc H.full.mem.usedLe
  have hc32 : c < 2 ^ 32 := by
    show ((reg m .rdx).setWidth 32).toNat < 2 ^ 32
    exact BitVec.isLt _
  set i := c / pageCells with hidef
  have hi : i < x.pages := by
    rw [hidef, Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
    exact hcl
  -- The page table's slot `i`.
  have hpt := H.full.mem.pages
  have hcap : hm.pt.cap ≠ 0 := fun h0 ↦ by
    have h := lt_of_lt_of_le hi hpt.le
    rw [h0] at h
    simp at h
  have hptb : (hm.pt.ptr, 8 * hm.pt.cap.toNat) ∈ hm.blocks x := by
    simp [MemHdrs.blocks, VecHdr.block]
    exact Or.inl hcap
  obtain ⟨hptm, hptnw, -, hpts⟩ := hblk _ hptb
  dsimp only at hptm hptnw hpts
  set ea := hm.pt.ptr + BitVec.ofNat 64 (8 * i) with hea
  have hiN : 8 * i + 8 ≤ 8 * hm.pt.cap.toNat := by
    have := hpt.le
    omega
  have heaN : ea.toNat = hm.pt.ptr.toNat + 8 * i := by
    rw [hea, KeccakGkr.toNat_add_of_lt (by unfold NoWrap at hptnw; omega)]
  have heaW : WordAt m.dmem ea 8 (hm.pg i).toNat := hpt.ptr i hi
  have heaNW : NoWrap ea 8 := by
    unfold NoWrap at *
    omega
  have heaS : Apart ea 8 (rspOf m - BitVec.ofNat 64 (S + 80)) (S + 80 + 8) :=
    apart_sub hpts (by rw [heaN]; omega) (by rw [heaN]; omega)
  -- The cell, in page `i`.
  have hpgb : (hm.pg i, pageBytes) ∈ hm.blocks x :=
    (hm.blocks_perm x).mem_iff.mpr (List.mem_append_left _ (page_mem hcl))
  obtain ⟨hpgm, hpgnw, hpg0, hpgs⟩ := hblk _ hpgb
  dsimp only at hpgm hpgnw hpg0 hpgs
  set ca := cellAddr hm.pg c with hca
  have hjN : cellBytes * (c % pageCells) + 32 ≤ pageBytes := by
    have := Nat.mod_lt c (show 0 < pageCells by decide)
    unfold cellBytes pageBytes pageCells cellBytes at *
    omega
  have hcaN : ca.toNat = (hm.pg i).toNat + cellBytes * (c % pageCells) := by
    rw [hca, cellAddr, ← hidef,
      KeccakGkr.toNat_add_of_lt (by unfold NoWrap at hpgnw; omega)]
  have hcaNW : NoWrap ca 24 := by
    unfold NoWrap at *
    omega
  have hca0 : ca ≠ 0 := fun h0 ↦ by
    have : ca.toNat = 0 := by rw [h0]; rfl
    have : (hm.pg i).toNat = 0 := by omega
    exact hpg0 (BitVec.eq_of_toNat_eq this)
  have hcaS : Apart ca 24 (rspOf m - BitVec.ofNat 64 (S + 80)) (S + 80 + 8) :=
    apart_sub hpgs (by rw [hcaN]; omega) (by rw [hcaN]; omega)
  have hcaM : Mapped m.dmem ca 24 := fun j hj ↦ by
    have := hpgm (cellBytes * (c % pageCells) + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  -- The `Mem`'s bytes.
  have hmaNW : NoWrap ma memBytes := H.disj.1 _ List.mem_cons_self
  have hmaS := P.stack _ (List.mem_cons_self (a := (ma, memBytes)))
  obtain ⟨hout, hvo, hreg, hoff, -, hemp, hapov, -, -, -, hec, R, hsites, -, hR⟩ := hargs
  have hmaM : Mapped m.dmem ma memBytes := H.mapped
  -- The `Mem`'s words the code reads.
  have hptrW : WordAt m.dmem (ma + 8#64) 8 hm.pt.ptr.toNat := hpt.hdr.2
  have husedW : WordAt m.dmem (ma + 736#64) 8 x.used := H.full.mem.used
  have hused64 : x.used < 2 ^ 64 := husedW.2 ▸ ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  /- The walk to the `cmov`: region 0 the frame, 1 the `Mem`, 2 the page's entry. -/
  let env : Env := { Env.ofMachine m [(stackBelow m 80, 88), (ma, memBytes), (ea, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 45)).toBitVec with roRegions := [1, 2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hst.2.2, frame_noWrap hst⟩, ⟨hmaM, hmaNW⟩, ⟨heaW.1, heaNW⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    match r, r' with
    | 0, 0 => exact absurd rfl hne
    | 0, 1 =>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact hfr _ _ hmaS
    | 0, 2 =>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact hfr _ _ heaS
    | 0, _ + 3 => simp [env, Env.ofMachine] at h2
    | 1, _ => simp [env] at hr
    | 2, _ => simp [env] at hr
    | _ + 3, _ => simp [env, Env.ofMachine] at h1
  -- The values the walk reads.
  have hC : UnOp.apply .trunc .W32 (env.regs .rdx) = BitVec.ofNat 64 c := c32_eval _
  have hcN : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hL8 : env.load 1 8 8 = hm.pt.ptr := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf m.dmem (ma + BitVec.ofNat 64 8) 8) = _
    rw [hptrW.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hL736 : env.load 1 736 8 = BitVec.ofNat 64 x.used := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf m.dmem (ma + BitVec.ofNat 64 736) 8) = _
    rw [husedW.2]
  have hL2 : env.load 2 0 8 = hm.pg i := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf m.dmem (ea + BitVec.ofNat 64 0) 8) = _
    rw [Word.add_ofNat_zero', heaW.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcellA : cellA.eval env = ca := by
    show BinOp.apply .add .W64 (env.load 2 0 8) (BinOp.apply .shl .W32
      (UnOp.apply (.zext .W16) .W32 (UnOp.apply .trunc .W32 (env.regs .rdx)))
      (BitVec.ofNat 64 5)) = _
    rw [hC, Word.slot_eval, hcN, hL2, Word.add64_eval]
    rfl
  have hm0 : Match env entS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show rspOf m = stackBelow m 80 + BitVec.ofInt 64 ((80 + 0 : Nat) : Int)
      rw [BitVec.ofInt_natCast, frame_add, BitVec.add_zero]
    · show reg m .rsi = ma + BitVec.ofInt 64 0
      rw [Word.add_ofInt_zero']
    · show BinOp.apply .add .W64 (env.load 1 8 8) (BinOp.apply .mul .W64
          (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (env.regs .rdx)) (BitVec.ofNat 64 16))
          (BitVec.ofNat 64 8)) = ea + BitVec.ofInt 64 0
      rw [Word.add_ofInt_zero', hC, page_eval c hc32, Word.mul8_eval, hL8, Word.add64_eval]
      rfl
  refine walk_then hp wEnt hwf ⟨trivial, rfl, trivial, trivial⟩ rfl hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- `cell ≥ used`: refuted by `cell < used`.
    rintro st ⟨-, hcs, -⟩
    exfalso
    have hc0 := hcs.1
    simp only [SBool.eval, Sym.eval, hL736, hC, CmpOp.apply, BitVec.ult, low_W64, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat] at hc0
    rcases hc0 with h | h
    · rw [Nat.mod_eq_of_lt hused64, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hused64,
        Nat.mod_eq_of_lt (by omega)] at this
      omega
  · -- The bounds check's panic: refuted, the page `i` is below the pages' count.
    rintro st ⟨-, hcs, -⟩
    exfalso
    have hc0 := hcs.1
    have hpagesW : WordAt m.dmem (ma + 16#64) 8 x.pages := hpt.len
    have hL16 : env.load 1 16 8 = BitVec.ofNat 64 x.pages := by
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
      show BitVec.ofNat 64 (wordOf m.dmem (ma + BitVec.ofNat 64 16) 8) = _
      rw [hpagesW.2]
    have hpages64 : x.pages < 2 ^ 64 := hpagesW.2 ▸ ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
    have hi' : c / 65536 < x.pages := hi
    simp only [SBool.eval, Sym.eval, hL16, hC, page_eval c hc32, CmpOp.apply, BitVec.ult, low_W64, Bool.not_eq_true',
      decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpages64, Nat.mod_eq_of_lt (hi'.trans hpages64)] at hc0
    exact hc0 hi'
  rintro st1 ⟨hm1, -, hpc1⟩
  obtain ⟨hr81, hrsp1, hrsi1, hrcx1, hrdi1, hrdx1, hmem1⟩ := ent_leaves
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmem1
  have hrdi : reg st1.data .rdi = reg m .rdi := hm1.regs .rdi _ hrdi1
  have hrdx : reg st1.data .rdx = reg m .rdx := hm1.regs .rdx _ hrdx1
  have hrcx : reg st1.data .rcx = reg m .rcx := hm1.regs .rcx _ hrcx1
  have hrax : reg st1.data .rax = ca := by
    show st1.data.regs.get64 .rax = _
    rw [hm1.regs .rax _ ent_rax]
    show (if SBool.eval env (SBool.cmp .eq .W64 (.bin .and .W64 cellA cellA) (.lit 0)).not
      then cellA.eval env else _) = _
    have hne : SBool.eval env (SBool.cmp .eq .W64 (.bin .and .W64 cellA cellA) (.lit 0)) = false := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (cellA.eval env) (cellA.eval env))
        (BitVec.ofNat 64 0) = false
      rw [hcellA]
      simp only [CmpOp.apply, BinOp.apply, low, ext, BitVec.and_self]
      simpa using hca0
    rw [SBool.eval, hne]
    exact hcellA
  have hsv01 := Word.saved_ro hm0 hm1 hwf rfl ent_keeps
  /- The walk to the call: region 0 the frame, 1 the `Mem`, 2 the cell's word, 3 `v`. -/
  let env2 : Env := { Env.ofMachine st1.data [(stackBelow m 80, 88), (ma, memBytes), (ca, 24),
    (reg m .rcx, 24)] (fun _ ↦ 0) (Host.addrOf (k + 38)).toBitVec with roRegions := [1, 2, 3] }
  have hM1 : ∀ a n, Mapped m.dmem a n → Mapped st1.data.dmem a n := fun a n h ↦ by rwa [hd1]
  have hwf2 : env2.WFRo := by
    refine Env.wf_of_ro ⟨⟨hM1 _ _ hst.2.2, frame_noWrap hst⟩, ⟨hM1 _ _ hmaM, hmaNW⟩,
      ⟨hM1 _ _ hcaM, hcaNW⟩, ⟨hM1 _ _ hvo.1, hvo.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    match r, r' with
    | 0, 0 => exact absurd rfl hne
    | 0, 1 =>
      simp only [env2, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact hfr _ _ hmaS
    | 0, 2 =>
      simp only [env2, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact hfr _ _ hcaS
    | 0, 3 =>
      simp only [env2, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact hfr _ _ hvo.2.2.2.2
    | 0, _ + 4 => simp [env2, Env.ofMachine] at h2
    | 1, _ => simp [env2] at hr
    | 2, _ => simp [env2] at hr
    | 3, _ => simp [env2] at hr
    | _ + 4, _ => simp [env2, Env.ofMachine] at h1
  have hm2 : Match env2 midS st1.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩ trivial trivial
      trivial
    · show st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp1]
      rfl
    · show st1.data.regs.get64 .rsi = _
      rw [hm1.regs .rsi _ hrsi1]
      rfl
    · show reg st1.data .rax = ca + BitVec.ofInt 64 0
      rw [hrax, Word.add_ofInt_zero']
    · show reg st1.data .rcx = reg m .rcx + BitVec.ofInt 64 0
      rw [hrcx, Word.add_ofInt_zero']
  refine walk_then hp wMid hwf2 ⟨rfl, trivial⟩ hpc1 hm2 ⟨?_, trivial⟩
  rintro st2 ⟨hm2', -, hpc2⟩
  obtain ⟨hrsp2, hrsi2, hrdx2, hrcx2, hrdi2⟩ := mid_leaf
  obtain ⟨-, h80, h81, h82, h83, hwr⟩ := mid_mem
  have hsb : stackBelow m 80 = rspOf m - BitVec.ofNat 64 80 := rfl
  have hr2 : rspOf st2.data = rspOf m - BitVec.ofNat 64 80 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2'.regs .rsp _ hrsp2]
    exact Word.add_ofInt_zero' _
  have hrdi' : reg st2.data .rdi = reg m .rdi := (hm2'.regs .rdi _ hrdi2).trans hrdi
  have hrcx' : reg st2.data .rcx = stackBelow m 80 + BitVec.ofNat 64 8 := by
    show st2.data.regs.get64 .rcx = _
    rw [hm2'.regs .rcx _ hrcx2]
    rfl
  have hnw := frame_noWrap hst
  unfold NoWrap at hnw
  -- The walk wrote only the frame's 80 bytes.
  have hW : ∀ p, Written env2 wMid.S0 p → InRange (stackBelow m 80) 80 p := by
    rintro p ⟨w, hw, b, sz, hb, h1, h2⟩
    obtain ⟨hw0, hwn⟩ := hwr w hw
    rw [hw0] at hb
    simp only [env2, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [Sym.inRange_iff (by omega)]
    omega
  have hin : ∀ q, InRange (stackBelow m 80) 80 q →
      InRange (rspOf m - BitVec.ofNat 64 (S + 80)) (S + 80 + 8) q := by
    intro q hq
    rw [Sym.inRange_iff (by omega)] at hq
    rw [Sym.inRange_iff (by rw [KeccakGkr.toNat_sub_of_le hT]; omega), KeccakGkr.toNat_sub_of_le hT]
    omega
  have hk2 : Kept m.dmem st2.data.dmem := by
    have := hm2'.kept_ro hwf2
    rwa [show env2.mem0 = m.dmem from hd1] at this
  have hs2 : SameOutside m.dmem st2.data.dmem (InRange (stackBelow m 80) 80) :=
    fun p hp ↦ (hm2'.get?_mem0_ro hwf2 fun h ↦ hp (hW p h)).trans
      (by show st1.data.dmem.get? p = _; rw [hd1])
  have hrt2 : RtPre rt S σ st2.data := RtPre.of_push hrt hr2 hk2 hs2
  obtain ⟨hom, honw, hoown, hogot, hoap⟩ := hout
  have hr2N : (rspOf st2.data).toNat = (rspOf m).toNat - 80 := by
    rw [hr2, KeccakGkr.toNat_sub_of_le (by omega)]
  have hoapN : (reg m .rdi).toNat + errBytes ≤ (rspOf m).toNat - (S + 80) ∨
      (rspOf m).toNat + 8 ≤ (reg m .rdi).toNat := by
    unfold Apart at hoap
    rw [KeccakGkr.toNat_sub_of_le hT] at hoap
    omega
  -- The program's sites, read off the `Mem`'s program pointer.
  obtain ⟨pp, hppW, hppS⟩ := hsites
  have hrsi' : reg st2.data .rsi = pp := by
    show st2.data.regs.get64 .rsi = _
    rw [hm2'.regs .rsi _ hrsi2]
    show env2.load 1 728 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf st1.data.dmem (ma + BitVec.ofNat 64 728) 8) = _
    rw [hd1, hppW.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- The sites' bytes are among `R`: none of the runtime's, off the call's stack.
  have hso : SitesOff σ m (S + 80) pp := fun q hq ↦
    let h := hR q ((hppS m.dmem fun _ _ ↦ rfl).2 q hq); ⟨h.1, h.2.2.2.2.1⟩
  obtain ⟨hfc, hso2, hec2⟩ := Closure20.errNew_frame80 hT htop hrt.2.2.2.1 hr2 hs2 hso hec
  have hpre2 : ErrNewPre rt S σ st2.data := by
    refine ⟨hrt2, hm2'.df.trans (hm1.df.trans P.df), by rw [hr2N]; have := P.align; omega, ?_, ?_,
      by rw [hrcx']; exact hfc, ?_, ?_, by rw [hrsi']; exact hso2, hec2⟩
    · rw [hrdi']
      refine ⟨fun i hi ↦ hk2 _ (hom i hi), honw, hoown, hogot, ?_⟩
      unfold Apart
      rw [KeccakGkr.toNat_sub_of_le (by omega : S ≤ (rspOf st2.data).toNat), hr2N]
      omega
    · rw [hrcx']
      intro i hi
      unfold faultBytes at hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk2 _ (hst.2.2 (8 + i) (by omega))
    · rw [hrcx', hrdi']
      unfold Apart
      rw [KeccakGkr.toNat_add_of_lt (by omega), hbN]
      unfold faultBytes errBytes at *
      omega
    · rw [hrsi']
      exact (hppS _ fun q hq ↦ hs2 q fun h ↦ (hR q hq).2.2.2.2.1 (hin q h)).1
  have hbare (hb : ProgramIs B m.dmem ma) : B st2.data.dmem (reg st2.data .rsi) := by
    rw [hrsi']
    exact hB (hb pp hppW) fun q hq ↦ hs2 q fun h ↦ (hR q ((hppS m.dmem fun _ _ ↦ rfl).2 q hq)).2.2.2.2.1 (hin q h)
  refine (SpecOrFail.at (he σ) st2.data).leaf (env := env2) hpc2 hpre2
    (fun st3 hpc3 hrsp3 hQ ↦ ?_) (fun st h ↦ .done _ (.inr (h.imp fun h0 hb ↦ h0 (hbare hb))))
  obtain ⟨hdf3, σ', eb, hpost, hno', hnew, hswap, hhand, -⟩ := hQ
  /- The return. -/
  let env3 : Env := frameEnv m st3.data 80 []
  have hwf3 : env3.WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hpost.1.2 _ (fun h ↦ h.elim (hrt.2.2.2.1 _ (by
        have hi' : i < 88 := hi
        show scratchRet m (S + 80) (stackBelow m 80 + BitVec.ofNat 64 i)
        rw [scratchRet_iff hT htop, KeccakGkr.toNat_add_of_lt (by omega), hbN]; omega)) id)
        (hk2 _ (hst.2.2 i hi)), frame_noWrap hst⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm3 : Match env3 retS st3.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st3.data = stackBelow m 80 + BitVec.ofInt 64 8
    rw [hrsp3, hr2]
    rfl
  -- The return address at the entry's RSP survives the call.
  have hsame : ∀ j < 8, st3.data.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 j) := by
    intro j hj
    have hpN : (rspOf m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat + j :=
      KeccakGkr.toNat_add_of_lt (by omega)
    have hmap : (m.dmem.get? (rspOf m + BitVec.ofNat 64 j)).isSome := by
      have := hst.2.2 (80 + j) (by omega)
      rwa [← hsb, frame_add] at this
    rw [hpost.2.2.2.1 _ ?_, hs2 _ ?_]
    · rw [Sym.inRange_iff (by omega), hbN, hpN]
      omega
    · rintro (h | h | h | h)
      · exact hrt.2.2.2.1 _ (by rw [scratchRet_iff hT htop, hpN]; omega) h
      · rw [scratch_iff (by omega), hpN, hr2N] at h
        omega
      · rw [hrdi', Sym.inRange_iff honw, hpN] at h
        unfold errBytes at *
        omega
      · exact not_isNone_of_isSome (hk2 _ hmap) h
  refine walk_then hp wRet hwf3.toWFRo ⟨trivial, trivial⟩ hpc3 hm3 ⟨?_, trivial⟩
  rintro st4 ⟨hm4, -, hpc4⟩
  obtain ⟨hmem4, hrsp4⟩ := ret_leaf
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf3 hmem4
  refine .done _ (.inl ⟨?_, ?_, ?_⟩)
  · rw [hpc4]
    exact load_ret hst hsame
  · show st4.data.regs.get64 .rsp = _
    rw [hm4.regs .rsp _ hrsp4]
    exact frame_rsp 80 8
  -- The run's effect: the frame's writes, then the call's.
  have hF2 : Frame rt σ σ (InRange (stackBelow m 80) 80) (fun _ ↦ False) m st2.data :=
    Frame.of_writes hrt hk2 hs2 hin
  have hF : Frame rt σ σ' (scratch m (S + 80)) (InRange (reg m .rdi) errBytes) m st4.data :=
    ((hF2.trans (Frame.of_post hpost)).congr hd4).mono
      (fun p h ↦ by
        rw [scratch_iff hT]
        rcases h with h | h
        · rw [Sym.inRange_iff (by omega), hbN] at h
          omega
        · rw [scratch_iff (by omega), hr2N] at h
          omega)
      fun p h ↦ by
        rcases h with h | h
        · exact h.elim
        · rwa [hrdi'] at h
  have hsv12 := Word.saved_ro hm2 hm2' hwf2 rfl mid_keeps
  have hsv34 := Word.saved_ro hm3 hm4 hwf3.toWFRo rfl ret_keeps
  have hsv : SavedOff σ.own m st4.data :=
    ⟨fun r hr ↦ (hsv34.1 r hr).trans ((hpost.1.1 r hr).trans ((hsv12.1 r hr).trans
      (hsv01.1 r hr))), fun p ho h ↦ by
      rw [hd4]; exact hpost.1.2 _ (fun h ↦ ho (h.resolve_right id)) (hk2 _ h)⟩
  -- The fault's tag, `0`, at the fault's first 4 bytes.
  have h0 := hm2'.bytesAt_write (r := 0) (o := 8) (n := 4) (b := stackBelow m 80) (sz := 88) rfl
    (by omega) (v := .lit 0) fun i hi ↦ by interval_cases i <;> assumption
  -- The pc, the `Mem`'s `u32` at `764`.
  have hpcW : WordAt m.dmem (ma + 764#64) 4 (u32Arg st2.data .rdx) := by
    have hrdx' : reg st2.data .rdx = BitVec.ofNat 64 (wordOf m.dmem (ma + 764#64) 4) := by
      show st2.data.regs.get64 .rdx = _
      rw [hm2'.regs .rdx _ hrdx2]
      show env2.load 1 764 4 = _
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
      show BitVec.ofNat 64 (wordOf st1.data.dmem (ma + BitVec.ofNat 64 764) 4) = _
      rw [hd1]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have := hmaM (764 + i) (by unfold memBytes; omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    · have hlt := WalkNext.wordOf4_lt m.dmem (ma + 764#64)
      unfold u32Arg
      rw [hrdx', BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
  refine ⟨eb, MemCallPost.of_keep P (H.out_off honw (fun r hr ↦ (hreg r hr).1) hemp hoff) hF hsv
    ((hm4.df).trans hdf3) (by rw [← hrdi']; exact hno') hswap ?_ ⟨fun i ↦ st2.data.dmem.get?
      (reg st2.data .rcx + BitVec.ofNat 64 i), u32Arg st2.data .rdx, ?_, hpcW, ?_, ?_⟩⟩
  · intro b hb
    obtain ⟨h1, h2, h3⟩ := hhand b hb
    refine ⟨hd4 ▸ h1, h2, fun i hi ↦ ?_⟩
    obtain ⟨ho, hno, -⟩ := h3 i hi
    have hold : σ.own (b.1 + BitVec.ofNat 64 i) ∨
        (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ False :=
      ho.imp_right (Or.imp_left (isNone_of_kept hk2))
    refine ⟨hold, hno, fun hsr ↦ ?_⟩
    rcases hold with h | h | h
    · exact hrt.2.2.2.1 _ hsr h
    · have := hrt.1.2.2 _ hsr
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      exact not_isNone_of_isSome this h
    · exact h
  · rw [hd4, ← hrdi']
    exact hnew
  · intro i hi
    show st2.data.dmem.get? (reg st2.data .rcx + BitVec.ofNat 64 i) = some 0
    rw [hrcx', h0 i (by simp; omega)]
    interval_cases i <;> simp [Sym.eval, Sym.byteOf]
  refine ⟨?_, ?_⟩
  · -- The error's block is new: its first byte was the runtime's or unmapped, none of a block's.
    intro b hb hbm
    have hpos : 0 < b.2 := by
      obtain ⟨cap, ptr, -, -, -, heb, -⟩ := hnew
      rcases heb with ⟨-, rfl⟩ | ⟨hc, rfl⟩
      · cases hb
      · rw [List.mem_singleton.mp hb]; exact Nat.pos_of_ne_zero hc
    have h0 := Hints.inRange_off0 (b := b.1) hpos
    obtain ⟨-, hmap, -⟩ := H.live b hbm
    rcases ((hhand b hb).2.2 0 hpos).1 with ho | hu | hf
    · exact H.notOwned _ ⟨b, List.mem_cons_of_mem _ hbm, h0⟩ ho
    · exact not_isNone_of_isSome (hk2 _ (hmap 0 hpos)) hu
    · exact hf
  · -- `TABLE`'s `Once` word: `TABLE`'s bytes, which the call does not write.
    intro w hw
    refine ProverAsm.Runtime.WordAt.of_agree hw fun i hi ↦ ?_
    have hin : InRange (addrOf Hints.tableLabel) Hints.tableBytes
        (addrOf Hints.tableLabel + BitVec.ofNat 64 Hints.onceOff + BitVec.ofNat 64 i) :=
      Hints.inRange_sub (o := Hints.onceOff) (N := 4) (by decide) (Hints.inRange_off0 hi)
    obtain ⟨ho, hsr, hmap⟩ := P.foot_ok (.inr (.inl hin))
    refine hF.get_eq ho (fun hs ↦ hsr ?_) (fun hq ↦ ?_) hmap
    · unfold scratch at hs
      unfold scratchRet
      unfold InRange at hs ⊢
      omega
    · exact (H.out_off honw (fun r hr ↦ (hreg r hr).1) hemp hoff _ hq).2 (.inl hin)

/-- **`Mem::conflict` meets `MemConflictBareSpec`**, from `ExecError::new`'s contract. -/
public theorem memConflict_spec (hp : Placed code k) {rt : Runtime} {S : Nat}
    (he : ExecErrorNewBareSpec rt S) : MemConflictBareSpec rt (S + 80) :=
  memConflict_specOf hp SitesShort.of_foot he

end

/-- info: 'ProverX64V3Clmul.Execute.WalkMem.Conflict.memConflict_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memConflict_spec

end ProverX64V3Clmul.Execute.WalkMem.Conflict
