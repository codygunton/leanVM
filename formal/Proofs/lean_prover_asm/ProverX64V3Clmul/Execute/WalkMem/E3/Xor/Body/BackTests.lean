module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackKit
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the back-solve's tests

`testsOk`: from `3342` the walks `tW0`, `tWc`, `tWa`, `tWn`, `tWb` (`Body.BackWalks`) reach the
first read at its cover test (`5400`) with nothing changed and the model's back-solve skipped
(`runArith_xor`, `runArith_mul`), or `Mul`'s back-solve (`5384`, `AtSolve`), or a stop (a page
past the table). Between the cuts the machine keeps `TBase`: the loop at `s0`, RAX `used`, RBP and
R14 `aa`, R13 `ab`, the tag, `ac` at `112(%rsp)` and `128(%rsp)`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (pageCells)
open ProverX64V3Clmul.Execute.WalkMem.E3 (cellEx pageS_eval entry_eval)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (rsp_R reg_ma reg_kept)
open ProverAsm.Model.Execute (Op maxCells Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {isXor : Bool}
  {a b cc : Nat}

/-- **Between the tests**, the loop at the entry's `s0`: RAX `used`, RBP and R14 `aa`, R13 `ab`, the
tag, `ac` at `112(%rsp)` and `128(%rsp)`. -/
structure TBase (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool) (a b cc : Nat)
    (m : MachineData) : Prop where
  run : XRun c s0 L m0 s0 m
  op : XOp c s0 isXor a b cc
  rax : reg m .rax = BitVec.ofNat 64 s0.mem.used
  rbp : reg m .rbp = BitVec.ofNat 64 (s0.r.fp + a)
  r14 : reg m .r14 = BitVec.ofNat 64 (s0.r.fp + a)
  r13 : reg m .r13 = BitVec.ofNat 64 (s0.r.fp + b)
  tag : TagR15 isXor m
  c128 : WordAt m.dmem (c.slot 128) 8 (s0.r.fp + cc)
  c112 : WordAt m.dmem (c.slot 112) 8 (s0.r.fp + cc)

section
variable {m : MachineData}

theorem TBase.ltA (h : TBase c s0 L m0 isXor a b cc m) : s0.r.fp + a < 2 ^ 32 := by
  have := h.op.ltA; have : maxCells = 2 ^ 28 := rfl; omega

theorem TBase.ltB (h : TBase c s0 L m0 isXor a b cc m) : s0.r.fp + b < 2 ^ 32 := by
  have := h.op.ltB; have : maxCells = 2 ^ 28 := rfl; omega

theorem TBase.ltC (h : TBase c s0 L m0 isXor a b cc m) : s0.r.fp + cc < 2 ^ 32 := by
  have := h.op.ltC; have : maxCells = 2 ^ 28 := rfl; omega

theorem TBase.used64 (h : TBase c s0 L m0 isXor a b cc m) : s0.mem.used < 2 ^ 64 := by
  have := E1.wordAt_lt h.run.on.held.mem.mem.used; simpa using this

/-- **`TBase` carried** to `m'`: the cut carried, the tests' registers kept, `ac`'s words kept. -/
theorem TBase.next (h : TBase c s0 L m0 isXor a b cc m) {m' : MachineData}
    (hx : XRun c s0 L m0 s0 m') (hk : ∀ x ∈ keepT, reg m' x = reg m x)
    (h128 : WordAt m'.dmem (c.slot 128) 8 (s0.r.fp + cc))
    (h112 : WordAt m'.dmem (c.slot 112) 8 (s0.r.fp + cc)) : TBase c s0 L m0 isXor a b cc m' where
  run := hx
  op := h.op
  rax := (hk .rax (by simp [keepT])).trans h.rax
  rbp := (hk .rbp (by simp [keepT])).trans h.rbp
  r14 := (hk .r14 (by simp [keepT])).trans h.r14
  r13 := (hk .r13 (by simp [keepT])).trans h.r13
  tag := by unfold TagR15; rw [hk .r15 (by simp [keepT])]; exact h.tag
  c128 := h128
  c112 := h112

/-- **A quiet leaf** (nothing written, RSP `R`, the tests' registers kept) carries `TBase`. -/
theorem TBase.quiet (h0 : On c s0 L m0) (h : TBase c s0 L m0 isXor a b cc m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    {m' : MachineData} (hm : Match (c.env m ex ro ret) S m') (hmem : S.mem = [])
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hk : ∀ x ∈ keepT, S.reg x = some (.reg x)) :
    TBase c s0 L m0 isXor a b cc m' ∧ m'.dmem = m.dmem := by
  have hd : m'.dmem = m.dmem := hm.dmem_eq_ro hwf hmem
  refine ⟨h.next (h.run.same h0 hd (rsp_R hm hrsp) hm.df) (fun x hx ↦ reg_kept hm (hk x hx))
    (by rw [hd]; exact h.c128) (by rw [hd]; exact h.c112), hd⟩

/-- **A leaf that wrote `96(%rsp)`'s `u32`** (`lim96`, the cell walks' read-only `5`, `6`) carries
`TBase`. -/
theorem TBase.w96 (h0 : On c s0 L m0) (h : TBase c s0 L m0 isXor a b cc m) {x : Nat}
    {ret : BitVec 64} (hwf : (tenv c m s0 x ret).WFRo) {S : SState} {m' : MachineData}
    (hm : Match (tenv c m s0 x ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hw : writesWithin S lim96 = true) (hk : ∀ x ∈ keepT, S.reg x = some (.reg x)) :
    TBase c s0 L m0 isXor a b cc m' := by
  obtain ⟨hx, keep⟩ := h.run.slotLeaf h0 hwf hm hrsp hw slotFree_lim0.2 (by decide) (by decide)
  exact h.next hx (fun x hx ↦ reg_kept hm (hk x hx)) (keep (by decide) (by decide) (by decide) h.c128)
    (keep (by decide) (by decide) (by decide) h.c112)

end

/-! ## The model past the tests -/

omit [Host] in
theorem solved_xor (hop : XOp c s0 true a b cc) (hcnt : s0.mem.CountsLe) :
    Solved s0 true a b cc s0.mem :=
  ⟨runArith_xor _ _ _ _ _ hop.ltA hop.ltB hop.ltC, hcnt, rfl, hop.reads⟩

omit [Host] in
theorem solved_mul (hop : XOp c s0 false a b cc) (hcnt : s0.mem.CountsLe)
    (h : s0.mem.isWritten (s0.r.fp + cc) = true →
      s0.mem.isWritten (s0.r.fp + a) = s0.mem.isWritten (s0.r.fp + b)) :
    Solved s0 false a b cc s0.mem :=
  ⟨runArith_mul _ _ _ _ _ hop.ltA hop.ltB hop.ltC h, hcnt, rfl, hop.reads⟩

/-- **At `5400` with nothing changed**: the first read at its cover test. -/
theorem TBase.reads {m : MachineData} (h : TBase c s0 L m0 isXor a b cc m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 5400)) (hd : st.data = m)
    (h12 : reg m .r12 = BitVec.ofNat 64 (s0.r.fp + b)) (hsol : Solved s0 isXor a b cc s0.mem) :
    ∃ s, ReadsAt k s0 a s st ∧ AtReads c s0 L m0 isXor a b cc s st.data := by
  subst hd
  exact ⟨s0, .inl ⟨hpc, h.rax⟩, h.run, h.op, ⟨rfl, rfl, rfl, rfl, rfl⟩, hsol, h.rbp, h.r14, h12,
    h.r13, h.tag, h.c128, h.c112⟩

/-! ## The walks -/

/-- What the tests reach. -/
def TPost (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool) (a b cc : Nat)
    (st' : MachineState) : Prop :=
  (∃ s, ReadsAt k s0 a s st' ∧ AtReads c s0 L m0 isXor a b cc s st'.data) ∨
    (isXor = false ∧ st'.pc = Host.addrOf (k + 5384) ∧ AtSolve c s0 L m0 a b cc st'.data) ∨
    AllocAbort st'

/-- A machine at `k + i` is the machine `⟨st.data, k + i⟩`. -/
theorem ev_at {R : MachineState → Prop} {st : MachineState} {i : Nat}
    (hpc : st.pc = Host.addrOf (k + i))
    (h : Eventually (step1 Host.exe) R ⟨st.data, Host.addrOf (k + i)⟩) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  change pc = _ at hpc
  subst hpc
  exact h

/-- RCX `ac`'s page, RDX its offset there. -/
def CellRegs (s0 : LS) (cc : Nat) (m : MachineData) : Prop :=
  reg m .rcx = s0.hm.pg ((s0.r.fp + cc) / pageCells) ∧
    reg m .rdx = BitVec.ofNat 64 (SegRun.cellBytes * ((s0.r.fp + cc) % pageCells))

omit [Host] in
/-- `CellRegs` past a leaf that kept RCX and RDX. -/
theorem CellRegs.next {m m' : MachineData} (h : CellRegs s0 cc m)
    (hk : ∀ x ∈ keepC, reg m' x = reg m x) : CellRegs s0 cc m' :=
  ⟨(hk .rcx (by simp [keepC])).trans h.1, (hk .rdx (by simp [keepC])).trans h.2⟩

/-- **`ab`'s state byte** (`tWb`, 5364): `ac` written, `ab` covered and in R12, R8B `aa`'s bit. -/
theorem tests_b (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {m : MachineData}
    (h : TBase c s0 L m0 false a b cc m) (hcnt : s0.mem.CountsLe)
    (hwc : s0.mem.isWritten (s0.r.fp + cc) = true) (hlt : s0.r.fp + b < s0.mem.used)
    (h12 : reg m .r12 = BitVec.ofNat 64 (s0.r.fp + b)) (hrdi : reg m .rdi = s0.hm.pt.ptr)
    (hrsi : reg m .rsi = BitVec.ofNat 64 s0.mem.pages) (hC : CellRegs s0 cc m)
    (h8 : (reg m .r8).setWidth 8 =
      if s0.mem.isWritten (s0.r.fp + a) then 1#8 else 0#8) :
    Eventually (step1 Host.exe) (TPost c k s0 L m0 false a b cc) ⟨m, Host.addrOf (k + 5364)⟩ := by
  have hon := h.run.on
  have H := hon.held
  set ret := (Host.addrOf (k + 8090)).toBitVec
  set env := tenv c m s0 (s0.r.fp + b) ret with henv
  have hptr : env.load 2 8 8 = s0.hm.pt.ptr :=
    (E3.mem_load (o := 8) H.mem.mem.pages.hdr.2).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  obtain ⟨hwf, hm⟩ := hon.tcell hlt h12 ret (E := E4.Deref.entryOf (.reg .r12))
    (entry_eval hptr (pageR_eval h12 h.ltB)) (regs := [(.rdi, .load 2 8 8)])
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      exact hrdi.trans hptr.symm)
  replace hm : Match env sTb m := hm
  have hwb : wrC.eval env = s0.mem.isWritten (s0.r.fp + b) := hon.tcell_wr hlt ret
  have hsame := same_eval (env := env) h8 hwb
  obtain ⟨hL, hmem1, hw2, h96, h8'⟩ := tWb_leaves
  have hrspL : ∀ S ∈ [tWb.S1, tWb.S2], S.reg .rsp = some (.ptr 0 8) := fun S hS ↦ (hL S hS).1
  have hrdiL : ∀ S ∈ [tWb.S1, tWb.S2], S.reg .rdi = some (.load 2 8 8) := fun S hS ↦ (hL S hS).2.1
  have hkL : ∀ S ∈ [tWb.S1, tWb.S2], ∀ x ∈ Reg64.r12 :: keepC ++ keepT, S.reg x = some (.reg x) :=
    fun S hS ↦ (hL S hS).2.2
  have hkT : ∀ S ∈ [tWb.S1, tWb.S2], ∀ x ∈ keepT, S.reg x = some (.reg x) := fun S hS x hx ↦
    hkL S hS x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  refine walk_then (st := ⟨m, _⟩) hpl tWb hwf ⟨rfl, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st ⟨_, hc, _⟩ ↦ (hon.page_deadR hc.1 (b := .reg .rsi) (Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe) (pageR_eval h12 h.ltB) hrsi).elim, fun st ⟨hm', hc, hpc⟩ ↦ ?_,
      fun st ⟨hm', hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `5400`: the two equally written.
    have he : s0.mem.isWritten (s0.r.fp + a) = s0.mem.isWritten (s0.r.fp + b) := by
      have := hsame.symm.trans hc.1
      simpa using this
    obtain ⟨hT, -⟩ := h.quiet h0 hwf hm' hmem1 (hrspL _ (by simp)) (hkT _ (by simp))
    exact .done _ (.inl (hT.reads hpc rfl
      ((reg_kept hm' (hkL _ (by simp) .r12 (by simp))).trans h12)
      (solved_mul hT.op hcnt fun _ ↦ he)))
  · -- `5384`: exactly one written.
    have hne : s0.mem.isWritten (s0.r.fp + a) ≠ s0.mem.isWritten (s0.r.fp + b) := by
      have := hsame.symm.trans hc.1
      simpa using this
    have hT := h.w96 h0 hwf hm' (hrspL _ (by simp)) hw2 (hkT _ (by simp))
    have haw := aWr_eval (env := env) h8
    have hb32 := h.ltB
    have ha32 := h.ltA
    have hkn : (Sym.ite aWrC (.un .trunc .W32 (.reg .r14)) (.un .trunc .W32 (.reg .r13))).eval env =
        BitVec.ofNat 64 (knownOf s0.mem (s0.r.fp + a) (s0.r.fp + b)) := by
      show (if aWrC.eval env then _ else _) = _
      rw [haw, knownOf]
      split
      · exact trunc_eval h.r14 ha32
      · exact trunc_eval h.r13 hb32
    have hun : (Sym.un .trunc .W32 (.ite aWrC (.un .trunc .W32 (.reg .r13))
        (.un .trunc .W32 (.reg .r14)))).eval env =
        BitVec.ofNat 64 (unknownOf s0.mem (s0.r.fp + a) (s0.r.fp + b)) := by
      have hlt' : unknownOf s0.mem (s0.r.fp + a) (s0.r.fp + b) < 2 ^ 32 := by
        unfold unknownOf; split <;> omega
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (if aWrC.eval env then _ else _)).toNat = _
      rw [haw, unknownOf]
      split
      · rw [show (Sym.un .trunc .W32 (.reg .r13)).eval env = _ from trunc_eval h.r13 hb32]
        simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      · rw [show (Sym.un .trunc .W32 (.reg .r14)).eval env = _ from trunc_eval h.r14 ha32]
        simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
    refine .done _ (.inr (.inl ⟨rfl, hpc, ?_⟩))
    exact ⟨hT.run, hT.op, hwc, hne, (hm'.regs .r8 _ h8').trans hkn,
      spill4 hm' (o := 96) (by decide) h96 hun (by unfold unknownOf; split <;> omega),
      hT.rax, (reg_kept hm' (hkT _ (by simp) .rsi (by simp [keepT]))).trans hrsi,
      (hm'.regs .rdi _ (hrdiL _ (by simp))).trans hptr,
      (reg_kept hm' (hkL _ (by simp) .rcx (by simp [keepC]))).trans hC.1,
      (reg_kept hm' (hkL _ (by simp) .rdx (by simp [keepC]))).trans hC.2, hT.rbp, hT.r14,
      (reg_kept hm' (hkL _ (by simp) .r12 (by simp))).trans h12, hT.r13, hT.tag, hT.c128,
      hT.c112⟩

/-- **`aa` not covered** (`tWn`, 5359): `ac` written, `used ≤ aa`. -/
theorem tests_n (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {m : MachineData}
    (h : TBase c s0 L m0 false a b cc m) (hcnt : s0.mem.CountsLe)
    (hwc : s0.mem.isWritten (s0.r.fp + cc) = true) (hge : s0.mem.used ≤ s0.r.fp + a)
    (h11 : reg m .r11 = BitVec.ofNat 64 (s0.r.fp + b)) (hrdi : reg m .rdi = s0.hm.pt.ptr)
    (hrsi : reg m .rsi = BitVec.ofNat 64 s0.mem.pages) (hC : CellRegs s0 cc m) :
    Eventually (step1 Host.exe) (TPost c k s0 L m0 false a b cc) ⟨m, Host.addrOf (k + 5359)⟩ := by
  have hon := h.run.on
  set env := c.env m [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone m := hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hle := leC_eval (env := env) (x := .reg .rax) (y := .reg .r11) h.rax h11 h.used64
    (by have := h.ltB; omega)
  have hwa : s0.mem.isWritten (s0.r.fp + a) = false := isWritten_ge hge
  obtain ⟨hL, h8⟩ := tWn_leaves
  have hkT : ∀ S ∈ [tWn.S0, tWn.S1], ∀ x ∈ keepT, S.reg x = some (.reg x) := fun S hS x hx ↦
    (hL S hS).2.2.2 x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  have hkR : ∀ S ∈ [tWn.S0, tWn.S1], ∀ x ∈ Reg64.rdi :: keepC, S.reg x = some (.reg x) :=
    fun S hS x hx ↦ (hL S hS).2.2.2 x (by
      simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto)
  refine walk_then (st := ⟨m, _⟩) hpl tWn hwf ⟨trivial, trivial, trivial⟩ rfl hm
    ⟨fun st ⟨hm', hc, hpc⟩ ↦ ?_, fun st ⟨hm', hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `5400`: neither operand written.
    have hgeB : s0.mem.used ≤ s0.r.fp + b := by
      have := hle.symm.trans hc.1; simpa using this
    obtain ⟨hT, -⟩ := h.quiet h0 hwf hm' (hL _ (by simp)).1 (hL _ (by simp)).2.1 (hkT _ (by simp))
    exact .done _ (.inl (hT.reads hpc rfl ((hm'.regs .r12 _ (hL _ (by simp)).2.2.1).trans h11)
      (solved_mul hT.op hcnt fun _ ↦ by rw [hwa, isWritten_ge hgeB])))
  · -- `5364`: `ab` covered, R8 zero.
    have hltB : s0.r.fp + b < s0.mem.used := by
      have := hle.symm.trans hc.1; simpa using this
    obtain ⟨hT, -⟩ := h.quiet h0 hwf hm' (hL _ (by simp)).1 (hL _ (by simp)).2.1 (hkT _ (by simp))
    refine ev_at hpc <| tests_b hpl h0 hT hcnt hwc hltB ((hm'.regs .r12 _ (hL _ (by simp)).2.2.1).trans h11)
      ((reg_kept hm' (hkR _ (by simp) .rdi (by simp))).trans hrdi)
      ((reg_kept hm' (hkT _ (by simp) .rsi (by simp [keepT]))).trans hrsi)
      (hC.next fun x hx ↦ reg_kept hm' (hkR _ (by simp) x (List.mem_cons_of_mem _ hx))) ?_
    rw [show reg st.data .r8 = _ from hm'.regs .r8 _ h8, hwa]
    rfl

/-- **`aa`'s state byte** (`tWa`, 3369): `ac` written, `aa` covered. -/
theorem tests_a (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {m : MachineData}
    (h : TBase c s0 L m0 false a b cc m) (hcnt : s0.mem.CountsLe)
    (hwc : s0.mem.isWritten (s0.r.fp + cc) = true) (hlt : s0.r.fp + a < s0.mem.used)
    (h11 : reg m .r11 = BitVec.ofNat 64 (s0.r.fp + b)) (hrdi : reg m .rdi = s0.hm.pt.ptr)
    (hrsi : reg m .rsi = BitVec.ofNat 64 s0.mem.pages) (hC : CellRegs s0 cc m) :
    Eventually (step1 Host.exe) (TPost c k s0 L m0 false a b cc) ⟨m, Host.addrOf (k + 3369)⟩ := by
  have hon := h.run.on
  have H := hon.held
  set ret := (Host.addrOf (k + 8090)).toBitVec
  set env := tenv c m s0 (s0.r.fp + a) ret with henv
  have hptr : env.load 2 8 8 = s0.hm.pt.ptr :=
    (E3.mem_load (o := 8) H.mem.mem.pages.hdr.2).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  obtain ⟨hwf, hm⟩ := hon.tcell hlt h.rbp ret (E := E4.Deref.entryOf (.un .trunc .W32 (.reg .rbp)))
    (entry_eval hptr (pageS_eval (env := env) h.rbp h.ltA)) (regs := [(.rdi, .load 2 8 8)])
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      exact hrdi.trans hptr.symm)
  replace hm : Match env sTa m := hm
  have hwa : wrZC.eval env = s0.mem.isWritten (s0.r.fp + a) := hon.tcell_wrZ hlt ret
  have hgt := gtC_eval (env := env) (x := .reg .rax) (y := .reg .r11) h.rax h11 h.used64
    (by have := h.ltB; omega)
  obtain ⟨hL, hmem1, h81, hw2, h96, h82⟩ := tWa_leaves
  have hkT : ∀ S ∈ [tWa.S1, tWa.S2], ∀ x ∈ keepT, S.reg x = some (.reg x) := fun S hS x hx ↦
    (hL S hS).2.2.2 x (List.mem_append_right _ hx)
  have hkC : ∀ S ∈ [tWa.S1, tWa.S2], ∀ x ∈ keepC, S.reg x = some (.reg x) := fun S hS x hx ↦
    (hL S hS).2.2.2 x (List.mem_append_left _ hx)
  refine walk_then (st := ⟨m, _⟩) hpl tWa hwf ⟨rfl, trivial, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st ⟨_, hc, _⟩ ↦ (hon.page_deadR hc.1 (b := .reg .rsi) (Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe)
        (pageS_eval (env := env) h.rbp h.ltA) hrsi).elim,
      fun st ⟨hm', hc, hpc⟩ ↦ ?_, fun st ⟨hm', hc, hpc⟩ ↦ ?_, fun st ⟨hm', hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `5364`: `ab` covered.
    have hltB : s0.r.fp + b < s0.mem.used := by
      have := hgt.symm.trans hc.1; simpa using this
    obtain ⟨hT, -⟩ := h.quiet h0 hwf hm' hmem1 (hL _ (by simp)).1 (hkT _ (by simp))
    refine ev_at hpc <| tests_b hpl h0 hT hcnt hwc hltB ((hm'.regs .r12 _ (hL _ (by simp)).2.1).trans h11)
      ((hm'.regs .rdi _ (hL _ (by simp)).2.2.1).trans hptr)
      ((reg_kept hm' (hkT _ (by simp) .rsi (by simp [keepT]))).trans hrsi)
      (hC.next fun x hx ↦ reg_kept hm' (hkC _ (by simp) x hx)) ?_
    rw [show reg st.data .r8 = _ from hm'.regs .r8 _ h81, seteS_low, hwa]
  · -- `5384`: `aa` written, `ab` not covered.
    have hgeB : s0.mem.used ≤ s0.r.fp + b := by
      have := hgt.symm.trans hc.2.1; simp at this; omega
    have hwa' : s0.mem.isWritten (s0.r.fp + a) = true := hwa.symm.trans hc.1
    have hwb : s0.mem.isWritten (s0.r.fp + b) = false := isWritten_ge hgeB
    have hT := h.w96 h0 hwf hm' (hL _ (by simp)).1 hw2 (hkT _ (by simp))
    refine .done _ (.inr (.inl ⟨rfl, hpc, ?_⟩))
    have hkn : knownOf s0.mem (s0.r.fp + a) (s0.r.fp + b) = s0.r.fp + a := by simp [knownOf, hwa']
    have hun : unknownOf s0.mem (s0.r.fp + a) (s0.r.fp + b) = s0.r.fp + b := by
      simp [unknownOf, hwa']
    exact ⟨hT.run, hT.op, hwc, by rw [hwa', hwb]; decide,
      by rw [hkn]; exact (hm'.regs .r8 _ h82).trans h.rbp,
      by rw [hun]; exact spill4 hm' (o := 96) (by decide) h96 (trunc_eval h.r13 h.ltB) h.ltB,
      hT.rax, (reg_kept hm' (hkT _ (by simp) .rsi (by simp [keepT]))).trans hrsi,
      (hm'.regs .rdi _ (hL _ (by simp)).2.2.1).trans hptr,
      (reg_kept hm' (hkC _ (by simp) .rcx (by simp [keepC]))).trans hC.1,
      (reg_kept hm' (hkC _ (by simp) .rdx (by simp [keepC]))).trans hC.2, hT.rbp, hT.r14,
      (hm'.regs .r12 _ (hL _ (by simp)).2.1).trans h11, hT.r13, hT.tag, hT.c128, hT.c112⟩
  · -- `5400`: neither written.
    have hgeB : s0.mem.used ≤ s0.r.fp + b := by
      have := hgt.symm.trans hc.2.1; simp at this; omega
    have hwa' : s0.mem.isWritten (s0.r.fp + a) = false := hwa.symm.trans hc.1
    have hT := h.w96 h0 hwf hm' (hL _ (by simp)).1 hw2 (hkT _ (by simp))
    exact .done _ (.inl (hT.reads hpc rfl ((hm'.regs .r12 _ (hL _ (by simp)).2.1).trans h11)
      (solved_mul hT.op hcnt fun _ ↦ by rw [hwa', isWritten_ge hgeB])))

/-- **`ac`'s state byte** (`tWc`, 3361): `Mul`, `ac` covered. -/
theorem tests_c (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {m : MachineData}
    (h : TBase c s0 L m0 false a b cc m) (hcnt : s0.mem.CountsLe)
    (hlt : s0.r.fp + cc < s0.mem.used) (hrcx : reg m .rcx = c.ma)
    (hrsi : reg m .rsi = BitVec.ofNat 64 s0.mem.pages)
    (h12 : reg m .r12 = BitVec.ofNat 64 ((s0.r.fp + cc) / pageCells))
    (h10 : reg m .r10 = BitVec.ofNat 64 (s0.r.fp + cc))
    (h11 : reg m .r11 = BitVec.ofNat 64 (s0.r.fp + b)) :
    Eventually (step1 Host.exe) (TPost c k s0 L m0 false a b cc) ⟨m, Host.addrOf (k + 3361)⟩ := by
  have hon := h.run.on
  have H := hon.held
  set env := tenv c m s0 (s0.r.fp + cc) 0 with henv
  have hptr : env.load 2 8 8 = s0.hm.pt.ptr :=
    (E3.mem_load (o := 8) H.mem.mem.pages.hdr.2).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  obtain ⟨hwf, hm⟩ := hon.tcell hlt h10 0 (E := E4.Deref.entryR12)
    (entry_eval hptr (e := .reg .r12) h12) (regs := [(.rcx, .ptr 2 0)])
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      exact hrcx.trans ((eval_ptr (env := env) (show env.regions[2]? = some (c.ma, memBytes) from rfl)
        0).trans (BitVec.add_zero _)).symm)
  replace hm : Match env sTc m := hm
  have hwc : wrC.eval env = s0.mem.isWritten (s0.r.fp + cc) := hon.tcell_wr hlt 0
  have hle := leC_eval (env := env) (x := .reg .rax) (y := .reg .rbp) h.rax h.rbp h.used64
    (by have := h.ltA; omega)
  obtain ⟨hL, h12', hrdi, hrcx', hrdx'⟩ := tWc_leaves
  have hkT : ∀ S ∈ [tWc.S0, tWc.S1], ∀ x ∈ keepT, S.reg x = some (.reg x) := fun S hS x hx ↦
    (hL S hS).2.2 x (List.mem_cons_of_mem _ hx)
  have hk11 : ∀ S ∈ [tWc.S0, tWc.S1], S.reg .r11 = some (.reg .r11) := fun S hS ↦
    (hL S hS).2.2 .r11 (by simp)
  -- At `3369` and `5359`: RDI the page table, RCX and RDX `ac`'s page and offset.
  have next : ∀ st : MachineState, Match env tWc.S1 st.data →
      TBase c s0 L m0 false a b cc st.data ∧ reg st.data .r11 = BitVec.ofNat 64 (s0.r.fp + b) ∧
        reg st.data .rdi = s0.hm.pt.ptr ∧ reg st.data .rsi = BitVec.ofNat 64 s0.mem.pages ∧
        CellRegs s0 cc st.data := by
    intro st hm'
    obtain ⟨hT, -⟩ := h.quiet h0 hwf hm' (hL _ (by simp)).1 (hL _ (by simp)).2.1 (hkT _ (by simp))
    refine ⟨hT, (reg_kept hm' (hk11 _ (by simp))).trans h11, (hm'.regs .rdi _ hrdi).trans hptr,
      (reg_kept hm' (hkT _ (by simp) .rsi (by simp [keepT]))).trans hrsi,
      (hm'.regs .rcx _ hrcx').trans (hon.tcell_page hlt 0),
      (hm'.regs .rdx _ hrdx').trans (shl5_eval h10)⟩
  refine walk_then (st := ⟨m, _⟩) hpl tWc hwf ⟨trivial, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st ⟨hm', hc, hpc⟩ ↦ ?_, fun st ⟨hm', hc, hpc⟩ ↦ ?_, fun st ⟨hm', hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `5400`: `ac` not written.
    have hnw : s0.mem.isWritten (s0.r.fp + cc) = false := by
      have h1 : (!wrC.eval env) = true := hc.1
      rw [hwc] at h1
      simpa using h1
    obtain ⟨hT, -⟩ := h.quiet h0 hwf hm' (hL _ (by simp)).1 (hL _ (by simp)).2.1 (hkT _ (by simp))
    exact .done _ (.inl (hT.reads hpc rfl ((hm'.regs .r12 _ h12').trans h11)
      (solved_mul hT.op hcnt fun h ↦ by rw [hnw] at h; cases h)))
  · -- `5359`: `ac` written, `aa` not covered.
    have hw : s0.mem.isWritten (s0.r.fp + cc) = true := by
      have h1 : (!wrC.eval env) = false := hc.2.1
      rw [hwc] at h1
      simpa using h1
    have hge : s0.mem.used ≤ s0.r.fp + a := by
      have := hle.symm.trans hc.1; simpa using this
    obtain ⟨hT, h11', hrdi', hrsi', hC⟩ := next st hm'
    exact ev_at hpc <| tests_n hpl h0 hT hcnt hw hge h11' hrdi' hrsi' hC
  · -- `3369`: `ac` written, `aa` covered.
    have hw : s0.mem.isWritten (s0.r.fp + cc) = true := by
      have h1 : (!wrC.eval env) = false := hc.2.1
      rw [hwc] at h1
      simpa using h1
    have hlA : s0.r.fp + a < s0.mem.used := by
      have := hle.symm.trans hc.1; simp at this; omega
    obtain ⟨hT, h11', hrdi', hrsi', hC⟩ := next st hm'
    exact ev_at hpc <| tests_a hpl h0 hT hcnt hw hlA h11' hrdi' hrsi' hC

/-- The op's tag byte, as the dispatch loaded it into R15. -/
theorem tag_of_pre {s : LS} {m : MachineData} (h : OpPre c s L (arithOp isXor a b cc) m) :
    TagR15 isXor m := by
  obtain ⟨ht, -, -⟩ := (c.K.shared_plan _ _ _ _ _ h.on.held.shared).ops s.r.pc h.pcLt
  have hop : c.plan.prog[s.r.pc]'h.pcLt = arithOp isXor a b cc :=
    Option.some.inj ((getElem?_pos c.plan.prog s.r.pc h.pcLt).symm.trans h.op)
  rw [hop] at ht
  obtain ⟨-, -, -, -, h15, -⟩ := h.regs
  have e := wordAt_unique h15 ht
  unfold TagR15
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, e]
  cases isXor <;> rfl

/-- **The entry's cut** (`3342`): the loop at `s0` with the entry's memory. -/
theorem xrun_entry {m : MachineData} (hpre : OpPre c s0 L (arithOp isXor a b cc) m0)
    (hE : EntSt c s0 L m0 m) : XRun c s0 L m0 s0 m where
  on := hE.on
  step := Step.of_fixed hpre.on (fun p hp ↦ by rw [hE.dmem]; exact hp) (W := fun _ ↦ False)
    (fun p _ ↦ by rw [hE.dmem]) (fun _ hp ↦ hp.elim)
  keeps := fun p _ ↦ by rw [hE.dmem]
  pc := by rw [hE.dmem]; exact hpre.iter.1
  program := by rw [hE.dmem]; exact hpre.iter.2.2.2.2.2.1
  steps := by rw [hE.dmem]; exact hpre.iter.2.2.2.1
  count := by rw [hE.dmem]; exact hpre.count

/-- **The tests**: `TestsOk`. -/
theorem testsOk {K : MemWalkKit} {rt : Runtime} {S : Nat} : TestsOk K rt S := by
  intro k hpl c s0 L isXor a b cc m0 st _ _ _ hpre hpc hE ha hb hc h14 h13 h8
  obtain ⟨m, pc⟩ := st
  change pc = _ at hpc
  change EntSt c s0 L m0 m at hE
  change reg m .r14 = _ at h14
  change reg m .r13 = _ at h13
  change reg m .r8 = _ at h8
  subst hpc
  have X0 := xrun_entry hpre hE
  have hon := hE.on
  have H := hon.held
  have hmc : maxCells = 2 ^ 28 := rfl
  have hop : XOp c s0 isXor a b cc := ⟨ha, hb, hc, hpre.ins, hpre.cnt, hpre.readsFit⟩
  have hcnt := hpre.cnt.1
  have ha32 : s0.r.fp + a < 2 ^ 32 := by omega
  have hb32 : s0.r.fp + b < 2 ^ 32 := by omega
  have hc32 : s0.r.fp + cc < 2 ^ 32 := by omega
  have hu64 : s0.mem.used < 2 ^ 64 := by have := E1.wordAt_lt H.mem.mem.used; simpa using this
  have htag : TagR15 isXor m := by
    unfold TagR15; rw [hE.r15]; exact tag_of_pre hpre
  set ret := (Host.addrOf (k + 8090)).toBitVec
  set env := c.env m [] [] ret with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone m := hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hused : env.load 2 736 8 = BitVec.ofNat 64 s0.mem.used := E3.mem_load (o := 736) H.mem.mem.used
  have hc8 : (Sym.un .trunc .W32 (.reg .r8)).eval env = BitVec.ofNat 64 (s0.r.fp + cc) :=
    trunc_eval h8 hc32
  have hle := leC_eval (env := env) (x := .load 2 736 8) (y := .un .trunc .W32 (.reg .r8)) hused hc8
    hu64 (by omega)
  have ht := tag_eval (env := env) htag rfl
  obtain ⟨hL, h12L, hrcx, hrsi, hr12, hr10, hr11⟩ := tW0_leaves
  -- Each leaf but the panic: `TBase`.
  have base : ∀ S ∈ [tW0.S0, tW0.S1, tW0.S3], ∀ st : MachineState, Match env S st.data →
      TBase c s0 L m0 isXor a b cc st.data := by
    intro S hS st hm'
    obtain ⟨hw, hrsp, h136, h120, hbp, hax, hk⟩ := hL S hS
    obtain ⟨hx, -⟩ := X0.slotLeaf hpre.on hwf hm' hrsp hw slotFree_lim0.1 (by decide) (by decide)
    refine ⟨hx, hop, (hm'.regs .rax _ hax).trans hused,
      (hm'.regs .rbp _ hbp).trans (trunc_eval h14 ha32),
      (reg_kept hm' (hk .r14 (by simp))).trans h14, (reg_kept hm' (hk .r13 (by simp))).trans h13,
      by unfold TagR15; rw [reg_kept hm' (hk .r15 (by simp))]; exact htag, ?_, ?_⟩
    · have := E3.Set.spill_word hm' (o := 128) (by decide) h136
      rwa [hc8, E1.toNat_ofNat_lt (by omega)] at this
    · have := E3.Set.spill_word hm' (o := 112) (by decide) h120
      rwa [show (Sym.reg .r8).eval env = _ from h8, E1.toNat_ofNat_lt (by omega)] at this
  refine walk_then (st := ⟨m, _⟩) hpl tW0 hwf ⟨trivial, trivial, rfl, trivial, trivial⟩ rfl hm
    ⟨fun st ⟨hm', hc, hpc⟩ ↦ ?_, fun st ⟨hm', hc, hpc⟩ ↦ ?_,
      fun st ⟨_, hc, _⟩ ↦ (hon.page_dead hc.1 (Nat.lt_of_lt_of_le (Nat.lt_of_not_le (of_decide_eq_false (hle.symm.trans hc.2.1)))
        H.mem.mem.usedLe) (E3.pageS_eval h8 hc32)).elim,
      fun st ⟨hm', hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `5400`: `Xor`.
    have hx : isXor = true := ht.symm.trans hc.1
    subst hx
    have hT := base tW0.S0 (by simp) st hm'
    exact .done _ (.inl (hT.reads hpc rfl
      ((hm'.regs .r12 _ (h12L _ (by simp))).trans (trunc_eval h13 hb32)) (solved_xor hop hcnt)))
  · -- `5400`: `Mul`, `ac` not covered.
    have hx : isXor = false := ht.symm.trans hc.2.1
    subst hx
    have hge : s0.mem.used ≤ s0.r.fp + cc := by
      have := hle.symm.trans hc.1; simpa using this
    have hT := base tW0.S1 (by simp) st hm'
    exact .done _ (.inl (hT.reads hpc rfl
      ((hm'.regs .r12 _ (h12L _ (by simp))).trans (trunc_eval h13 hb32))
      (solved_mul hop hcnt fun h ↦ by rw [isWritten_ge hge] at h; cases h)))
  · -- `3361`: `Mul`, `ac` covered.
    have hx : isXor = false := ht.symm.trans hc.2.2.1
    subst hx
    have hlt : s0.r.fp + cc < s0.mem.used := by
      have := hle.symm.trans hc.2.1; simp at this; omega
    have hT := base tW0.S3 (by simp) st hm'
    have hpages : env.load 2 16 8 = BitVec.ofNat 64 s0.mem.pages :=
      E3.mem_load (o := 16) H.mem.mem.pages.len
    exact ev_at hpc <| tests_c hpl hpre.on hT hcnt hlt (reg_ma hm' hrcx) ((hm'.regs .rsi _ hrsi).trans hpages)
      ((hm'.regs .r12 _ hr12).trans (pageS_eval h8 hc32))
      ((hm'.regs .r10 _ hr10).trans hc8)
      ((hm'.regs .r11 _ hr11).trans (trunc_eval h13 hb32))

end

#guard_axioms testsOk

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
