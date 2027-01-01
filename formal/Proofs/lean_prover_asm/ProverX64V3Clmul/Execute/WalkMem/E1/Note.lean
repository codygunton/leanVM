module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Loop
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Run
public import ProverX64V3Clmul.Execute.WalkMem.E1.Arith
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.IdxProbe
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowEval
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowWalks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowNote
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.LookEval
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s hint handlers (x86-64): calls on the `Mem`'s g-power table

A hint handler's state between its walks is `E2.PutSt` (the loop at `s`, a `Step` from the
handler's entry, the locals kept). From a cut at a `call` whose walk is only the call
(`callLeaf`):

- `PutSt.memCall`: a call on the `Mem` handing out no block, back at the next directive with
  `PutSt` at the callee's `Mem` and the callee-saved registers kept;
- `PutSt.extend`: `GPow::extend(&mut m.g, K)` (RDI `ma + 48`, RSI `K`), `K`'s stride not
  covered: the `Mem` `gGrow K` (`MemExtendSpec`);
- `PutSt.insert`: `Index::insert(&mut m.g.index, g^K, K)` (RDI `ma + 72`, RSI `g^K`, EDX `K`),
  `K` covered and `g^K` not in the index: the `Mem` `gNote K` (`MemNoteSpec`).

`Machine::g_grow` and `Machine::g_note` (`FrameAddress`, `CellAddress`, the `Alloc*` hints) call
these.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open ProverX64V3Clmul.Runtime (FailStop SpecAt)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (u32Arg)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes (callLeaf)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {hl : Bool} {s0 : LS} {L : Nat} {m0 m1 : MachineData}
  {rs : List Reg64}

/-- **A call's walk** (from a cut, `handlerS [] [] [] []`): the return address the only write,
RSP `R - 8`, the registers `kr` kept. -/
def callOk (kr : List Reg64) (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && writesWithin S [(0, 0, 8)] && keepsRegs kr S

/-- **The walk from `j` to a call of `l` returning at `i`**, its state `S` (`callOk kr`). -/
def CallWalk (j : Nat) (l : Label) (i : Nat) (kr : List Reg64) (S : SState) : Prop :=
  run ExecuteMem.code jt [] j (handlerS [] [] [] []) = some [⟨[], S, .call l i⟩] ∧
    callOk kr S = true

omit [Host] in
/-- The `Mem`'s pointer plus `o`, as a walk's `ptr 2 o`. -/
theorem ptr2_add [Kraken.Labels] (m : MachineData) (ex : List Region) (ro : List Nat)
    (ret : BitVec 64) (o : Nat) :
    (Sym.ptr 2 o).eval (c.env m ex ro ret) = c.ma + BitVec.ofNat 64 o := by
  have := eval_ptr (c.env_base_fixed m ex ro ret (j := 2) (r := (c.ma, memBytes)) rfl) o
  simpa using this

/-- **A call on the `Mem` from a hint handler's cut** (`j`, a walk to the call, `CallWalk`): the
callee's contract given the machine at the call (each register the walk's state sets, its value
from the cut), its `Mem` `x'`, no block handed out; at the return `i`, `PutSt` with `x'`, the
registers `kr` (callee-saved) as at the cut. -/
theorem PutSt.memCall (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (h : PutSt c hl s0 L m0 rs m1 s st.data) {kr : List Reg64}
    (hcs : ∀ x ∈ kr, calleeSaved x = true) (hsub : ∀ x ∈ rs, x ∈ kr) {j i : Nat}
    {l : Label} {S : SState} (hw : CallWalk j l i kr S) (hpc : st.pc = Host.addrOf (k + j))
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    {Stp : MachineState → Prop} (hspec : ∀ m, SpecAt (Kraken.label! l) m (P m) Stp (Q m))
    (hP : ∀ m, (∀ r v, S.reg r = some v →
        reg m r = v.eval (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec)) →
      MemCallPre c.rt c.S s.σ c.ma s.hm s.mem s.tb m → P m)
    {x' : Mem GPow}
    (hQ : ∀ m m', (∀ r v, S.reg r = some v →
        reg m r = v.eval (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec)) → Q m m' →
      MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' (fun _ ↦ False) [] (fun _ _ ↦ True) m m')
    {R : MachineState → Prop} (hstop : ∀ st, Stp st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) → ∀ s' : LS,
      PutSt c hl s0 L m0 rs m1 s' st2.data → s'.mem = x' →
      (∀ r ∈ kr, reg st2.data r = reg st.data r) →
      (∀ r v, calleeSaved r = true → S.reg r = some v →
        reg st2.data r = v.eval (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec)) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hw, hS⟩ := hw
  obtain ⟨hwf, hm⟩ := h.on.none_match (Host.addrOf (k + i)).toBitVec
  refine walk_then hpl hw hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨hrsp, hwr⟩, hk⟩ := hS
  have hr1 : ∀ r v, S.reg r = some v →
      reg st1.data r = v.eval (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec) :=
    fun r v hv ↦ hm1.regs r v hv
  refine memCallE h.on hwf hm1 hrsp hwr (hl := hl) (by cases hl <;> rfl) hpc1 (hspec _)
    (fun _ _ _ _ hpre ↦ hP _ hr1 hpre) (Wc := fun _ ↦ False)
    (ret' := fun x'' eb _ _ ↦ x'' = x' ∧ eb = []) (fun m' hq ↦ ?_) (fun _ hp ↦ hp.elim) hstop ?_
  · obtain ⟨hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hQ _ _ hr1 hq
    exact ⟨x', [], hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, rfl⟩
  intro st2 hpc2 x'' eb σ' hm' tb' hon hstep ⟨hx', heb⟩ _ hkeep hsv hfrm hs
  subst hx' heb
  obtain ⟨hst2, hreg2⟩ := h.of_call hm1 hk hsub hcs hon hstep ⟨rfl, rfl, rfl, rfl, rfl⟩
    hkeep hsv hfrm (fun _ hp ↦ hp.elim) hs (by decide) (by cases hl <;> rfl)
  exact cont st2 hpc2 _ hst2 rfl hreg2 fun r v hr hv ↦ (hsv.1 r hr).trans (hr1 r v hv)

/-- **`GPow::extend(&mut m.g, K)`** from a hint handler's cut (`j`, the walk to the call, RDI
`ma + 48`, RSI `vK`, `K`), `K`'s stride not covered: back at `i` with the `Mem` `gGrow K`. -/
theorem PutSt.extend (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (h : PutSt c hl s0 L m0 rs m1 s st.data) {kr : List Reg64}
    (hcs : ∀ x ∈ kr, calleeSaved x = true) (hsub : ∀ x ∈ rs, x ∈ kr) {j i : Nat} {S : SState}
    (hw : CallWalk j ProverX64V3Clmul.Hints.gpowExtendLabel i kr S)
    (hpc : st.pc = Host.addrOf (k + j)) (hext : MemExtendSpec c.rt c.S)
    (hrdi : S.reg .rdi = some (.ptr 2 48)) {vK : Sym} (hrsi : S.reg .rsi = some vK) {K : Nat}
    (hK : K < ProverAsm.Model.Hints.maxIndex)
    (hvK : vK.eval (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec) = BitVec.ofNat 64 K)
    (hnc : s.mem.g.strides.size ≤ K / ProverAsm.Model.Hints.stride)
    {R : MachineState → Prop} {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) → ∀ s' : LS,
      PutSt c hl s0 L m0 rs m1 s' st2.data → s'.mem = s.mem.gGrow K →
      (∀ r ∈ kr, reg st2.data r = reg st.data r) →
      (∀ r v, calleeSaved r = true → S.reg r = some v →
        reg st2.data r = v.eval (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec)) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hK64 : K < 2 ^ 64 := Nat.lt_trans hK (Nat.pow_lt_pow_right (by decide) (by decide))
  exact h.memCall hpl hcs hsub hw hpc (hext s.σ s.hm s.mem s.tb c.ma).at
    (fun _ hr hpre ↦ ⟨hpre, by rw [hr _ _ hrdi]; exact ptr2_add _ _ _ _ 48, by
      rw [hr _ _ hrsi, hvK, E1.toNat_ofNat_lt hK64]; exact hnc, by
      rw [hr _ _ hrsi, hvK, E1.toNat_ofNat_lt hK64]; exact hK⟩)
    (fun _ _ hr hq ↦ by rw [hr _ _ hrsi, hvK, E1.toNat_ofNat_lt hK64] at hq; exact hq)
    (FailStop.onAbort hstop) cont

/-- **`Index::insert(&mut m.g.index, g^K, K)`** from a hint handler's cut (`j`, the walk to the
call, RDI `ma + 72`, RSI `vy`, EDX `vK`), `K` covered and `g^K` not in the index: back at `i`
with the `Mem` `gNote K`. -/
theorem PutSt.insert (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (h : PutSt c hl s0 L m0 rs m1 s st.data) {kr : List Reg64}
    (hcs : ∀ x ∈ kr, calleeSaved x = true) (hsub : ∀ x ∈ rs, x ∈ kr) {j i : Nat} {S : SState}
    (hw : CallWalk j ProverX64V3Clmul.Hints.indexInsertLabel i kr S)
    (hpc : st.pc = Host.addrOf (k + j)) (hnote : MemNoteSpec c.rt c.S)
    (hrdi : S.reg .rdi = some (.ptr 2 72)) {vy vK : Sym} (hrsi : S.reg .rsi = some vy)
    (hrdx : S.reg .rdx = some vK) {K : Nat} (hK : K < ProverAsm.Model.Hints.maxIndex)
    (hcov : s.mem.g.covers K = true) (hmiss : (s.mem.g.index.find (s.mem.g.pow K)).isNone)
    (hvy : vy.eval (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec) =
      (s.mem.g.pow K).lane.toBitVec)
    (hvK : (vK.eval (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec)).setWidth 32 =
      BitVec.ofNat 32 K)
    {R : MachineState → Prop} {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) → ∀ s' : LS,
      PutSt c hl s0 L m0 rs m1 s' st2.data → s'.mem = s.mem.gNote K →
      (∀ r ∈ kr, reg st2.data r = reg st.data r) →
      (∀ r v, calleeSaved r = true → S.reg r = some v →
        reg st2.data r = v.eval (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec)) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hK32 : K < 2 ^ 32 := by
    have : ProverAsm.Model.Hints.maxIndex = 2 ^ 30 := rfl
    omega
  exact h.memCall hpl hcs hsub hw hpc (hnote s.σ s.hm s.mem s.tb c.ma K).at
    (fun _ hr hpre ↦ ⟨hpre, by rw [hr _ _ hrdi]; exact ptr2_add _ _ _ _ 72, hK, hcov, hmiss,
      by rw [hr _ _ hrsi, hvy], by
        unfold u32Arg; rw [hr _ _ hrdx, hvK, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK32]⟩)
    (fun _ _ _ hq ↦ hq) (FailStop.onAbort hstop) cont

#guard_axioms PutSt.memCall

/-- **`PutSt` at a hint handler's entry**: the loop at `s`, nothing done. -/
theorem PutSt.init {s : LS} {m : MachineData} (h : On c s L m) : PutSt c hl s L m [] m s m :=
  ⟨h, h, Step.refl h, fun _ _ ↦ rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ hx ↦ absurd hx List.not_mem_nil,
    fun _ _ _ ↦ rfl⟩

/-- **A hint handler's end** at the hint loop's next hint (`242`) from `PutSt` with the loop at
`s'`: `EndAt` of `s'`'s `Mem`. -/
theorem PutSt.endAt {s s' : LS} {m : MachineData} {st : MachineState}
    (h : PutSt c true s L m rs m1 s' st.data) (hpc : st.pc = Host.addrOf (k + 242))
    {res : Except ProverAsm.Model.Execute.Fault (Mem GPow)} (hres : res = .ok s'.mem) :
    BitDecompose.EndAt c k s L m res st :=
  .inl ⟨h.keeps, .inl ⟨hpc, s', h.on, h.step, hres, h.same.1,
    h.same.2.1, h.same.2.2.1, h.same.2.2.2.1, h.same.2.2.2.2⟩⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E2

/-! ## `GPow::note`'s probe, inlined -/

namespace ProverX64V3Clmul.Execute.WalkMem.E1

open ProverX64V3Clmul.Runtime (FailStop SpecAt)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (PutSt quietLeaf keepsRegs hasC isStop cond_of)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (idxOf sTag sSlot slotOf)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes (callLeaf emptyC foundC ptr2_eval
  gNote_of_find)
open ProverX64V3Clmul.Execute.SegWalk (u32Arg)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Hints.FindProof (mixB homeOf kOf kOf_eq slotAt probe_loop find_of_empty
  find_of_found slot_some)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

/-! ### The model -/

public section

/-- **`g_note` after `g_grow`** is `g_note`: `GPow::note` grows to `K` first. -/
theorem gNote_gGrow (x : Mem GPow) (K : Nat) : (x.gGrow K).gNote K = x.gNote K := by
  show ({ x with g := GPow.note (x.g.growTo K) K } : Mem GPow) = { x with g := GPow.note x.g K }
  simp only [GPow.note, E4.Deref.Modes.growTo_growTo]

/-- `grow_to` covers `K`. -/
theorem gGrow_covers (x : Mem GPow) (K : Nat) : (x.gGrow K).g.covers K = true := by
  unfold GPow.covers
  exact decide_eq_true (E4.Deref.Modes.growTo_covers _ _)

end

/-! ### The code -/

@[expose] public section

/-- **An inlined `GPow::note`'s probe** (`Machine::g_note`, `K`'s stride covered): the tag test
`iT` (the tag byte's load, `tR` the tags, `iR` the home slot, `nR` the slot count, `shR` the tag
bit's shift, RAX `g^K`, RCX the mask, `mR` the `Mem`), the probe loop `iL` (`pR` the slots, `iR`
the slot), `Index::insert`'s block `iI` to its return `jI` (EDX `kS` of the block's start), the
note's end `iB`, the
panics' return `jP`; `kp` the registers the probe keeps, `ks` those the insert keeps too. -/
structure NoteCode where
  iT : Nat
  iL : Nat
  iI : Nat
  jI : Nat
  iB : Nat
  jP : Nat
  tR : Reg64
  iR : Reg64
  nR : Reg64
  shR : Reg64
  pR : Reg64
  mR : Reg64
  kS : Sym
  kp : List Reg64
  ks : List Reg64

/-- The slot count is zero. -/
def nCOf (r : Reg64) : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0)

/-- The next slot, `(i + 1) & mask` (RCX the mask). -/
def nextS (r : Reg64) : Sym := .bin .and .W64 (.bin .add .W64 (.reg r) (.lit 1)) (.reg .rcx)

/-- A leaf's return address is the panics' (`jP`), if it calls. -/
def retB (jP : Nat) (lf : Leaf) : Bool :=
  match lf.stop with
  | .call _ i => i == jP
  | .callAt _ i => i == jP
  | _ => true

/-- **To `Index::insert`'s block**: nothing written; RAX (`g^K`) and `kp` kept. -/
def insOk (N : NoteCode) (S : SState) : Bool := quietLeaf (.rax :: N.kp) S

/-- **A move of the probe**: nothing written; RAX, RCX and `kp` kept. -/
def moveOk (N : NoteCode) (S : SState) : Bool := quietLeaf (.rax :: .rcx :: N.kp) S

/-- **The tag test's leaves**: the tag bit clear, to the insert; no slots (never); else the
probe loop from the home slot, `pR` the slots. -/
def tagLeafOk (N : NoteCode) (lf : Leaf) : Bool :=
  retB N.jP lf &&
    ((hasC lf.conds (E4.Deref.clearC N.shR, true) && isStop lf (.at N.iI) && insOk N lf.S) ||
      hasC lf.conds (nCOf N.nR, true) ||
      (hasC lf.conds (E4.Deref.clearC N.shR, false) && hasC lf.conds (nCOf N.nR, false) &&
        isStop lf (.at N.iL) &&
        moveOk N lf.S && keepsRegs [N.iR] lf.S && lf.S.reg N.pR == some (.load 2 80 8)))

/-- **The probe loop's leaves**: an empty slot, to the insert; `g^K`'s, to the end; another key,
the next slot. -/
def loopLeafOk (N : NoteCode) (lf : Leaf) : Bool :=
  retB N.jP lf &&
    ((hasC lf.conds (emptyC, true) && isStop lf (.at N.iI) && insOk N lf.S) ||
      (hasC lf.conds (foundC, true) && hasC lf.conds (emptyC, false) && isStop lf (.at N.iB) &&
        quietLeaf N.kp lf.S) ||
      (hasC lf.conds (foundC, false) && hasC lf.conds (emptyC, false) && isStop lf (.at N.iL) &&
        moveOk N lf.S && keepsRegs [N.pR] lf.S && lf.S.reg N.iR == some (nextS N.iR)))

/-- **The probe's walks**, each run and checked: the tag test's, the loop's, the insert's call
and its return to the end (or the end right after the call); `ks` callee-saved, in `kp`. -/
structure NoteWalks (N : NoteCode) : Prop where
  tag : ∃ cuts lv, run ExecuteMem.code jt cuts N.iT (sTag N.tR N.iR [(N.mR, .ptr 2 0)]) =
    some lv ∧ lv.all (tagLeafOk N) = true
  loop : ∃ cuts lv, run ExecuteMem.code jt cuts N.iL (sSlot N.pR N.iR) = some lv ∧
    lv.all (loopLeafOk N) = true
  ins : ∃ S, E2.CallWalk N.iI ProverX64V3Clmul.Hints.indexInsertLabel N.jI N.ks S ∧
    S.reg .rdi = some (.ptr 2 72) ∧ S.reg .rsi = some (.reg .rax) ∧ S.reg .rdx = some N.kS
  ret : N.iB = N.jI ∨ ∃ S, run ExecuteMem.code jt [N.iB] N.jI (handlerS [] [] [] []) =
    some [⟨[], S, .at N.iB⟩] ∧ quietLeaf N.ks S = true
  ks : N.ks.all (fun x ↦ calleeSaved x && N.kp.any fun y ↦ decide (y = x)) = true

/-- **At the tag test**, `t` the table, `K` the exponent: RAX `g^K`, RCX the index's mask, `nR`
its slot count, `iR` the home slot of `g^K`, R8 the tag bit's shift, `tR` the tags, `mR` the
`Mem`. -/
structure TagAt [Host] (N : NoteCode) (c : Ctx) (h : GPowHdr) (t : GPow) (K : Nat)
    (m : MachineData) : Prop where
  rax : reg m .rax = (t.pow K).lane.toBitVec
  rcx : reg m .rcx = BitVec.ofNat 64 ((idxOf h t).n - 1)
  n : reg m N.nR = BitVec.ofNat 64 (idxOf h t).n
  home : reg m N.iR = BitVec.ofNat 64 (homeOf (idxOf h t) (t.pow K).lane.toBitVec)
  sh : reg m N.shR = mixB (t.pow K).lane.toBitVec >>> (idxOf h t).e
  tags : reg m N.tR = h.index.tags
  mem : reg m N.mR = c.ma

end

public section
variable [Host] {k : Nat} {c : Ctx} {hl : Bool} {s0 : LS} {L : Nat} {m0 m1 : MachineData}
  {rs : List Reg64} {N : NoteCode}

theorem retB_ok {env : Env} {jP : Nat} {lf : Leaf} (h : retB jP lf = true)
    (hret : env.ret = (Host.addrOf (k + jP)).toBitVec) : lf.stop.RetOk env k := by
  unfold retB at h
  rcases hs : lf.stop with i | ⟨l, i⟩ | ⟨t, i⟩ | t | a | l | i <;> rw [hs] at h <;>
    first
    | trivial
    | (show env.ret = _; rw [hret, beq_iff_eq.mp h])

omit [Host] in
theorem keepsRegs_mem {rs' : List Reg64} {S : SState} (h : keepsRegs rs' S = true) {x : Reg64}
    (hx : x ∈ rs') : S.reg x = some (.reg x) := by
  have := List.all_eq_true.mp h x hx
  simpa using this

omit [Host] in
theorem quietLeaf_sub {rs' rs'' : List Reg64} {S : SState} (h : quietLeaf rs' S = true)
    (hsub : ∀ x ∈ rs'', x ∈ rs') : quietLeaf rs'' S = true := by
  simp only [quietLeaf, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, List.all_eq_true.mpr fun x hx ↦ ?_⟩
  simpa using keepsRegs_mem h.2 (hsub x hx)

/-- **`GPow::note(K)`'s probe, inlined** (`NoteCode` `N`, its walks `NoteWalks`): from the tag
test in `PutSt` at `s` with `TagAt`, `K` covered and below `MAX_INDEX`, `kS` evaluating to `K`
wherever `kp` is kept: at the end `iB` in `PutSt` with the `Mem` `gNote K` and `ks` kept; or a
stop. -/
theorem note_step (hpl : Placed ExecuteMem.code k) (hN : NoteWalks N) {s : LS} {st : MachineState}
    (h : PutSt c hl s0 L m0 rs m1 s st.data) (hrs : ∀ x ∈ rs, x ∈ N.ks)
    (hpc : st.pc = Host.addrOf (k + N.iT)) {K : Nat} (hT : TagAt N c s.hm.gh s.mem.g K st.data)
    (hcov : s.mem.g.covers K = true) (hK : K < ProverAsm.Model.Hints.maxIndex)
    (hkS : ∀ {m : MachineData} {ex ro ret}, PutSt c hl s0 L m0 rs m1 s m →
      (∀ r ∈ N.kp, reg m r = reg st.data r) →
      (N.kS.eval (c.env m ex ro ret)).setWidth 32 = BitVec.ofNat 32 K)
    (hnote : MemNoteSpec c.rt c.S) {R : MachineState → Prop}
    {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + N.iB) → ∀ s' : LS,
      PutSt c hl s0 L m0 rs m1 s' st'.data → s'.mem = s.mem.gNote K →
      (∀ r ∈ N.ks, reg st'.data r = reg st.data r) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨cT, lvT, hwT, hcT⟩, ⟨cL, lvL, hwL, hcL⟩, ⟨SC, hwC, hrdiC, hrsiC, hrdxC⟩, hRet, hks⟩ :=
    hN
  have hks' : ∀ x ∈ N.ks, calleeSaved x = true ∧ x ∈ N.kp := fun x hx ↦ by
    have := List.all_eq_true.mp hks x hx
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
    obtain ⟨h1, y, hy, rfl⟩ := this
    exact ⟨h1, hy⟩
  have hcsK : ∀ x ∈ N.ks, calleeSaved x = true := fun x hx ↦ (hks' x hx).1
  have hrsKp : ∀ x ∈ rs, x ∈ N.kp := fun x hx ↦ (hks' x (hrs x hx)).2
  have hon := h.on
  have hco := hon.held.co
  set co := idxOf s.hm.gh s.mem.g with hcoDef
  set y := (s.mem.g.pow K).lane.toBitVec with hy
  have hn2 := hco.n_pos
  have hnle := hco.n_le
  have hhl := hco.home_lt y
  have hK32 : K < 2 ^ 32 := by
    have : ProverAsm.Model.Hints.maxIndex = 2 ^ 30 := rfl
    omega
  -- The registers the probe keeps, against `st`.
  let Kept (m : MachineData) : Prop :=
    reg m .rax = y ∧ reg m .rcx = BitVec.ofNat 64 (co.n - 1) ∧ ∀ r ∈ N.kp, reg m r = reg st.data r
  have hK0 : Kept st.data := ⟨hT.rax, hT.rcx, fun _ _ ↦ rfl⟩
  -- **The insert**, `g^K` missed: at `iI`, then the end.
  have ins : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + N.iI) →
      PutSt c hl s0 L m0 rs m1 s st1.data → (s.mem.g.index.find (s.mem.g.pow K)).isNone →
      reg st1.data .rax = y → (∀ r ∈ N.kp, reg st1.data r = reg st.data r) →
      Eventually (step1 Host.exe) R st1 := by
    intro st1 hpc1 H1 hmiss hrax hk1
    refine H1.insert hpl hcsK hrs hwC hpc1 hnote hrdiC hrsiC hrdxC hK hcov hmiss hrax
      (hkS H1 hk1) hstop fun st2 hpc2 s' H2 hx hsv _ ↦ ?_
    have hk2 : ∀ r ∈ N.ks, reg st2.data r = reg st.data r := fun r hr ↦
      (hsv r hr).trans (hk1 r (hks' r hr).2)
    rcases hRet with hB | ⟨SR, hwR, hqR⟩
    · exact cont st2 (by rw [hB]; exact hpc2) s' H2 hx hk2
    obtain ⟨hwf2, hm2⟩ := H2.on.none_match 0
    refine walk_then hpl hwR hwf2 ⟨trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    obtain ⟨H3, hreg3⟩ := H2.quiet hwf2 hm3 hqR hrs
    exact cont st3 hpc3 s' H3 hx fun r hr ↦ (hreg3 r hr).trans (hk2 r hr)
  -- **An insert leaf** (`insOk`) from a state `m` of the probe.
  have insLeaf : ∀ {m : MachineData} {ex : List Region} {ret : BitVec 64} {S : SState}
      {st1 : MachineState}, PutSt c hl s0 L m0 rs m1 s m → Kept m →
      (c.env m ex [5] ret).WFRo → insOk N S = true → Match (c.env m ex [5] ret) S st1.data →
      st1.pc = Host.addrOf (k + N.iI) → (s.mem.g.index.find (s.mem.g.pow K)).isNone →
      Eventually (step1 Host.exe) R st1 := by
    intro m ex ret S st1 Hm hKm hwf hI hm1 hpc1 hmiss
    obtain ⟨H1, hreg1⟩ := Hm.quiet hwf hm1 hI fun x hx ↦ List.mem_cons_of_mem _ (hrsKp x hx)
    exact ins st1 hpc1 H1 hmiss ((hreg1 .rax (by simp)).trans hKm.1) fun r hr ↦
      (hreg1 r (by simp [hr])).trans (hKm.2.2 r hr)
  -- **A move's leaf**: `PutSt` and `Kept` again.
  have move : ∀ {m : MachineData} {ex : List Region} {ret : BitVec 64} {S : SState}
      {st1 : MachineState}, PutSt c hl s0 L m0 rs m1 s m → Kept m →
      (c.env m ex [5] ret).WFRo → moveOk N S = true → Match (c.env m ex [5] ret) S st1.data →
      PutSt c hl s0 L m0 rs m1 s st1.data ∧ Kept st1.data ∧
        ∀ x ∈ Reg64.rax :: .rcx :: N.kp, reg st1.data x = reg m x := by
    intro m ex ret S st1 Hm hKm hwf hM hm1
    obtain ⟨H1, hreg1⟩ := Hm.quiet hwf hm1 hM fun x hx ↦ List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (hrsKp x hx))
    exact ⟨H1, ⟨(hreg1 .rax (by simp)).trans hKm.1, (hreg1 .rcx (by simp)).trans hKm.2.1,
      fun r hr ↦ (hreg1 r (by simp [hr])).trans (hKm.2.2 r hr)⟩, hreg1⟩
  have hret : ∀ {m : MachineData} {ex : List Region} {ro : List Nat},
      (c.env m ex ro (Host.addrOf (k + N.jP)).toBitVec).ret = (Host.addrOf (k + N.jP)).toBitVec :=
    rfl
  -- **The tag test.**
  obtain ⟨hwfT, hmT, hbT⟩ := hon.tag_env (tR := N.tR) (iR := N.iR) (q := homeOf co y) hhl hT.tags
    hT.home (rs := [(N.mR, .ptr 2 0)]) (Host.addrOf (k + N.jP)).toBitVec (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      exact hT.mem.trans (ptr2_eval _ _ _ _).symm)
  set envT := c.env st.data [(s.hm.gh.index.tags + BitVec.ofNat 64 (homeOf co y), 1)] [5]
    (Host.addrOf (k + N.jP)).toBitVec with henvT
  have htag := E4.Deref.clearC_eval (env := envT) N.shR _ hbT
  have hokT : ∀ lf ∈ lvT, tagLeafOk N lf = true := fun lf hlf ↦ List.all_eq_true.mp hcT lf hlf
  refine walk_cases hpl hwT hwfT (fun lf hlf ↦ retB_ok (by
      have := hokT lf hlf; simp only [tagLeafOk, Bool.and_eq_true] at this; exact this.1) hret)
    hpc hmT fun lf hlf st1 ⟨hm1, hcs1, hpc1⟩ ↦ ?_
  have hlf' := hokT lf hlf
  simp only [tagLeafOk, Bool.or_eq_true, Bool.and_eq_true] at hlf'
  rcases hlf'.2 with (⟨⟨hc, hst⟩, hI⟩ | hn) | ⟨⟨⟨⟨⟨hc, hn⟩, hst⟩, hM⟩, hiR⟩, hpR⟩
  · -- The tag clear: a miss.
    have hpc1' : st1.pc = Host.addrOf (k + N.iI) := by
      simp only [isStop, decide_eq_true_eq] at hst; rw [hst] at hpc1; exact hpc1
    refine insLeaf h hK0 hwfT hI hm1 hpc1' ?_
    have h1 : (E4.Deref.clearC N.shR).eval envT = true :=
      cond_of (cb := (E4.Deref.clearC N.shR, true)) hcs1 (by simpa [hasC] using hc)
    rw [htag] at h1
    simp only [Bool.not_eq_true'] at h1
    have hf := E4.Deref.find_of_tag_clear hco (y := y) hT.sh h1
    rw [Option.isNone_iff_eq_none]; exact hf
  · -- No slots: the index has at least two.
    exfalso
    have h0' := cond_of (cb := (nCOf N.nR, true)) hcs1 (by simpa [hasC] using hn)
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (envT.regs N.nR) (envT.regs N.nR))
        (BitVec.ofNat 64 0) = true := h0'
    rw [show envT.regs N.nR = _ from hT.n] at h0
    simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.and_self, beq_iff_eq] at h0
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    rw [Nat.mod_eq_of_lt (show co.n < 2 ^ 64 by omega)] at this
    omega
  -- **The probe loop** from the home slot of `y`.
  have hpc1' : st1.pc = Host.addrOf (k + N.iL) := by
    simp only [isStop, decide_eq_true_eq] at hst; rw [hst] at hpc1; exact hpc1
  obtain ⟨H1, hK1, -⟩ := move h hK0 hwfT hM hm1
  have hsl := hon.l80 (ex := [(s.hm.gh.index.tags + BitVec.ofNat 64 (homeOf co y), 1)]) (ro := [5])
    (ret := (Host.addrOf (k + N.jP)).toBitVec)
  refine probe_loop hco.wf (y := y) (fun j st1 ↦ st1.pc = Host.addrOf (k + N.iL) ∧
      PutSt c hl s0 L m0 rs m1 s st1.data ∧ Kept st1.data ∧
      reg st1.data N.pR = s.hm.gh.index.slots ∧
      reg st1.data N.iR = BitVec.ofNat 64 ((homeOf co y + j) % co.n))
    (fun j st1 P hj hfull next ↦ ?_) ⟨hpc1', H1, hK1, ?_, ?_⟩
  rotate_left
  · exact (hm1.regs N.pR (.load 2 80 8) (beq_iff_eq.mp hpR)).trans hsl
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hhl, ← hT.home]
    exact hm1.regs _ _ (keepsRegs_mem hiR (List.mem_singleton_self _))
  -- One probe: the slot `(home + j) % n`.
  obtain ⟨hpc2, H2, hK2, hp2, hi2⟩ := P
  have hq : (homeOf co y + j) % co.n < co.n := Nat.mod_lt _ (by omega)
  obtain ⟨hwfL, hmL, hkey, -⟩ := H2.on.slot_env (pR := N.pR) (iR := N.iR) hq hp2 hi2
    (rs := []) (Host.addrOf (k + N.jP)).toBitVec (by simp)
  set envL := c.env st1.data
    [(s.hm.gh.index.slots + BitVec.ofNat 64 (16 * ((homeOf co y + j) % co.n)), 16)] [5]
    (Host.addrOf (k + N.jP)).toBitVec with henvL
  have hkey' : envL.load 5 0 8 = (slotAt co y j).1.lane.toBitVec := hkey
  have hrax : envL.regs .rax = y := hK2.1
  -- The slot's key against `0` and `y`.
  have hz : ∀ b, emptyC.eval envL = b → ((slotAt co y j).1 = 0 ↔ b = true) := fun b hb ↦ by
    simp only [emptyC, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, Width.bits,
      BitVec.setWidth_eq, BitVec.and_self, hkey'] at hb
    subst hb
    constructor
    · intro h0; rw [h0]; rfl
    · intro h0; exact (kOf_eq (beq_iff_eq.mp h0)).trans rfl
  have hy' : ∀ b, foundC.eval envL = b → ((slotAt co y j).1 = kOf y ↔ b = true) := fun b hb ↦ by
    simp only [foundC, SBool.eval, CmpOp.apply, Sym.eval, low, Width.bits,
      BitVec.setWidth_eq, hkey', hrax] at hb
    subst hb
    constructor
    · intro h1; rw [h1]; simp
    · intro h1; exact kOf_eq (beq_iff_eq.mp h1)
  have hokL : ∀ lf ∈ lvL, loopLeafOk N lf = true := fun lf hlf ↦ List.all_eq_true.mp hcL lf hlf
  refine walk_cases hpl hwL hwfL (fun lf hlf ↦ retB_ok (by
      have := hokL lf hlf; simp only [loopLeafOk, Bool.and_eq_true] at this; exact this.1) hret)
    hpc2 hmL fun lf hlf st2 ⟨hm2, hcs2, hpc3⟩ ↦ ?_
  have hlf2 := hokL lf hlf
  simp only [loopLeafOk, Bool.or_eq_true, Bool.and_eq_true] at hlf2
  rcases hlf2.2 with (⟨⟨hc, hst⟩, hI⟩ | ⟨⟨⟨hc1, hc0⟩, hst⟩, hq'⟩) |
    ⟨⟨⟨⟨⟨hc1, hc0⟩, hst⟩, hM⟩, hpR⟩, hiR⟩
  · -- An empty slot: a miss.
    have hpc3' : st2.pc = Host.addrOf (k + N.iI) := by
      simp only [isStop, decide_eq_true_eq] at hst; rw [hst] at hpc3; exact hpc3
    refine insLeaf H2 hK2 hwfL hI hm2 hpc3' ?_
    rw [Option.isNone_iff_eq_none]
    exact find_of_empty hco.wf hj hfull
      ((hz _ (cond_of (cb := (emptyC, true)) hcs2 (by simpa [hasC] using hc))).2 rfl)
  · -- `g^K` found: the `Mem` kept.
    have hpc3' : st2.pc = Host.addrOf (k + N.iB) := by
      simp only [isStop, decide_eq_true_eq] at hst; rw [hst] at hpc3; exact hpc3
    have h0 : (slotAt co y j).1 ≠ 0 := fun h ↦ by
      have := (hz _ (cond_of (cb := (emptyC, false)) hcs2 (by simpa [hasC] using hc0))).1 h
      simp at this
    have hfy := (hy' _ (cond_of (cb := (foundC, true)) hcs2 (by simpa [hasC] using hc1))).2 rfl
    have hf : co.t.find (kOf y) = some (slotAt co y j).2 :=
      find_of_found hco.wf (hfy ▸ h0) (hfy ▸ slot_some hq)
    have hx : s.mem.gNote K = s.mem := gNote_of_find hcov (by
      show (co.t.find (kOf y)).isSome; rw [hf]; rfl)
    obtain ⟨H3, hreg3⟩ := H2.quiet hwfL hm2 hq' hrsKp
    exact cont st2 hpc3' s H3 hx.symm fun r hr ↦
      (hreg3 r (hks' r hr).2).trans (hK2.2.2 r (hks' r hr).2)
  · -- Another key: the next slot.
    have hpc3' : st2.pc = Host.addrOf (k + N.iL) := by
      simp only [isStop, decide_eq_true_eq] at hst; rw [hst] at hpc3; exact hpc3
    have h0 : (slotAt co y j).1 ≠ 0 := fun h ↦ by
      have := (hz _ (cond_of (cb := (emptyC, false)) hcs2 (by simpa [hasC] using hc0))).1 h
      simp at this
    have hne : (slotAt co y j).1 ≠ kOf y := fun h ↦ by
      have := (hy' _ (cond_of (cb := (foundC, false)) hcs2 (by simpa [hasC] using hc1))).1 h
      simp at this
    obtain ⟨H3, hK3, -⟩ := move H2 hK2 hwfL hM hm2
    refine next st2 h0 hne ⟨hpc3', H3, hK3,
      (hm2.regs _ _ (keepsRegs_mem hpR (List.mem_singleton_self _))).trans hp2, ?_⟩
    rw [show reg st2.data N.iR = _ from hm2.regs _ _ (beq_iff_eq.mp hiR)]
    simp only [nextS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [show envL.regs N.iR = reg st1.data N.iR from rfl, hi2,
      show envL.regs .rcx = reg st1.data .rcx from rfl, hK2.2.1, hco.n_sub]
    have hn := hco.n_le
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show (homeOf co y + j) % co.n < 2 ^ 64 by omega),
      show (1 : Nat) % 2 ^ 64 = 1 from rfl,
      Nat.mod_eq_of_lt (show (homeOf co y + j) % co.n + 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 ^ co.e - 1 < 2 ^ 64 by rw [← hco.pow]; omega),
      Nat.and_two_pow_sub_one_eq_mod, ← hco.pow, Nat.mod_add_mod, Nat.add_assoc,
      Nat.mod_eq_of_lt (show (homeOf co y + (j + 1)) % co.n < 2 ^ 64 by
        have := Nat.mod_lt (homeOf co y + (j + 1)) (show 0 < co.n by omega); omega)]

#guard_axioms note_step

end

/-! ### `g^K`, the inlined product -/

@[expose] public section

/-- The stride's address: the strides' pointer (the `Mem`'s `56`) plus `8` times `sR`. -/
def strideAOf (sR : Reg64) : Sym := .bin .add .W64 (.load 2 56 8) (.bin .mul .W64 (.reg sR) (.lit 8))

/-- The read-only regions of `g^K`'s walk: the stride, the lookup and `n` more, from `5` on. -/
def powRo (n : Nat) : List Nat := (List.range (2 + n)).map (5 + ·)

/-- **At `g^K`'s product**: `mR` the `Mem`; region `5` the stride `sR`, `6` the lookup
`.LCPI484_1` (16-aligned, its words `G_SPILL`'s), the reduction constant `27` at `128(%rsp)`;
the first power's index `iS` below `64`; then read-only regions of sizes `exS` from `7` on, the
registers `rsX` and the bounds `bdX` of the walk's own. -/
def sPowG (mR sR : Reg64) (iS : Sym) (exS : List Nat := []) (rsX : List (Reg64 × Sym) := [])
    (bdX : List (Sym × Nat) := []) : SState :=
  handlerS ([8, 16] ++ exS) (powRo exS.length) ((mR, .ptr 2 0) :: rsX)
    (E4.Deref.spillWords 6 ++ c27Words) [(strideAOf sR, 5, 0)] [(E4.Deref.lcpiLabel, 6)]
    ((iS, 64) :: alignFact 6 16 :: bdX)

/-- The product's extra regions: the stride `strides[K / 64]` and the lookup. -/
def powEx [Kraken.Labels] (h : GPowHdr) (K : Nat) : List Region :=
  [(h.strides + BitVec.ofNat 64 (8 * (K / 64)), 8), (addrOf E4.Deref.lcpiLabel, 16)]

end

public section
variable [Host] {c : Ctx} {s : LS} {L : Nat}

/-- **`g^K`'s walk's environment** (`sPowG`): from `On` and the iteration's locals (the
reduction constant), `K`'s stride covered, `mR` the `Mem`, `sR` `K / 64`, `iS` `K % 64`, the
extra regions `ex` mapped and apart from the fixed ones, `rsX` and `bdX` holding: the environment
is well formed and the machine matches. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.powG_env {m : MachineData}
    (hon : On c s L m) {pc steps fp : Nat} (hit : IterLocals c pc steps fp m.dmem) {K : Nat}
    (hcov : K / 64 < s.mem.g.strides.size) {mR sR : Reg64} (hmR : reg m mR = c.ma)
    (hsR : reg m sR = BitVec.ofNat 64 (K / 64)) {iS : Sym} {ex : List Region}
    {rsX : List (Reg64 × Sym)} {bdX : List (Sym × Nat)} (ret : BitVec 64)
    (hiS : iS.eval (c.env m (powEx s.hm.gh K ++ ex) (powRo ex.length) ret) =
      BitVec.ofNat 64 (K % 64))
    (hX : ∀ e ∈ ex, (Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2) ∧
      ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2)
    (hrsX : ∀ p ∈ rsX, m.regs.get64 p.1 =
      p.2.eval (c.env m (powEx s.hm.gh K ++ ex) (powRo ex.length) ret))
    (hbdX : ∀ q ∈ bdX, (q.1.eval (c.env m (powEx s.hm.gh K ++ ex) (powRo ex.length) ret)).toNat <
      q.2) :
    (c.env m (powEx s.hm.gh K ++ ex) (powRo ex.length) ret).WFRo ∧
      Match (c.env m (powEx s.hm.gh K ++ ex) (powRo ex.length) ret)
        (sPowG mR sR iS (ex.map (·.2)) rsX bdX) m := by
  set env := c.env m (powEx s.hm.gh K ++ ex) (powRo ex.length) ret with henv
  have H := hon.held
  have gp := H.gp
  set j := K / 64 with hj
  have hcap : s.mem.g.strides.size ≤ s.hm.gh.cap.toNat := gp.1.2.2.2
  have hsb : (s.hm.gh.strides, 8 * s.hm.gh.cap.toNat) ∈ s.blocks :=
    E4.Deref.gblock (by simp [GPowHdr.blocks])
  have hlive := H.live _ hsb
  have hle : 8 * j + 8 ≤ 8 * s.hm.gh.cap.toNat := by omega
  have hro := H.roOk _ E4.Deref.Modes.lcpi_ro
  have hfixB : ∀ r ∈ c.fixedRegs, Apart s.hm.gh.strides (8 * s.hm.gh.cap.toNat) r.1 r.2 := by
    intro r hr
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr _ hsb).symm
  have hwf : env.WFRo := by
    refine hon.env_wf (fun e he ↦ ?_) (fun e he r hr ↦ ?_) (fun j j' e e' _ hro' he he' ↦ ?_)
    · rcases List.mem_append.mp he with he | he
      · simp only [powEx, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨E3.sub_mapped hlive.2.1 hle, E3.sub_noWrap hlive.2.2 hle (Nat.succ_pos _)⟩
        · exact ⟨hro.1, hro.2.1⟩
      · exact (hX e he).1
    · rcases List.mem_append.mp he with he | he
      · simp only [powEx, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact E3.sub_apart hlive.2.2 hle (Nat.succ_pos _) (hfixB r hr)
        · exact (H.ro r (List.mem_append_left _ hr) _ E4.Deref.Modes.lcpi_ro).symm
      · exact (hX e he).2 r hr
    · exfalso
      have hj := (List.getElem?_eq_some_iff.mp he).1
      have hj' := (List.getElem?_eq_some_iff.mp he').1
      simp only [List.length_append, powEx, List.length_cons, List.length_nil] at hj hj'
      rcases hro' with h | h
      · exact h (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
      · exact h (List.mem_map.mpr ⟨j', List.mem_range.mpr (by omega), rfl⟩)
  refine ⟨hwf, ?_⟩
  have hb5 : env.base 5 = s.hm.gh.strides + BitVec.ofNat 64 (8 * j) :=
    Env.base_eq (show (c.fixedRegs ++ _)[5]? = some _ from rfl)
  have hb6 : env.base 6 = addrOf E4.Deref.lcpiLabel :=
    Env.base_eq (show (c.fixedRegs ++ _)[6]? = some _ from rfl)
  have hwc := H.wconsts
  have hsp := ProverX64V3Clmul.Hints.DlogProof.spill_words hwc.1
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hiN : (iS.eval env).toNat < 64 := by
    rw [hiS, BitVec.toNat_ofNat]; omega
  unfold sPowG
  rw [List.length_map]
  exact hon.handler_match (ex := powEx s.hm.gh K ++ ex) (ro := powRo ex.length) (ret := ret)
    (regs := (mR, .ptr 2 0) :: rsX) (ws := E4.Deref.spillWords 6 ++ c27Words)
    (al := [(strideAOf sR, 5, 0)]) (labs := [(E4.Deref.lcpiLabel, 6)])
    (bd := (iS, 64) :: alignFact 6 16 :: bdX)
    (fun l hl ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl; exact hb6)
    (fun q hq ↦ by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · exact hiN
      · show (BinOp.apply .and .W64 (env.base 6 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
        rw [hz, hb6]
        have h16 : (addrOf E4.Deref.lcpiLabel).toNat % 16 = 0 := hwc.2.1
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
        rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
      · exact hbdX q hq)
    (fun p hp ↦ by
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hmR.trans (ptr2_eval _ _ _ _).symm
      · exact hrsX p hp)
    (fun w hw i hi ↦ by
      simp only [E4.Deref.spillWords, c27Words, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · simp only at hi ⊢
        rw [hb6, Nat.zero_add]
        exact E4.Deref.Modes.byte_of_word hsp.1
          (E1.toNat_ofNat_lt (lt_of_lt_of_eq (E1.wordAt_lt hsp.1) (by norm_num))) hi
      · simp only at hi ⊢
        rw [hb6, show (8 + i : Nat) = 8 + i from rfl, ← BitVec.ofNat_add_ofNat (n := 64) 8 i,
          ← BitVec.add_assoc]
        exact E4.Deref.Modes.byte_of_word hsp.2
          (E1.toNat_ofNat_lt (lt_of_lt_of_eq (E1.wordAt_lt hsp.2) (by norm_num))) hi
      · exact c27_words hit E1.env_base0 _ (by simp [c27Words]) i hi
      · exact c27_words hit E1.env_base0 _ (by simp [c27Words]) i hi)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      show BinOp.apply .add .W64 (env.load 2 56 8)
        (BinOp.apply .mul .W64 (env.regs sR) (BitVec.ofNat 64 8)) = env.base 5 + BitVec.ofInt 64 0
      rw [hz, hb5, hon.l56, show env.regs sR = reg m sR from rfl, hsR]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm])

/-- **`g^K`** in `On.powG_env`'s environment: the stride times the first power. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.powG_at {m : MachineData} (hon : On c s L m)
    {K : Nat} (hcov : K / 64 < s.mem.g.strides.size) {iS : Sym} {ex : List Region}
    {ret : BitVec 64}
    (hiS : iS.eval (c.env m (powEx s.hm.gh K ++ ex) (powRo ex.length) ret) =
      BitVec.ofNat 64 (K % 64)) :
    (E4.Deref.Modes.powS iS).eval (c.env m (powEx s.hm.gh K ++ ex) (powRo ex.length) ret) =
      (s.mem.g.pow K).lane.toBitVec := by
  set env := c.env m (powEx s.hm.gh K ++ ex) (powRo ex.length) ret
  have l5 : env.load 5 0 8 = (s.mem.g.strides[K / 64]!).lane.toBitVec := by
    have hsw := hon.held.gp.2.2.1 (K / 64) hcov
    rw [E1.load_of_wordAt (env := env) (r := 5) (off := 0)
      (by rw [show env.base 5 = _ from Env.base_eq (show (c.fixedRegs ++ _)[5]? = some _ from rfl),
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hsw),
      getElem!_pos s.mem.g.strides (K / 64) hcov, E4.Deref.Modes.lane_ofNat]
  exact E4.Deref.Modes.powS_eval l5 hiS (hon.lFirst (Nat.mod_lt _ (by decide)))

end

end ProverX64V3Clmul.Execute.WalkMem.E1
