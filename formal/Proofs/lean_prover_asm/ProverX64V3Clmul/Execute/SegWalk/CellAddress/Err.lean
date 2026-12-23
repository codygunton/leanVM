module

public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Cov
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Glue
public import ProverX64V3Clmul.Execute.WalkMem.E3.Row
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `CellAddress` handler (x86-64): the error paths and the put's entry

- `err1_at`: `c ≥ MAX_CELLS`: `ExecError::new` from the entry (`ErrStep.err_call`, the machine as
  at the entry), then the error exit 9716 (`ErrStep.err_out`), the error's first 12 bytes in RCX
  and EAX (`errIn_of`);
- `pw_next`: from `pw`, `p = fp + ptr` past `MAX_CELLS`: `ExecError::new` with the machine at
  `growPow`'s, then the error exit 9593, the error's first 12 bytes in RAX and EBX; else the
  put's entry `putE` (1453) with `PWP`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open FrameAddress (Out NoH frameBytes spillLabel lk_bound fw outOfMemoryTag edgeOk2_lim niche_ne
  toNat_ofNat_lt ult_ofNat)

@[expose] public section

/-- **At the put's entry** (`putE`, 1453): `PW`, and `p = fp + ptr < MAX_CELLS`. -/
def PWP [Kraken.Labels] (c : HCtx) (ptr cell : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  PW c ptr cell g d ∧ c.fp + ptr < maxCells

end

public section

variable [Host] {k : Nat} {c : HCtx} {ptr cell : Nat}

/-! ## The numbers -/

omit [Host] in
/-- **`fp + ptr`**, both `u32`s. -/
theorem pSym_eval [Kraken.Labels] {env : Env} {fp p : Nat}
    (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h36 : env.vars 36 = BitVec.ofNat 64 p)
    (hfp : fp < 2 ^ 32) (hp : p < 2 ^ 32) : pSym.eval env = BitVec.ofNat 64 (fp + p) := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 p) 0 4 = BitVec.ofNat 64 p := by
    unfold Sym.bytesOf
    rw [toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show p < 2 ^ (8 * 4) by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [pSym, Sym.eval, BinOp.apply, UnOp.apply, low, ext, h30, h36, Width.bits,
    BitVec.setWidth_eq, BitVec.toNat_add, hb]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

omit [Host] in
/-- **The test `p < MAX_CELLS`.** -/
theorem pLt_eval [Kraken.Labels] {env : Env} {fp p : Nat}
    (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h36 : env.vars 36 = BitVec.ofNat 64 p)
    (hfp : fp < 2 ^ 32) (hp : p < 2 ^ 32) :
    (SBool.cmp .ult .W64 pSym (.lit 268435456)).eval env = decide (fp + p < 268435456) := by
  show CmpOp.apply .ult .W64 (pSym.eval env) (BitVec.ofNat 64 268435456) = _
  rw [pSym_eval h30 h36 hfp hp, ult_ofNat (by omega) (by decide)]

/-! ## The cuts' frame -/

/-- The regions of a cut over `rs` at ghosts `Gh` holds of. -/
theorem regions_gh {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} (hg : Gh c ptr cell g)
    {d : MachineData} :
    (B.envAt k g d).regions = [(c.R - 8#64, frameBytes + 8), (c.sa, 272), (c.q, hintRead),
      (c.ga, 648), (addrOf spillLabel, 16)] := by
  rw [regions_rs (k := k) hrs, hg.base, hg.sa, hg.q, hg.ga, hg.lk]

/-- A cut over `rs`'s regions are data memory at the entry. -/
theorem rs_mapped (H : HandlerPre c) {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64}
    (hg : Gh c ptr cell g) {d : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).regions[r]? = some (b, n) →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro r b n hb
  rw [regions_gh hrs hg] at hb
  obtain ⟨⟨m0, -⟩, ⟨m1, -⟩, ⟨m2, -⟩, ⟨m3, -⟩, ⟨m4, -⟩, -⟩ := entry_regions_ok H
  have hr5 : r < 5 := (List.getElem?_eq_some_iff.mp hb).1
  interval_cases r <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact m0
  · exact m1
  · exact m2
  · exact m3
  · exact m4

/-- **A frame byte in a dirty range of `dirtyRs` is one the handler writes** (`fw`). -/
theorem dirty_fw (H : HandlerPre c) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = dirtyRs)
    {g : Nat → BitVec 64} (hg : Gh c ptr cell g) {d : MachineData} {p : BitVec 64}
    (h : InLim (B.envAt k g d) B.dirty p)
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) : fw c p := by
  by_contra hfw
  rw [hd] at h
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [regions_gh (k := k) hrs hg] at hb
  have hnwF : NoWrap (c.R - 8#64) (frameBytes + 8) := H.frame.noWrap
  have hnwS : NoWrap c.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
  have hpF : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (frameBytes + 8) :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  have hin : ∀ j n, 8 ≤ j → j + n ≤ frameBytes + 8 → (c.R - 8#64).toNat + j ≤ p.toNat →
      p.toNat < (c.R - 8#64).toNat + j + n → InRange (c.R + BitVec.ofNat 64 (j - 8)) n p := by
    intro j n hj hjn hlo hhi
    have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R - 8#64) (i := j)
      (by unfold NoWrap at hnwF; omega)
    rw [FrameAddress.sub8_add _ _ hj] at e
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold NoWrap at hnwF; omega), e]
    omega
  simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
  · refine hfw (.inl ?_)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · exact hfw (.inr (.inl (hin 200 errBytes (by decide) (by decide) h1 h2)))
  · exact hfw (.inr (.inr (hin 536 4 (by decide) (by decide) h1 (by omega))))
  · have hpS : InRange c.sa 272 p := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS]; omega
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnwS
      (H.frame.seg _ List.mem_cons_self) hp hpS

/-- `ExecError::new`'s ghosts beside its results are the cut's. -/
theorem gC_err {E : Env} {d : MachineData} {j : Nat} (h40 : j ≠ 40) (h42 : j ≠ 42) :
    gC [] [] errRes E d j = E.vars j := by
  have e40 : (40 == j) = false := beq_false_of_ne fun h ↦ h40 h.symm
  have e42 : (42 == j) = false := beq_false_of_ne fun h ↦ h42 h.symm
  simp only [gC, List.find?_nil, errRes, List.find?_cons, e40, e42]
  rfl

theorem Gh.err {g : Nat → BitVec 64} (hg : Gh c ptr cell g) {B : Cut2} {d d' : MachineData} :
    Gh c ptr cell (gC [] [] errRes (B.envAt k g d) d') := by
  have hne : ∀ j ∈ ghK, j ≠ 40 ∧ j ≠ 42 := by decide
  exact hg.of_eq fun j hj ↦ gC_err (hne j hj).1 (hne j hj).2

/-- **The error's first 12 bytes in registers** at an exit cut: `ra` the word at `192(%rsp)`
(ghost 40), `rb`'s low half the `u32` at `200(%rsp)` (ghost 42's low half). -/
theorem errIn_of {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH B P g st)
    (h0 : (B.envAt k g st.data).regions[0]? = some (c.R - 8#64, frameBytes + 8))
    {ra rb : Reg64} (hw40 : (⟨0, 200, 8, .var 40⟩ : Write) ∈ B.words)
    (hw42 : (⟨0, 208, 8, .var 42⟩ : Write) ∈ B.words) (hra : B.S.reg ra = some (.var 40))
    (hrb : B.S.reg rb = some (.un (.bytes 0 4) .W64 (.var 42))) :
    WordAt st.data.dmem (c.R + 192#64) 8 (reg st.data ra).toNat ∧
      WordAt st.data.dmem (c.R + 200#64) 4 ((reg st.data rb).setWidth 32).toNat := by
  have hb0 : (B.envAt k g st.data).base 0 = c.R - 8#64 := Env.base_eq h0
  have w40 := Arith.Put.cut_word hA hw40 (x := (g 40).toNat) rfl (by simpa using (g 40).isLt)
  have w42 := Arith.Put.cut_word hA hw42 (x := (g 42).toNat) rfl (by simpa using (g 42).isLt)
  rw [hb0, FrameAddress.sub8_add _ 200 (by decide)] at w40
  rw [hb0, FrameAddress.sub8_add _ 208 (by decide)] at w42
  refine ⟨?_, ?_⟩
  · have hr : reg st.data ra = g 40 := hA.m.regs ra _ hra
    rw [hr]
    exact w40
  · have hr : reg st.data rb = (Sym.un (.bytes 0 4) .W64 (.var 42)).eval (B.envAt k g st.data) :=
      hA.m.regs rb _ hrb
    have hlow := WalkMem.E3.wordAt_low (n := 4) (m := 4) w42
    have e : ((reg st.data rb).setWidth 32).toNat = (g 42).toNat % 256 ^ 4 := by
      rw [hr]
      simp only [Sym.eval, UnOp.apply, BitVec.toNat_setWidth]
      unfold Sym.bytesOf
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
      show (g 42).toNat % 2 ^ (8 * 4) % 2 ^ 64 % 2 ^ 32 = _
      omega
    rw [e]
    exact hlow


/-- The handler's end at an exit cut over `rs`, its dirty ranges `dirtyRs`, RSP `R`, R15 the
entry's: `ErrStep.err_out`'s side conditions. -/
theorem exit_conds (H : HandlerPre c) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = dirtyRs)
    {g : Nat → BitVec 64} (hg : Gh c ptr cell g) {d : MachineData} :
    (B.envAt k g d).regions[0]? = some (c.R - 8#64, frameBytes + 8) ∧
      (∀ p, InLim (B.envAt k g d) B.dirty p →
        InRange (frameReg c.R).1 (frameReg c.R).2 p → fw c p) :=
  ⟨by rw [regions_gh hrs hg]; rfl, fun _ h hp ↦ dirty_fw H hrs hd hg h hp⟩

/-- The lookup's bound at a cut over `rs`. -/
theorem bound_rs (H : HandlerPre c) {B : Cut2} (hrs : B.rs = rs)
    (hbd : B.bounds = [alignFact 4 16]) {g : Nat → BitVec 64} (hg : Gh c ptr cell g)
    {d : MachineData} : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [hbd, List.mem_singleton] at hq
  subst hq
  exact lk_bound H (Env.base_eq (by rw [regions_gh hrs hg]; rfl))

/-- A walk's writes in region 0 (`(0, lo, hi)`, `hi ≤ frameBytes + 8`) are frame bytes. -/
theorem lim_frame (H : HandlerPre c) {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64}
    (hg : Gh c ptr cell g) {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ frameBytes + 8) :
    ∀ a, InLim (B.envAt k g d) lim a → InRange (frameReg c.R).1 (frameReg c.R).2 a := by
  rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨hq0, hqh⟩ := hl q hq
  simp only [frameBytes] at hqh
  rw [hq0, regions_gh hrs hg] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1 h2
  exact FrameAddress.frame_of H.toHFrame (by omega) (by simp only [frameRegBytes]; omega)
    (by omega)

/-! ## `c ≥ MAX_CELLS` -/

/-- **The error exit 9716** from the cut after the first `ExecError::new`. -/
theorem err1_exit (hp : Placed code k) (H : HandlerPre c) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterErr (PErr c c.s outOfMemoryTag (Gh c ptr cell)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 9716) ∧
      ErrOut c (fw c) kept c.s (ErrIn c .rcx .rax outOfMemoryTag) st'.data) st := by
  obtain ⟨hg, -, hcap, -⟩ := hA.p
  refine hA.walk hp wAfterErr ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hl
    have hg' : Gh c ptr cell (gOf [] (afterErr.envAt k g st.data)) := hg.over (by decide)
    obtain ⟨h0, hd⟩ := exit_conds (k := k) (B := exitErr) (d := st'.data) H rfl rfl hg'
    obtain ⟨hB, hE⟩ := err_out (E := exitErr) (p := 5) (kept := kept) H.toHFrame hA hm hpc ok_errExit.1 ok_errExit.2 (by decide) rfl
      (bound_rs H rfl rfl hg') hg' h0 rfl
      (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; rfl) hd
    have hR := errIn_of (ra := .rcx) (rb := .rax) hB h0 (by decide) (by decide) rfl rfl
    exact .done _ ⟨hpc, ErrOut.of_body hE.toHandlerEnd (ErrBodyS.res hE.err
      fun _ h ↦ ⟨h, hR.1, hR.2⟩)⟩
  · obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
        (afterErr.envAt k g st.data) = false := hc.1
    rw [niche_ne (env := afterErr.envAt k g st.data) hcap] at h0
    exact absurd h0 (by decide)

/-- **`c ≥ MAX_CELLS`**: the call of `ExecError::new` from the entry, then the error exit 9716,
or a stop entry in the call. -/
theorem err1_at (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S) (H : HandlerPre c)
    (hh : HintAt c.m0.dmem c.q ptr cell) {st1 : MachineState}
    (hm : Match (E0 k c ptr cell) wEntry.S2 st1.data)
    (hpc : Stop.Ok (E0 k c ptr cell) k st1 (.call execErrorNewLabel 815)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 9716) ∧
      ErrOut c (fw c) kept c.s (ErrIn c .rcx .rax outOfMemoryTag) st.data) ∨ AtStop st) st1 := by
  have hA := entry_at (k := k) H hh
  have hg := gE_gh (ptr := ptr) (cell := cell) H
  obtain ⟨-, -, -, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_entryErr
  refine (err_call (tag := 6) (B := afterErr) (Q := Gh c ptr cell) hE H.toPieceCore hA rfl
    (by rw [E0_regions H]; rfl) (rs_mapped H rfl hg) (step_refl H fun _ ↦ rfl) rfl H.rsp H.on.df
    hm hpc rfl ok_entryErr.1 ok_entryErr.2.1
    (lim_frame H rfl hg (by decide)) ok_entryErr.2.2.1 hrsp hrdi hrcx
    ((hm.regs .rsi _ hrsi).trans hg.prog) ok_entryErr_tag rfl (by decide) (by decide) (by decide) rfl
    (fun _ ↦ bound_rs H rfl rfl hg.err) (fun _ ↦ hg.err)).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact (err1_exit hp H h2).mono fun _ h ↦ .inl h
  · exact .done _ (.inr h2)

/-! ## From the power -/

/-- **From the power**: `p = fp + ptr` below `MAX_CELLS`, the put's entry (`PWP`); past it,
`ExecError::new` with the machine at `growPow`'s, then the error exit 9593; or a stop entry. -/
theorem pw_next (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S) (H : HandlerPre c)
    (hh : HintAt c.m0.dmem c.q ptr cell) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH pw (PW c ptr cell) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 8 (Out c) NoH putE (PWP c ptr cell) g' st') ∨
      (st'.pc = Host.addrOf (k + 9593) ∧ maxCells ≤ c.fp + ptr ∧
        ErrOut c (fw c) kept (growPow c.s (cc c cell)).2 (ErrIn c .rax .rbx outOfMemoryTag)
          st'.data) ∨ AtStop st') st := by
  obtain ⟨hg, hdf, hcl, h41, σ1, h1, tb1, hs⟩ := hA.p
  obtain ⟨hfp, -, hpt, -⟩ := nums H hh
  have hLt := pLt_eval (env := pw.envAt k g st.data) hg.fp hg.ptr hfp hpt
  have hrsp0 : rspOf st.data = c.R := by
    show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ rfl]
    show (pw.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [Env.base_eq (by rw [regions_gh rfl hg]; rfl : (pw.envAt k g st.data).regions[0]? = _)]
    exact BitVec.sub_add_cancel _ _
  refine hA.walk hp wPw ⟨trivial, rfl, trivial⟩ ⟨fun st' hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- `p < MAX_CELLS`: the put's entry
    obtain ⟨hm, hc, hpc⟩ := hl
    have hc0 : (SBool.cmp .ult .W64 pSym (.lit 268435456)).eval (pw.envAt k g st.data) = true :=
      hc.1
    rw [hLt] at hc0
    have hpl : c.fp + ptr < 268435456 := of_decide_eq_true hc0
    have hsame : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦
      hm.sameOutside_within hA.wf (edgeOk2_lim ok_pwPut.1) q fun ⟨_, hq, _⟩ ↦ by cases hq
    have hg' : Gh c ptr cell (gOf [] (pw.envAt k g st.data)) := hg.over (by decide)
    refine .done _ (.inl ⟨_, hA.next (B := putE) (σ := []) (p := 5) (lim := []) hm hpc
      ok_pwPut.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (bound_rs H rfl rfl hg')
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_pwPut.2
        (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
      ⟨⟨hg', hm.df.trans hdf, hcl, ?_, σ1, h1, tb1, hs.of_same hsame⟩,
        by unfold maxCells; omega⟩⟩)
    show (sv [] 41).eval _ = _
    exact h41
  · -- `p ≥ MAX_CELLS`: `ExecError::new`
    obtain ⟨hm, hc, hpc⟩ := hl
    have hc0 : (SBool.cmp .ult .W64 pSym (.lit 268435456)).eval (pw.envAt k g st.data) = false :=
      hc.1
    rw [hLt] at hc0
    have hge : maxCells ≤ c.fp + ptr := by
      have := of_decide_eq_false hc0
      unfold maxCells
      omega
    obtain ⟨-, -, -, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_pwErr
    refine (err_call (tag := 6) (B := afterErr2) (Q := Gh c ptr cell) hE H.toPieceCore hA rfl
      (by rw [regions_gh rfl hg]; rfl) (rs_mapped H rfl hg) hs (growPow_own _ _) hrsp0 hdf
      hm hpc rfl ok_pwErr.1 ok_pwErr.2.1
      (lim_frame H rfl hg (by decide)) ok_pwErr.2.2.1 hrsp hrdi hrcx
      ((hm.regs .rsi _ hrsi).trans hg.prog) ok_pwErr_tag rfl (by decide) (by decide) (by decide) rfl
      (fun _ ↦ bound_rs H rfl rfl hg.err) (fun _ ↦ hg.err)).bind fun st2 h2 ↦ ?_
    rcases h2 with hA2 | h2
    · obtain ⟨hg2, -, hcap, -⟩ := hA2.p
      refine hA2.walk hp wAfterErr2 ⟨trivial, trivial, trivial⟩
        ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
      · obtain ⟨hm2, -, hpc2⟩ := hl
        have hg' : Gh c ptr cell (gOf [] (afterErr2.envAt k _ st2.data)) := hg2.over (by decide)
        obtain ⟨h0, hd⟩ := exit_conds (k := k) (B := exitErr2) (d := st'.data) H rfl rfl hg'
        obtain ⟨hB, hE'⟩ := err_out (E := exitErr2) (p := 5) (kept := kept) H.toHFrame hA2 hm2 hpc2 ok_errExit2.1 ok_errExit2.2
          (by decide) rfl (bound_rs H rfl rfl hg') hg' h0 rfl
          (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; rfl) hd
        have hR := errIn_of (ra := .rax) (rb := .rbx) hB h0 (by decide) (by decide) rfl rfl
        exact .done _ (.inr (.inl ⟨hpc2, hge, ErrOut.of_body hE'.toHandlerEnd
          (ErrBodyS.res hE'.err fun _ h ↦ ⟨h, hR.1, hR.2⟩)⟩))
      · obtain ⟨-, hc, -⟩ := hl
        have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
            (afterErr2.envAt k _ st2.data) = false := hc.1
        rw [niche_ne (env := afterErr2.envAt k _ st2.data) hcap] at h0
        exact absurd h0 (by decide)
    · exact .done _ (.inr (.inr h2))

end

end ProverX64V3Clmul.Execute.SegWalk.CellAddress
