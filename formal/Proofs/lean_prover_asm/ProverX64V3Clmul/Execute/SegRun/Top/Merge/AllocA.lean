module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadA

/-!
# `merge`'s head in `segments::run` (x86-64): `wAllocA`, from `cAllocA` to the copy loops

At `cAllocA` (`2259`, `HeadAP`) `__rust_alloc(8 nn, 8)` has returned `A` (RAX, ghost `70`). Its
walk `wAllocA` stores `A` at the frame's word `128` and has three leaves (`allocA_leaves`):

- `4967` when `A` is null: `raw_vec::handle_error`, a stop entry (`wStop4967_ok`), so the run
  stops (`stop_leaf_frame`, from `stop_frame`: the stop's walk from the frame `stopFr`);
- `2275` (`cVecA`, `k1`) when `nn ≥ 8`, `2306` (`cOneA`, `k2`) when `nn < 8`, both with `A ≠ 0`
  and memory changed only in `limA` (the frame's word `128`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)

open ProverAsm.Statement (allocFailureEntries)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier (Region)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

public section

/-! ## The conditions -/

section

variable [Host]

/-- The count at the frame's word `224` tested against `8` (`cmpq $8, 224(%rsp)`). -/
theorem ge8_232 {E : Env} {n : Nat} (hl : E.load 0 232 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    {b : Bool} (h : (SBool.cmp .ult .W64 (.load 0 232 8) (.lit 8)).not.eval E = b) :
    8 ≤ n ↔ b = true := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn] at h
  subst h
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  rfl

/-- A pointer tested against null (`testq %rax, %rax`). -/
theorem cond_nz {E : Env} {x : Nat} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var x) (.var x)) (.lit 0)).eval E = b) :
    E.vars x = 0#64 ↔ b = true := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h
  subst h
  simp

end

/-! ## A stop entry's call from the frame -/

section

variable [Host] {k : Nat}

/-- **A stop entry's call**: from a state at directive `j` whose walk from the frame (`stopFr`, RSP
`8` into its `2456` bytes, data memory, not wrapping) is one call of `raw_vec::handle_error` with a
layout's alignment in RDI, the run ends there. -/
theorem stop_frame {e : Nat} (hp : PlacedBut e code k) [F : FenceAt e code jumpTargets []] {j : Nat} {lf : Leaf} {l : Label} {ri : Nat}
    (hw : run code jumpTargets [] j stopFr = some [lf]) (hs : lf.stop = .call l ri)
    (hl : l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ ∃ x, lf.S.reg .rdi = some x ∧ (x = .lit 8 ∨ x = .reg .r14))
    {st : MachineState} (h14 : lf.S.reg .rdi = some (.reg .r14) → reg st.data .r14 = 8#64) (hpc : st.pc = Host.addrOf (k + j))
    (href : Host.refuses) (hnw : NoWrap (rspOf st.data - 8#64) 2456)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 2456)
    (hi : j ∉ F.B := by first | decide +kernel | exact of_decide_eq_true rfl) :
    Eventually (step1 Host.exe) AllocAbort st := by
  let env := Env.ofMachine st.data [(rspOf st.data - 8#64, 2456)] (fun _ => 0)
    (Host.addrOf (k + ri)).toBitVec
  have hwf : env.WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hnw
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hmap i hi
    · match r, r', hr, hr' with
      | 0, 0, _, _ => exact absurd rfl hne
  refine hp.walkFrom hi hw hwf (fun lf' hlf => ?_) hpc ?_ fun lf' hlf st' hh => ?_
  · rw [List.mem_singleton] at hlf
    subst hlf
    rw [hs]
    rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = (rspOf st.data - 8#64) + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  · rw [List.mem_singleton] at hlf
    subst hlf
    have h := hh.2.2
    rw [hs] at h
    refine .done _ (.of_raw (hl.1 ▸ h.1) ?_ href)
    have h8 : reg st'.data .rdi = 8#64 := by
      obtain ⟨-, x, hx, rfl | rfl⟩ := hl
      · exact hh.1.regs .rdi _ hx
      · exact (hh.1.regs .rdi _ hx).trans (h14 hx)
    rw [h8]
    decide

variable {c : Ctx}

/-- **A leaf at a stop directive** from a template of `Serial.sc` with `Sofar` at its machine, RSP
`R` (`8` into the frame): the stop's walk (`stop_frame`). -/
theorem stop_leaf_frame {e : Nat} (hp : PlacedBut e code c.k) [F : FenceAt e code jumpTargets []] {C : Cut2} {i : Nat} {regs : List (Reg64 × Sym)}
    {words : List Write} {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)} {ro born : List Nat}
    {vregs : List (RegMm × List Sym)} {ret : Nat} {labs : List (Label × Nat)}
    {bnds : List (Sym × Nat)} {dty : List (Nat × Nat × Nat)}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH C P g st c.rel)
    (hC : C = Serial.sc i regs words rs al ro born vregs ret labs bnds dty) {σ : RtState}
    {lv : List Region} {tb : Option GPowHdr} (hso : Sofar c σ lv tb st.data.dmem) {S : SState}
    {st' : MachineState} (hm : Match (C.envAt c.k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {j : Nat} {lf : Leaf} {l : Label} {ri : Nat}
    (hw : run code jumpTargets [] j stopFr = some [lf]) (hs : lf.stop = .call l ri)
    (hl : l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ ∃ x, lf.S.reg .rdi = some x ∧ (x = .lit 8 ∨ x = .reg .r14))
    (h14 : lf.S.reg .rdi = some (.reg .r14) → reg st'.data .r14 = 8#64) (hpc : st'.pc = Host.addrOf (c.k + j))
    (href : Host.refuses) (hi : j ∉ F.B := by first | decide +kernel | exact of_decide_eq_true rfl) :
    Eventually (step1 Host.exe) AllocAbort st' := by
  have hb0 := (sc_at hA hC).2
  have hr : rspOf st'.data = c.R := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (C.envAt c.k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [hb0]
    exact BitVec.sub_add_cancel _ _
  have hr8 : rspOf st'.data - 8#64 = c.R - 8#64 := by rw [hr]
  refine stop_frame hp hw hs hl h14 hpc href ?_ (fun i hi ↦ ?_) hi
  · obtain ⟨-, hR8, -, h1, h2⟩ := hso.toNats
    have h48 : 2448 ≤ (rspOf c.m0).toNat := by
      have e : (2448 : Nat) ≤ segRunFrame := Nat.le_add_right _ _
      exact Nat.le_trans e (Nat.le_trans (Nat.le_add_left _ _) h1)
    clear h1
    unfold NoWrap at h2 ⊢
    rw [hr8, hR8]
    generalize (rspOf c.m0).toNat = r at *
    generalize (2 : Nat) ^ 64 = N at *
    omega
  · rw [hr8]
    exact hm.kept_ro hA.wf _ (hso.stack_mapped (hso.frame_stack (inRange_off0 hi)))

end

/-! ## `wAllocA` -/

section

variable [Host] {c : Ctx}

/-- **`A` at the frame's word `128`** after a leaf of a walk from `cAllocA` that stores ghost `70`
there (`wAllocA_store`). -/
theorem allocA_word128 {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocA P g st c.rel)
    {S : SState} (hm : Match (cAllocA.envAt c.k g st.data) S st'.data)
    (hw : ∀ i < 8, findWrite 0 (136 + i) S.mem = some (.var 70, i)) :
    WordAt st'.data.dmem (c.R + 128#64) 8 (g 70).toNat := by
  have hr0 : (cAllocA.envAt c.k g st.data).regions[0]? = some (g 17, Serial.frameSize + 8) := rfl
  have hg17 : g 17 = c.R - 8#64 := (Env.base_eq hr0).symm.trans (sc_at hA rfl).2
  have h := ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm.bytesAt_write hr0 (by decide) hw)
  rw [hg17, show BitVec.ofNat 64 136 = BitVec.ofNat 64 (128 + 8) from rfl, frame_add] at h
  exact h

/-- **`wAllocA`'s step** from `cAllocA` with `HeadAP`: a null `A` (ghost `70`) stops the run
(`R` holds at a stop: `hR`); otherwise, with `nn` at the frame's word `224`, the machine is at
`cVecA` for `nn ≥ 8` (`k1`) or `cOneA` for `nn < 8` (`k2`), `A ≠ 0`, memory as at `cAllocA` but
the frame's word `128` (`limA`). -/
theorem allocA_leaves [ObPin] (hp : PlacedBut 3626 code c.k) {s t yp : WalkState GPow} {p : Prediction Arg}
    {n j : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
    {tb : Option GPowHdr} {lines : Nat → BitVec 64 × Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocA
      (HeadAP c s t yp p n j es' bl own tb lines) g st c.rel)
    {R : MachineState → Prop} (hR : ∀ st', AllocAbort st' → R st')
    (k1 : ∀ st' : MachineState, 8 ≤ min p.at2.cursors.length p.dcur.length → g 70 ≠ 0 →
      Match (cAllocA.envAt c.k g st.data) wAllocA.S1 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cAllocA.envAt c.k g st.data) limA) →
      st'.pc = Host.addrOf (c.k + cVecA.i) → Eventually (step1 Host.exe) R st')
    (k2 : ∀ st' : MachineState, min p.at2.cursors.length p.dcur.length < 8 → g 70 ≠ 0 →
      Match (cAllocA.envAt c.k g st.data) wAllocA.S2 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cAllocA.envAt c.k g st.data) limA) →
      st'.pc = Host.addrOf (c.k + cOneA.i) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set E := cAllocA.envAt c.k g st.data
  obtain ⟨-, -, -, σ', xb, hxb, hH, -⟩ := hA.p
  have hrax : reg st.data .rax = g 70 := hA.m.regs .rax (.var 70) rfl
  have hb0 : E.base 0 = c.R - 8#64 := (sc_at hA rfl).2
  obtain ⟨hn60, h224, -⟩ := hH.setup
  have l232 : E.load 0 232 8 = BitVec.ofNat 64 (min p.at2.cursors.length p.dcur.length) :=
    frame_load hb0 h224
  have hn64 : min p.at2.cursors.length p.dcur.length < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hn60 (Nat.pow_le_pow_right (by decide) (by decide))
  have hnz : ∀ {b : Bool},
      (SBool.cmp .eq .W64 (.bin .and .W64 (.var 70) (.var 70)) (.lit 0)).eval E = b →
      b = false → g 70 ≠ 0 := fun hc hb h0 ↦ by
    have := (cond_nz hc).mp h0
    rw [hb] at this
    exact absurd this (by decide)
  obtain ⟨lf, l, ri, hw, hs, hl, h1⟩ := wStop4967_ok
  refine At2.walkB hp hA wAllocA ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `4967`: `A` null, `handle_error`
    exact (stop_leaf_frame hp hA rfl hH.sofar hm wAllocA_rsp0 hw hs ⟨hl, _, h1, .inr rfl⟩
      (fun _ ↦ hm.regs .r14 _ wAllocA_r14) hpc
      (hxb.resolve_right fun h ↦ h.1 (hrax.trans ((cond_nz hc.1).mpr rfl))).2.2).mono fun _ h ↦ hR _ h
  · -- `2275` (`cVecA`): `nn ≥ 8`
    exact k1 st' ((ge8_232 l232 hn64 hc.1).mpr rfl) (hnz hc.2.1 rfl) hm
      (hm.sameOutside_within hA.wf wAllocA_within.1) hpc
  · -- `2306` (`cOneA`): `nn < 8`
    exact k2 st' (Nat.lt_of_not_le fun h ↦ absurd ((ge8_232 l232 hn64 hc.1).mp h) (by decide))
      (hnz hc.2.1 rfl) hm (hm.sameOutside_within hA.wf wAllocA_within.2) hpc

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
