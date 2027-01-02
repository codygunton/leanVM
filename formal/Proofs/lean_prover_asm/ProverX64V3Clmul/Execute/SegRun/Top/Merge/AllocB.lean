module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopAStep
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `merge`'s head in `segments::run` (x86-64): `wSteps` and `wAllocB`

At `cSteps` (`2317`) `run.steps += r.steps` (`segments.rs:374`, the `Run`'s word `264` plus
output `j`'s, `stepsSum`); its walk `wSteps` has three leaves (`steps_step`):

- `4339` (`cFailA`, `k0`) when the sum is past `MAX_STEPS = 2 ^ 27` (`cond_over`);
- `2437` (`cCmp`, `k1`) when the run has no streams (`len`, ghost `52`, zero; `B` the dangling
  `8`);
- the call of `__rust_alloc(8 len, 8)` returning to `2339` (`cAllocB`, `k2`) otherwise
  (`steps_allocB`, as `allocA_step` from `cHead`: `limS`'s frame words are the call's stack, the
  `Run`'s word `264` one of the objects').

Each writes only `limS`. At `cAllocB` `__rust_alloc` has returned `B` (RAX, ghost `73`); its
walk `wAllocB` writes nothing and has four leaves (`allocB_step`):

- `5086` when `B` is null: a stop entry (`wStop5086_ok`), so the run stops (`stop_leaf_frame`);
- `2363` (`cVecB16`, `k16`) when `len ≥ 17`, `2413` (`cVecB4`, `k4`) when `5 ≤ len < 17`,
  `2430` (`cOneB`, `k1`) when `len < 5`, all with `B ≠ 0` (`cond_ge`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

open ProverAsm.Statement (allocFailureEntries)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier (Region)

open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Trace (ofNat_toNat')

public section

/-! ## The conditions -/

section

variable [Host]

/-- `run.steps + r.steps`: the `Run`'s word `264` (region `4`) plus output `j`'s (region `13`). -/
@[expose] def stepsSum : Sym := .bin .add .W64 (.load 13 264 8) (.load 4 264 8)

/-- **A count past `MAX_STEPS`** (`2 ^ 27`, unsigned `cmp`, `ja`). -/
theorem cond_over {E : Env} {x : Sym} {b : Bool}
    (h : (SBool.and (SBool.cmp .ult .W64 x (.lit 134217728)).not
      (SBool.cmp .eq .W64 x (.lit 134217728)).not).eval E = b) :
    134217728 < (x.eval E).toNat ↔ b = true := by
  have e : (BitVec.ofNat 64 134217728).toNat = 134217728 := by
    rw [BitVec.toNat_ofNat]
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at h
  subst h
  generalize x.eval E = v
  simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, BitVec.toNat_ne, e]
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · intro h
    omega

/-- **A count at least `k`** (unsigned `cmp`, `jae`). -/
theorem cond_ge {E : Env} {x : Sym} {k : Nat} (hk : k < 2 ^ 64) {b : Bool}
    (h : (SBool.cmp .ult .W64 x (.lit k)).not.eval E = b) : k ≤ (x.eval E).toNat ↔ b = true := by
  have e : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hk
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at h
  subst h
  generalize x.eval E = v
  simp only [Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, e]
  exact Nat.not_lt.symm

end

/-! ## `wSteps` -/

section

variable [Host] {c : Ctx}

/-- **`wSteps`'s step** from `cSteps` (ghosts `g`): with the steps' sum (`stepsSum`) past
`2 ^ 27` the machine is at `cFailA` (`k0`); else with no streams (`g 52 = 0`) at `cCmp` (`k1`),
with some it calls `__rust_alloc` (`k2`, the call's leaf); memory changed only in `limS`. -/
theorem steps_step (hp : PlacedBut 3626 code c.k) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps P g st c.rel) {R : MachineState → Prop}
    (k0 : ∀ st' : MachineState, 134217728 < (stepsSum.eval (cSteps.envAt c.k g st.data)).toNat →
      Match (cSteps.envAt c.k g st.data) wSteps.S0 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cSteps.envAt c.k g st.data) limS) →
      st'.pc = Host.addrOf (c.k + cFailA.i) → Eventually (step1 Host.exe) R st')
    (k1 : ∀ st' : MachineState, (stepsSum.eval (cSteps.envAt c.k g st.data)).toNat ≤ 134217728 →
      g 52 = 0#64 → Match (cSteps.envAt c.k g st.data) wSteps.S1 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cSteps.envAt c.k g st.data) limS) →
      st'.pc = Host.addrOf (c.k + cCmp.i) → Eventually (step1 Host.exe) R st')
    (k2 : ∀ st1 : MachineState, (stepsSum.eval (cSteps.envAt c.k g st.data)).toNat ≤ 134217728 →
      g 52 ≠ 0#64 → Match (cSteps.envAt c.k g st.data) wSteps.S2 st1.data →
      SameOutside st.data.dmem st1.data.dmem (InLim (cSteps.envAt c.k g st.data) limS) →
      Stop.Ok (cSteps.envAt c.k g st.data) c.k st1 (.call rustAllocLabel 2339) →
      Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st := by
  set E := cSteps.envAt c.k g st.data
  have hle : ∀ {b : Bool}, (SBool.and (SBool.cmp .ult .W64 stepsSum (.lit 134217728)).not
      (SBool.cmp .eq .W64 stepsSum (.lit 134217728)).not).eval E = b → b = false →
      (stepsSum.eval E).toNat ≤ 134217728 := fun hc hb ↦
    Nat.le_of_not_lt fun h ↦ absurd ((cond_over hc).mp h) (by rw [hb]; decide)
  refine At2.walkB hp hA wSteps ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `4339` (`cFailA`): past `MAX_STEPS`
    exact k0 st' ((cond_over hc.1).mpr rfl) hm (hm.sameOutside_within hA.wf wSteps_within.1) hpc
  · -- `2437` (`cCmp`): no streams
    exact k1 st' (hle hc.2.1 rfl) ((cond_nz hc.1).mpr rfl) hm
      (hm.sameOutside_within hA.wf wSteps_within.2.1) hpc
  · -- the call of `__rust_alloc(8 len, 8)`
    exact k2 st1 (hle hc.2.1 rfl) (fun h ↦ absurd ((cond_nz hc.1).mp h) (by decide)) hm
      (hm.sameOutside_within hA.wf wSteps_within.2.2) hpc

/-- **`wSteps`'s call of `__rust_alloc(8 len, 8)`**, from `cSteps` (ghosts `g`, `BaseG`) with
`Sofar` and `TABLE` in place at the template's machine `st`, `len` the ghost `52` (`0 < len`,
`8 len < 2 ^ 64`), output `j`'s address (ghost `45`) at the frame's word `176`, and the
template's regions but the writable ones neither the runtime's nor on the call's stack (`hro`):
from the leaf, the call returns to `cAllocB` with the facts `P'`, given from the allocation
(`Allocated`), `Sofar` after it and the direction flag clear (`hP'`). As `allocA_step` from
`cHead`; the leaf's writes (`limS`) are the frame's words (the call's stack) and the `Run`'s word
`264` (an object). -/
theorem steps_allocB (hL : Layout c) (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame))
    {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g)
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps P g st c.rel)
    {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    (hso : Sofar c σ lv tb st.data.dmem) (htb : DlogTableAt σ st.data.dmem tb)
    (hdf : st.data.df = false) (hlen : 8 * (g 52).toNat < 2 ^ 64) (hpos : g 52 ≠ 0#64)
    (h176 : WordAt st.data.dmem (c.R + 176#64) 8 (g 45).toNat)
    (hro : ∀ r b n, (cSteps.regions g)[r]? = some (b, n) → r ∉ wIdx → ∀ i < n,
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i))
    {st1 : MachineState} (hm : Match (cSteps.envAt c.k g st.data) wSteps.S2 st1.data)
    (hsoL : SameOutside st.data.dmem st1.data.dmem (InLim (cSteps.envAt c.k g st.data) limS))
    (hpc : Stop.Ok (cSteps.envAt c.k g st.data) c.k st1 (.call rustAllocLabel 2339))
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ (st2 : MachineState) (σ' : RtState) (al : BitVec 64 → Prop),
      Allocated c.rt (c.S + WalkMem.walkFrame) σ σ' st1.data st2.data (reg st2.data .rax)
        (8 * (g 52).toNat) al Host.refuses →
      (reg st2.data .rax = 0 ∧ Sofar c σ' lv tb st2.data.dmem ∨
        reg st2.data .rax ≠ 0 ∧
          Sofar c σ' ((reg st2.data .rax, 8 * (g 52).toNat) :: lv) tb st2.data.dmem) →
      st2.data.df = false →
      P' (gC [] [(.rax, 73)] [] (cSteps.envAt c.k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocB P'
      (gC [] [(.rax, 73)] [] (cSteps.envAt c.k g st.data) st2.data) st2 c.rel) st1 := by
  set E := cSteps.envAt c.k g st.data
  obtain ⟨hrspS, hrdiS, hrsiS⟩ := wSteps_callRegs
  have hb0 : E.base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hRS : cSteps.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
  have hreg0 : (cSteps.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hRS]; rfl
  have hreg4 : (cSteps.regions g)[4]? = some (c.ra, 288) := by rw [hRS]; rfl
  have havoid : avoid cSteps.toCut 0 184 192 limS = true := by decide
  -- RSP, RDI, RSI at the call
  have hrsp1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrspS]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : (reg st1.data .rdi).toNat = 8 * (g 52).toNat := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ hrdiS]
    show (BinOp.apply .mul .W64 (g 52) (BitVec.ofNat 64 8)).toNat = _
    rw [mul8_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  have hrsi1 : reg st1.data .rsi = 8#64 := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsiS]
    rfl
  have hlen0 : (g 52).toNat ≠ 0 := fun h ↦ hpos (BitVec.eq_of_toNat_eq (by simp [h]))
  -- `Sofar` and `TABLE` at the leaf: it wrote the frame's words (the call's own stack) and the
  -- `Run`'s word `264` (an object)
  have hW : ∀ p, InLim E limS p → Wable c lv p := by
    intro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [limS, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl (frameLim_scratch hso (show E.regions[0]? = _ from hreg0)
        (lim := [(0, 0, 8)]) (by decide) ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · exact .inl (frameLim_scratch hso (show E.regions[0]? = _ from hreg0)
        (lim := [(0, 96, 100)]) (by decide) ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · have h1' : b.toNat + 264 ≤ p.toNat := h1
      have h2' : p.toNat < b.toNat + 272 := h2
      obtain ⟨rfl, -⟩ :=
        Prod.mk.inj (Option.some.inj ((show E.regions[4]? = _ from hreg4).symm.trans hb))
      refine .inr ⟨(c.ra, runBytes), List.mem_append_left _ (by simp [objRegions]),
        (ProverX64V3Clmul.Runtime.inRange_iff
          (hA.wf.noWrap 4 c.ra 288 (show E.regions[4]? = _ from hreg4))).mpr ⟨?_, ?_⟩⟩
      · clear hlen
        omega
      · show p.toNat < c.ra.toNat + 288
        clear hlen
        omega
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 : Sofar c σ lv tb st1.data.dmem := hso.write hW hsoL hk1
  have htb1 : DlogTableAt σ st1.data.dmem tb :=
    htb.of_agree fun p hp ↦ hsoL p fun hl ↦ (hso.wOk p (hW p hl)).2.1 hp
  have hPc : RtPre c.rt (c.S + WalkMem.walkFrame) σ st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧
      PowTwo (reg st1.data .rsi).toNat ∧ CallRule st1.data :=
    ⟨hso1.rtPre_callee hrsp1, by rw [hrdi1]; omega, ⟨3, by rw [hrsi1]; rfl⟩, hso.callRule hL hrsp1 (hm.df.trans hdf)⟩
  -- the template's regions: data memory, neither the runtime's nor on the callee's stack
  have hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
    fun r b n hr i hi ↦ hk1 _ (hA.wf.mapped r b n hr i hi)
  have happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratch st1.data (c.S + WalkMem.walkFrame) (b + BitVec.ofNat 64 i) := by
    intro r b n hr i hi
    by_cases hwi : r ∈ wIdx
    · have hb : (Top.baseRegions c)[r]? = some (b, n) :=
        (hg.region_base (i := 2317) (regs := headRegs) (words := hw) (rs := [outR])
          (al := [outAl]) (ro := []) (born := []) (vregs := []) (ret := 2339) (labs := [])
          (bnds := []) (dty := []) (wIdx_lt r hwi)).symm.trans hr
      have hno := not_out_of_wIdx hwi hb hi
      exact ⟨fun ho ↦ hno (hso1.out_of_own ho),
        fun hs ↦ hno (hso1.out_of_calleeScratch hL hrsp1 hs)⟩
    · obtain ⟨h1, h2⟩ := hro r b n hr hwi i hi
      exact ⟨h1, fun hs ↦ h2 (scratchRet_of_scratch (scratch_callee hrsp1 hs))⟩
  -- output `j`'s address at the frame's word `176`, kept by the leaf
  have hin176 : ∀ i < 8, c.R + 176#64 + BitVec.ofNat 64 i =
      c.R - 8#64 + BitVec.ofNat 64 (176 + i + 8) := fun i _ ↦ by
    rw [frame_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hfr0 : ∀ i < 8, ¬ InLim E limS (c.R + 176#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hin176 i hi]
    exact not_inLim hA.wf hreg0 (by decide) havoid (by omega) (by omega)
  refine At2.call (B := cAllocB) (P' := P') (H' := NoH) hA hm hpc (hRA σ) hPc rfl
    (σ := []) (res := [(.rax, 73)]) (resM := []) (p := 14)
    (lim := Serial.writable) (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (c.S + WalkMem.walkFrame) a ∨ False ∨
      (st1.data.dmem.get? a).isNone) wSteps_edges.2.2 fun st2 ⟨⟨σ', hal⟩, hdf2⟩ ↦ ?_
  rw [hrdi1] at hal
  have hpost := hal.1
  set g' := gC [] [(.rax, 73)] [] E st2.data
  have hgl : ∀ j, j ≠ 73 → g' j = g j := fun j h1 ↦ gC_rax (fun _ ↦ rfl) h1
    fun q hq ↦ absurd hq List.not_mem_nil
  have hg' : BaseG c it g' := baseG_of_low hg fun j hj ↦ hgl j (by omega)
  have h45 : g' 45 = g 45 := hgl 45 (by decide)
  have hR : cAllocB.regions g' = Top.baseRegions c ++ [(g' 45, 584)] :=
    hg'.regions 2339 ((.rax, .var 73) :: startRegs) hw [outR] [outAl] [] [] [] 0 [] [] []
  have hb0' : (cAllocB.envAt c.k g' st2.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cAllocB.regions g')[0]? = _ by rw [hR]; rfl)
  have hb13 : (cAllocB.envAt c.k g' st2.data).base 13 = g 45 := by
    rw [← h45]
    exact Env.base_eq (n := 584) (show (cAllocB.regions g')[13]? = _ by rw [hR]; rfl)
  -- the frame is kept by the call: on the call's own stack, above the callee's
  have hfr1 : ∀ p, InRange (c.R - 8#64) 2456 p → st2.data.dmem.get? p = st1.data.dmem.get? p :=
    fun p hp ↦ hpost.2.2.2.1 p fun h ↦ by
      rcases h with h | h | h | h
      · exact hso1.rtPre.2.2.2.1 p (hso1.frame_stack hp) h
      · exact hso1.out_of_calleeScratch hL hrsp1 h ⟨_, List.mem_cons_self, hp⟩
      · exact h
      · have := hso1.stack_mapped (hso1.frame_stack hp)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  have h176' : WordAt st2.data.dmem (c.R + 176#64) 8 (g 45).toNat :=
    h176.of_agree fun i hi ↦ (hfr1 (c.R + 176#64 + BitVec.ofNat 64 i) (by
      rw [hin176 i hi]; exact inRange_of_lt (by norm_num) (by omega))).trans (hsoL _ (hfr0 i hi))
  have hRb : ∀ r, r < 13 → (cAllocB.envAt c.k g' st2.data).regions[r]? = (Top.baseRegions c)[r]? :=
    fun r hr ↦ hg'.region_base (i := 2339) (regs := (.rax, .var 73) :: startRegs)
      (words := hw) (rs := [outR]) (al := [outAl]) (ro := []) (born := []) (vregs := []) (ret := 0)
      (labs := []) (bnds := []) (dty := []) hr
  refine ⟨hso1.allocEff hL hrsp1 hpost hmapped happ, (fun q hq ↦ by cases hq),
    fresh2_none (by decide), fun q hq ↦ ?_, fun q hq ↦ ?_, fun a h ↦ ?_,
    hP' st2 σ' _ hal (hso1.alloc hrsp1 htb1 hal) hdf2⟩
  · -- the alias: output `j` at the frame's word `176`
    obtain rfl : q = outAl := List.mem_singleton.mp hq
    show (cAllocB.envAt c.k g' st2.data).load 0 (176 + 8) 8 =
      (cAllocB.envAt c.k g' st2.data).base 13 + BitVec.ofInt 64 0
    rw [frame_load hb0' h176', hb13, ofNat_toNat', show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
      BitVec.add_zero]
  · -- the bounds: the spills' and the constants' alignment
    have hq' : q ∈ Serial.spillAligned ++ [] := hq
    rw [List.append_nil] at hq'
    exact spill_ok hg' hL ((hRb 0 (by decide)).trans rfl) ((hRb 10 (by decide)).trans rfl)
      ((hRb 11 (by decide)).trans rfl) q hq'
  · -- the frame
    rw [List.append_nil] at h
    exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) wSteps_covB
      (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)

end

/-! ## `wAllocB` -/

section

variable [Host] {c : Ctx}

/-- **`wAllocB`'s step** from `cAllocB` (ghosts `g`, `Sofar` at its memory): a null `B` (ghost
`73`) stops the run (`R` holds at a stop: `hR`); otherwise, `len` the ghost `52`, the machine is at
`cVecB16` for `len ≥ 17` (`k16`), `cVecB4` for `5 ≤ len < 17` (`k4`) or `cOneB` for `len < 5`
(`k1`), `B ≠ 0`, memory as at `cAllocB`. -/
theorem allocB_step (hp : PlacedBut 3626 code c.k) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocB P g st c.rel) {σ : RtState}
    {lv : List Region} {tb : Option GPowHdr} (hso : Sofar c σ lv tb st.data.dmem)
    {R : MachineState → Prop} (hR : ∀ st', AllocAbort st' → R st') (hnull : g 73 = 0 → Host.refuses)
    (k16 : ∀ st' : MachineState, 17 ≤ (g 52).toNat → g 73 ≠ 0 →
      Match (cAllocB.envAt c.k g st.data) wAllocB.S1 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cAllocB.envAt c.k g st.data) []) →
      st'.pc = Host.addrOf (c.k + cVecB16.i) → Eventually (step1 Host.exe) R st')
    (k4 : ∀ st' : MachineState, 5 ≤ (g 52).toNat → (g 52).toNat < 17 → g 73 ≠ 0 →
      Match (cAllocB.envAt c.k g st.data) wAllocB.S2 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cAllocB.envAt c.k g st.data) []) →
      st'.pc = Host.addrOf (c.k + cVecB4.i) → Eventually (step1 Host.exe) R st')
    (k1 : ∀ st' : MachineState, (g 52).toNat < 5 → g 73 ≠ 0 →
      Match (cAllocB.envAt c.k g st.data) wAllocB.S3 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cAllocB.envAt c.k g st.data) []) →
      st'.pc = Host.addrOf (c.k + cOneB.i) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set E := cAllocB.envAt c.k g st.data
  have hnz : ∀ {b : Bool},
      (SBool.cmp .eq .W64 (.bin .and .W64 (.var 73) (.var 73)) (.lit 0)).eval E = b →
      b = false → g 73 ≠ 0 := fun hc hb h0 ↦ by
    have := (cond_nz hc).mp h0
    rw [hb] at this
    exact absurd this (by decide)
  have hge : ∀ {k : Nat} {b : Bool}, k < 2 ^ 64 →
      (SBool.cmp .ult .W64 (.var 52) (.lit k)).not.eval E = b → (k ≤ (g 52).toNat ↔ b = true) :=
    fun hk hc ↦ cond_ge hk hc
  obtain ⟨lf, l, ri, hw, hs, hl, h1⟩ := wStop5086_ok
  refine At2.walkB hp hA wAllocB ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `5086`: `B` null, a stop entry
    exact (stop_leaf_frame hp hA rfl hso hm wAllocB_rsp0 hw hs ⟨hl, _, h1, .inl rfl⟩
      (fun h ↦ absurd (h1.symm.trans h) (by simp)) hpc
      (hnull ((cond_nz hc.1).mpr rfl))).mono fun _ h ↦ hR _ h
  · -- `2363` (`cVecB16`): `len ≥ 17`
    exact k16 st' ((hge (by norm_num) hc.1).mpr rfl) (hnz hc.2.2.1 rfl) hm
      (hm.sameOutside_within hA.wf wAllocB_within.1) hpc
  · -- `2413` (`cVecB4`): `5 ≤ len < 17`
    exact k4 st' ((hge (by norm_num) hc.2.1).mpr rfl)
      (Nat.lt_of_not_le fun h ↦ absurd ((hge (by norm_num) hc.1).mp h) (by decide))
      (hnz hc.2.2.1 rfl) hm (hm.sameOutside_within hA.wf wAllocB_within.2.1) hpc
  · -- `2430` (`cOneB`): `len < 5`
    exact k1 st' (Nat.lt_of_not_le fun h ↦ absurd ((hge (by norm_num) hc.1).mp h) (by decide))
      (hnz hc.2.1 rfl) hm (hm.sameOutside_within hA.wf wAllocB_within.2.2) hpc

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
