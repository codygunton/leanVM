module

public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStep
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `merge`'s head in `segments::run` (x86-64): `__rust_alloc` from `cHead` to `cAllocA`

`wHead`'s call leaf (`head_step`'s `k2`, `0 < nn`) calls `__rust_alloc(8 nn, 8)` from RSP `R - 8`
(`wHead_callRegs`) and returns to `2259` (`cAllocA`, the result ghost `70`). `allocA_step`: the
callee's precondition (`Sofar.rtPre_callee`, `Sofar` carried over the leaf's frame words `limH`,
`frameLim_scratch`), its contract (`RustAllocSpec`, as `FinLink`'s `halloc`), the call's effect
(`Sofar.allocEff`: the writable regions by `Out`, the others by `hro`), the edge `wHead_edges`
and its frame `wHead_covA`, output `j`'s address at the frame's word `176` kept by the leaf and
the call, and `Sofar` after the call (`Sofar.alloc`) for the facts `P'` at `cAllocA`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Trace (ofNat_toNat')

public section

variable [Host] {c : Ctx}

/-- **Ghosts that agree below `45` meet `BaseG`.** -/
theorem baseG_of_low {it : BitVec 64} {g g' : Nat → BitVec 64} (hg : BaseG c it g)
    (hs : ∀ j < 45, g' j = g j) : BaseG c it g' := by
  refine ⟨⟨fun r ↦ (hs _ (by cases r <;> decide)).trans (hg.fixed.regs r),
      (hs 16 (by decide)).trans hg.fixed.ret, by rw [hs 17 (by decide)]; exact hg.fixed.base⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hs _ (by decide)]
  exacts [hg.g18, hg.g19, hg.g20, hg.g21, hg.g22, hg.g23, hg.g24, hg.plan8, hg.plan16,
    hg.plan40, hg.plan32, hg.it]

omit [Host] in
/-- **The ghosts past a call** with RAX's result `x`: a ghost neither `x` nor bound by `σ` is the
source's. -/
theorem gC_rax [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {d : MachineData}
    {g : Nat → BitVec 64} (hv : ∀ j, env.vars j = g j) {x j : Nat} (hjx : j ≠ x)
    (hσ : ∀ q ∈ σ, q.1 ≠ j) : gC σ [(.rax, x)] [] env d j = g j := by
  rw [gC_gok σ [(.rax, x)] [] env d j (Bool.eq_false_iff.mpr fun h ↦ hjx (by simpa [exOf] using h))]
  unfold sv
  have : σ.lookup j = none := by
    rw [List.lookup_eq_none_iff]
    intro q hq
    have := hσ q hq
    simp only [bne_iff_ne, ne_eq]
    omega
  rw [this]
  exact hv j

/-- **A frame range a leaf writes is the call's own stack**: ranges of region 0 (`R - 8`) below
the pushed registers. -/
theorem frameLim_scratch {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
    (h : Sofar c σ lv tb d) {E : Env} (h0 : E.regions[0]? = some (c.R - 8#64, 2456))
    {lim : List (Nat × Nat × Nat)} (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2448) {p : BitVec 64}
    (hp : InLim E lim p) : scratch c.m0 (c.S + segRunFrame) p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  obtain ⟨hq0, hq2⟩ := hlim q hq
  rw [hq0, h0] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  obtain ⟨hsb, hR8, -, h3, h4⟩ := h.toNats
  -- `p` is in the frame's first `2448` bytes, which are the entry's scratch stack
  have e2 : NoWrap (c.R - 8#64) 2448 := by clear h3; unfold NoWrap at h4 ⊢; rw [hR8]; omega
  clear h4
  have hn := segRunFrame_eq
  rw [hR8] at h1 h2
  have hin : InRange (c.R - 8#64) 2448 p :=
    (ProverX64V3Clmul.Runtime.inRange_iff e2).mpr (by rw [hR8]; exact ⟨by omega, by omega⟩)
  clear e2 h1 h2
  show InRange c.sb (c.S + segRunFrame) p
  exact ProverAsm.Commit.X64.inRange_sub hin (by rw [hsb, hR8]; omega) (by rw [hsb, hR8]; omega)

/-- **`wHead`'s call of `__rust_alloc(8 nn, 8)`**, from `cHead` (ghosts `g`, `BaseG`) with `Sofar`
and `TABLE` in place at the template's machine `st`, `8 nn` at the frame's word `312`
(`nn < 2 ^ 60`, `0 < nn`), output `j`'s address (ghost `45`) at `176`, and the template's regions
but the writable ones neither the runtime's nor on the call's stack (`hro`): from the leaf, the
call returns to `cAllocA` with the facts `P'`, given from the allocation (`Allocated`), `Sofar`
after it and the direction flag clear (`RustAllocSpec`'s postcondition; `hP'`). -/
theorem allocA_step (hL : Layout c) (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame))
    {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g)
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cHead P g st c.rel)
    {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    (hso : Sofar c σ lv tb st.data.dmem) (htb : DlogTableAt σ st.data.dmem tb)
    (hdf : st.data.df = false) {nn : Nat} (h312 : WordAt st.data.dmem (c.R + 312#64) 8 (8 * nn))
    (hnn : nn < 2 ^ 60) (hpos : 0 < nn)
    (h176 : WordAt st.data.dmem (c.R + 176#64) 8 (g 45).toNat)
    (hro : ∀ r b n, (cHead.regions g)[r]? = some (b, n) → r ∉ wIdx → ∀ i < n,
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i))
    {st1 : MachineState} (hm : Match (cHead.envAt c.k g st.data) wHead.S2 st1.data)
    (hsoL : SameOutside st.data.dmem st1.data.dmem (InLim (cHead.envAt c.k g st.data) limH))
    (hpc : Stop.Ok (cHead.envAt c.k g st.data) c.k st1 (.call rustAllocLabel 2259))
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ (st2 : MachineState) (σ' : RtState) (al : BitVec 64 → Prop),
      Allocated c.rt (c.S + WalkMem.walkFrame) σ σ' st1.data st2.data (reg st2.data .rax)
        (8 * nn) al →
      (reg st2.data .rax = 0 ∧ Sofar c σ' lv tb st2.data.dmem ∨
        reg st2.data .rax ≠ 0 ∧ Sofar c σ' ((reg st2.data .rax, 8 * nn) :: lv) tb st2.data.dmem) →
      st2.data.df = false →
      P' (gC [(50, .load 14 0 8)] [(.rax, 70)] [] (cHead.envAt c.k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocA P'
      (gC [(50, .load 14 0 8)] [(.rax, 70)] [] (cHead.envAt c.k g st.data) st2.data) st2 c.rel) st1 := by
  set E := cHead.envAt c.k g st.data
  obtain ⟨hrspS, hrdiS, hrsiS⟩ := wHead_callRegs
  have hb0 : E.base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hRH : cHead.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 8)] :=
    hg.regions 2241 [] mw [outR, (46, 8)] [outAl, (boundAddr, 14, 0)] [14] [] [] 2259 [] [] []
  have hreg0 : (cHead.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hRH]; rfl
  have havoid : avoid cHead.toCut 0 184 192 limH = true := by decide
  -- RSP, RDI, RSI at the call
  have hrsp1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrspS]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have h8n : 8 * nn < 2 ^ 64 := by omega
  have hrdi1 : (reg st1.data .rdi).toNat = 8 * nn := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ hrdiS]
    show (E.load 0 (312 + 8) 8).toNat = _
    rw [frame_load hb0 h312, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8n]
  have hrsi1 : reg st1.data .rsi = 8#64 := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsiS]
    rfl
  -- `Sofar` and `TABLE` at the leaf: it wrote only the frame's words `limH`, the call's own stack
  have hW : ∀ p, InLim E limH p → Wable c lv p := fun p hp ↦
    .inl (frameLim_scratch hso (show E.regions[0]? = _ from hreg0) (by decide) hp)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 : Sofar c σ lv tb st1.data.dmem := hso.write hW hsoL hk1
  have htb1 : DlogTableAt σ st1.data.dmem tb :=
    htb.of_agree fun p hp ↦ hsoL p fun hl ↦ (hso.wOk p (hW p hl)).2.1 hp
  have hPc : RtPre c.rt (c.S + WalkMem.walkFrame) σ st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧
      PowTwo (reg st1.data .rsi).toNat ∧ CallRule st1.data :=
    ⟨hso1.rtPre_callee hrsp1, by rw [hrdi1]; omega, ⟨3, by rw [hrsi1]; rfl⟩, .of_push (by have := hL.align; have := hso.toNats; omega) hrsp1 (hm.df.trans hdf)⟩
  -- the template's regions: data memory, neither the runtime's nor on the callee's stack
  have hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
    fun r b n hr i hi ↦ hk1 _ (hA.wf.mapped r b n hr i hi)
  have happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratch st1.data (c.S + WalkMem.walkFrame) (b + BitVec.ofNat 64 i) := by
    intro r b n hr i hi
    by_cases hw : r ∈ wIdx
    · have hb : (Top.baseRegions c)[r]? = some (b, n) :=
        (hg.region_base (i := 2241) (regs := []) (words := mw) (rs := [outR, (46, 8)])
          (al := [outAl, (boundAddr, 14, 0)]) (ro := [14]) (born := []) (vregs := [])
          (ret := 2259) (labs := []) (bnds := []) (dty := []) (wIdx_lt r hw)).symm.trans hr
      have hno := not_out_of_wIdx hw hb hi
      exact ⟨fun ho ↦ hno (hso1.out_of_own ho),
        fun hs ↦ hno (hso1.out_of_calleeScratch hL hrsp1 hs)⟩
    · obtain ⟨h1, h2⟩ := hro r b n hr hw i hi
      exact ⟨h1, fun hs ↦ h2 (scratchRet_of_scratch (scratch_callee hrsp1 hs))⟩
  -- output `j`'s address at the frame's word `176`, kept by the leaf
  have hin176 : ∀ i < 8, c.R + 176#64 + BitVec.ofNat 64 i =
      c.R - 8#64 + BitVec.ofNat 64 (176 + i + 8) := fun i _ ↦ by
    rw [frame_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hfr0 : ∀ i < 8, ¬ InLim E limH (c.R + 176#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hin176 i hi]
    exact not_inLim hA.wf hreg0 (by decide) havoid (by omega) (by omega)
  refine At2.call (B := cAllocA) (P' := P') (H' := NoH) hA hm hpc (hRA σ) hPc rfl
    (σ := [(50, .load 14 0 8)]) (res := [(.rax, 70)]) (resM := []) (p := 14)
    (lim := Serial.writable) (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (c.S + WalkMem.walkFrame) a ∨ False ∨
      (st1.data.dmem.get? a).isNone) wHead_edges.2 fun st2 ⟨⟨σ', hal⟩, hdf2⟩ ↦ ?_
  rw [hrdi1] at hal
  have hpost := hal.1
  set g' := gC [(50, .load 14 0 8)] [(.rax, 70)] [] E st2.data
  have hgl : ∀ j, j ≠ 70 → j ≠ 50 → g' j = g j := fun j h1 h2 ↦ gC_rax (fun _ ↦ rfl) h1
    fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      exact fun h ↦ h2 h.symm
  have hg' : BaseG c it g' := baseG_of_low hg fun j hj ↦ hgl j (by omega) (by omega)
  have h45 : g' 45 = g 45 := hgl 45 (by decide) (by decide)
  have hR : cAllocA.regions g' = Top.baseRegions c ++ [(g' 45, 584)] :=
    hg'.regions 2259 ((.rax, .var 70) :: (.r14, .lit 8) :: headRegs) hw [outR] [outAl] [] [] [] 0
      [] [] []
  have hb0' : (cAllocA.envAt c.k g' st2.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cAllocA.regions g')[0]? = _ by rw [hR]; rfl)
  have hb13 : (cAllocA.envAt c.k g' st2.data).base 13 = g 45 := by
    rw [← h45]
    exact Env.base_eq (n := 584) (show (cAllocA.regions g')[13]? = _ by rw [hR]; rfl)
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
  have hRb : ∀ r, r < 13 → (cAllocA.envAt c.k g' st2.data).regions[r]? = (Top.baseRegions c)[r]? :=
    fun r hr ↦ hg'.region_base (i := 2259) (regs := (.rax, .var 70) :: (.r14, .lit 8) :: headRegs)
      (words := hw) (rs := [outR]) (al := [outAl]) (ro := []) (born := []) (vregs := []) (ret := 0)
      (labs := []) (bnds := []) (dty := []) hr
  refine ⟨hso1.allocEff hL hrsp1 hpost hmapped happ, (fun q hq ↦ by cases hq),
    fresh2_none (by decide), fun q hq ↦ ?_, fun q hq ↦ ?_, fun a h ↦ ?_,
    hP' st2 σ' _ hal (hso1.alloc hrsp1 htb1 hal) hdf2⟩
  · -- the alias: output `j` at the frame's word `176`
    obtain rfl : q = outAl := List.mem_singleton.mp hq
    show (cAllocA.envAt c.k g' st2.data).load 0 (176 + 8) 8 =
      (cAllocA.envAt c.k g' st2.data).base 13 + BitVec.ofInt 64 0
    rw [frame_load hb0' h176', hb13, ofNat_toNat', show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
      BitVec.add_zero]
  · -- the bounds: the spills' and the constants' alignment
    have hq' : q ∈ Serial.spillAligned ++ [] := hq
    rw [List.append_nil] at hq'
    exact spill_ok hg' hL ((hRb 0 (by decide)).trans rfl) ((hRb 10 (by decide)).trans rfl)
      ((hRb 11 (by decide)).trans rfl) q hq'
  · -- the frame
    rw [List.append_nil] at h
    exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) wHead_covA
      (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
