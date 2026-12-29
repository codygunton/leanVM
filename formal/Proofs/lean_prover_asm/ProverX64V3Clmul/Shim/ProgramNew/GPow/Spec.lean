module

public import ProverX64V3Clmul.Shim.ProgramNew.GPow.Steps
public import ProverAsm.Heavy

/-!
# `g_pow`'s contract

`gPow_spec`: `g_pow` meets `GPowSpec`, given `TABLES`' initializer's call (`GInitCall`, lane A's
`GPowInitAllocSpec` at integration) and `clmul`'s contract (`ClmulSpec`), each with `Sc` bytes of stack,
`Sc + 16 ≤ S`. The run: the entry (`entry_step`), the initializer when `TABLES` is not built (back at
`ini`, `ini_step`), then `e`'s halves' product (`lo_step`, `cl_step`) or, `e < 2^16`, the first
table's word (`l3_step`). The bounds checks' panics (`.LBB190_7`, `_10`, `_11`) are dead (the
leaves at them are refuted, `jbe_refute`); the only stops are the initializer's.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.GPow

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew.Enc (Built GInitCall TabPost CallPre rtIn_after)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec ClmulPost)
open ProverAsm.Statement.Bus (clmulRodata)
open ProverX64V3Clmul.Isa.ProgramGPow (code)
open NativeRustcVm.Field (reduce)

set_option Elab.async false

@[expose] public section

/-! ## The conditions -/

section
variable [Kraken.Labels] {env : Env}

/-- **A dead panic**: a bounds check of a length `2^16` failing on an index below `2^16`. -/
theorem jbe_refute {o : Nat} {x : Sym} {v : Nat} (hl : env.load 1 o 8 = BitVec.ofNat 64 (2 ^ 16))
    (hx : (x.eval env).toNat = v) (hv : v < 2 ^ 16) (h : (jbeC (.load 1 o 8) x).eval env = true) :
    False := by
  rw [jbe_false (len := .load 1 o 8) hl (hx ▸ hv)] at h
  cases h

theorem not_eval_false {c : SBool} (h : (SBool.not c).eval env = false) : c.eval env = true := by
  revert h
  show (!(c.eval env)) = false → _
  cases c.eval env <;> simp

/-- `e >> 16` is `0`: `e < 2^16`. -/
theorem lt16_of {x : Sym} {e : Nat} (hx : (x.eval env).toNat = e) (he : e < 2 ^ 32)
    (h : (SBool.cmp .eq .W32 (.bin .shr .W32 x (.lit 16)) (.lit 0)).eval env = true) : e < 2 ^ 16 := by
  rw [shr16_eq_zero, hx, Nat.mod_eq_of_lt he] at h
  exact of_decide_eq_true h

end

/-- A lane's word. -/
theorem ofNat_lane (x : LeanVM.Parameters.K) : BitVec.ofNat 64 x.lane.toNat = x.lane.toBitVec := by
  show BitVec.ofNat 64 x.lane.toBitVec.toNat = _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {e : Nat} {m0 : MachineData} {k : Nat}

/-! ## From the entry -/

/-- **From the entry**: `TABLES`' initializer, back at `ini`, or a stop entry; with `TABLES` built,
`lo true` or `l3 true`. -/
theorem entry_step (hp : Placed code k) (hgi : GInitCall rt Sc) (hpre : GPowPre rt S σ0 e m0)
    (hS : Sc + fsz ≤ S) :
    Eventually (step1 Host.exe) (fun st => AtAllocFailure st ∨ (∃ g, AtG k σ0 S m0 ini (PIni rt σ0 m0 e) g st) ∨
      (∃ g, AtG k σ0 S m0 (lo true) (PLo rt σ0 m0 e true) g st) ∨
      (∃ g, AtG k σ0 S m0 (l3 true) (PL3 rt σ0 m0 e true) g st)) ⟨m0, Host.addrOf k⟩ := by
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hS' : fsz ≤ S := by omega
  have hA := entry_at (k := k) hpre hS'
  set E := entry.envAt k (g0 m0) m0 with hE
  have hb0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by rw [entry_regions]; rfl
  have hb1 : E.regions[1]? = some (addrOf gPowTablesLabel, 56) := by rw [entry_regions]; rfl
  have hbase1 : E.base 1 = addrOf gPowTablesLabel := Env.base_eq hb1
  have he : (reg m0 .rdi).toNat % 2 ^ 32 = e := hpre.2.2.2.2.1
  have he32 : e < 2 ^ 32 := by rw [← he]; exact Nat.mod_lt _ (by decide)
  have hrdi : E.vars Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
  have heE : (eE.eval E).toNat = e := by
    show ((Sym.un .trunc .W32 (.var Reg64.rdi.idx)).eval E).toNat = e
    rw [trunc32_toNat]
    show (E.vars Reg64.rdi.idx).toNat % _ = _
    rw [hrdi, he]
  have hloE : (loE.eval E).toNat = e % 2 ^ 16 := by
    show ((Sym.un (.zext .W16) .W32 (.var Reg64.rdi.idx)).eval E).toNat = _
    rw [zext16_toNat]
    show (E.vars Reg64.rdi.idx).toNat % _ = _
    rw [hrdi, ← he]
    omega
  have hhiE : ((hiOf eE).eval E).toNat = e / 2 ^ 16 := by
    show ((Sym.bin .shr .W32 eE (.lit 16)).eval E).toNat = _
    rw [shr16_toNat, heE, Nat.mod_eq_of_lt he32]
  have hT0 := (pre_tables hpre).1
  have honce : onceC1.eval E = !(wordOf m0.dmem (addrOf gPowTablesLabel + 48#64) 4 == 0) :=
    once_eval1 hbase1
  have hbuilt : onceC1.eval E = false → Built m0 := fun h => by
    have hw : wordOf m0.dmem (addrOf gPowTablesLabel + 48#64) 4 = 0 := by
      by_contra hc
      rw [honce, beq_false_of_ne hc] at h
      cases h
    refine ⟨fun i hi => ?_, hw⟩
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact hT0.2.1 (48 + i) (by omega)
  have hRt0 : Built m0 → Rt rt σ0 m0 m0 := fun hB => ⟨rtIn_init hpre, hB, fun _ _ _ => rfl⟩
  have hlens : Built m0 → E.load 1 16 8 = BitVec.ofNat 64 (2 ^ 16) ∧
      E.load 1 40 8 = BitVec.ofNat 64 (2 ^ 16) := fun hB => by
    obtain ⟨_, _, _, hl16, _, _, _⟩ := tab_buf hb1 hT0 hB (k := 0) (by decide)
    obtain ⟨_, _, _, hl40, _, _, _⟩ := tab_buf hb1 hT0 hB (k := 1) (by decide)
    exact ⟨hl16, hl40⟩
  refine At2.walk hp hA wE ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- `TABLES` not built: its initializer
    intro st1 ⟨hm, ⟨hc, _⟩, hpc⟩
    have hn : wordOf m0.dmem (addrOf gPowTablesLabel + 48#64) 4 ≠ 0 := fun hw => by
      have h : onceC1.eval E = true := hc
      rw [honce, hw] at h
      cases h
    have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) wE0_rsp]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    obtain ⟨hs, hk, hdf⟩ := frame_leaf hpre hS' hA rfl hm (callOk2_writes ini_ok)
    have hT1 : ∀ i < 56, st1.data.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
        m0.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi =>
      hs _ (not_frame hrt hS' (tables_off hpre hi))
    have hcp : CallPre rt Sc σ0 st1.data := callPre_of hpre hS hrsp1 hs hk (hdf.trans hpre.2.1)
    have hn1 : wordOf st1.data.dmem (addrOf gPowTablesLabel + 48#64) 4 ≠ 0 := by
      have hw : wordOf st1.data.dmem (addrOf gPowTablesLabel + 48#64) 4 =
          wordOf m0.dmem (addrOf gPowTablesLabel + 48#64) 4 :=
        ProverX64V3Clmul.Shim.ProgramNew.wordOf_eq fun i hi => by
          have h := hT1 (48 + i) (by omega)
          rw [← ProverAsm.Model.End.Repr.addr_add] at h
          exact h
      rw [hw]
      exact hn
    have hrtat1 : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ0 st1.data :=
      ProverAsm.Bus.X64.RtAt.frame ⟨hrt.2.1, ⟨hrt.2.2.1, hrt.2.2.2.2.1, rfl, rfl⟩, fun a ha => .inl ha⟩ hs hk
        (fun a ha => (frame_ok hrt hS' ha).2.1)
        (fun l hl i hi hf => hrt.2.2.2.2.2 l hl i hi (frame_stack hrt hS' hf))
    have hgb1 : gPowBlocks st1.data.dmem = gPowBlocks m0.dmem := gPowBlocks_frame hT1
    refine Eventually.mono (At2.callS (Stp := AtAllocFailure) hA hm hpc (B := ini) (Pc := fun m => m = st1.data)
      (Qc := TabPost rt Sc σ0) (fun m hm' => by subst hm'; exact hgi σ0 _ ⟨hcp, hn1⟩) rfl rfl
      (σ := σIni) (res := []) (resM := []) (p := 2) (lim := limF) (clim := [(1, 0, 56)]) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sc a ∨ (st1.data.dmem.get? a).isNone) ini_ok ?_)
      fun st2 h => h.elim (fun h => .inr (.inl ⟨_, h⟩)) .inl
    intro st2 hq
    obtain ⟨σ', hdf2, hpost, hownW, hkl', hnew, htab', hbw, hgb, hgbf, hsn, hhq⟩ := hq
    have hnwT : NoWrap (addrOf gPowTablesLabel) 56 := hT0.2.2.1
    have hhk1 : HoleKept m0 st1.data :=
      (HoleKept.refl m0).write hs fun a ha => .inl (frame_ok hrt hS' ha).1
    refine ⟨CallEff.of_rt_in hpost hk.toRel (fun a h => .inl h) (fun a h => .inl (.inl h))
        (fun a h => .inl (scratch_out hrt hS hrsp1 h))
        (fun a h => ⟨(1, 0, 56), List.mem_singleton_self _, _, 56, hb1, ?_⟩)
        (fun r b n hb i hi => hk _ (hA.wf.mapped r b n hb i hi)) (fun r b n hb i hi hx => ?_),
      fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide),
      fun q hq => absurd hq List.not_mem_nil, fun q hq => absurd hq List.not_mem_nil,
      fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) ini_cov h)) (fun h => .inr (.inl h)),
      rtIn_after hk.toRel hdf2 hrtat1 (fun b h => h) (fun b hb hb0 => absurd hb hb0)
        ⟨List.nodup_nil, fun b hb => absurd hb List.not_mem_nil⟩ (fun b hb hb0 => absurd hb hb0)
        hpost.2.1 hpost.2.2.1 (hrtat1.call hpost) hownW hkl' hnew htab' hgb
        (fun b hb => absurd hb List.not_mem_nil)
        (TabFrom.step (Tb' := False) ⟨False.elim, fun b hb => .inl (hgb1 ▸ hb), .inl hT1⟩ (fun b h => h) hgbf False.elim hsn) (hhk1.trans hhq),
      hbw, fun hB => hn hB.2, he32, ?_⟩
    · have h : InRange (addrOf gPowTablesLabel) 56 a := h
      unfold NoWrap at hnwT
      rw [inRange_iff hnwT] at h
      exact ⟨by simp only; omega, by simp only; omega⟩
    · rw [entry_regions] at hb
      match r, hb with
      | 0, hb =>
        cases hb
        have hlo := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
        have hfb : FrameB m0 (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) := by
          refine ⟨?_, ?_⟩ <;> rw [toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo] <;> omega
        rcases hx with hx | hx
        · exact (frame_ok hrt hS' hfb).2.1 hx
        · have := (callee_scratch hrt hS hrsp1 hx).2
          have := hfb.1
          omega
      | 1, hb =>
        cases hb
        rcases hx with hx | hx
        · exact hT0.1 i hi hx
        · exact tables_off hpre hi (callee_scratch hrt hS hrsp1 hx).1
    · show eE.eval E = _
      exact bv_of_toNat heE (lt64_of_lt32 he32)
  · -- `e < 2^16` failing its bounds check: dead
    intro st' ⟨_, ⟨hc1, hc2, hc3, _⟩, _⟩
    exfalso
    have hB := hbuilt hc3
    exact jbe_refute (hlens hB).1 heE (lt16_of heE he32 hc2) hc1
  · -- `e < 2^16`: to `l3 true`
    intro st' ⟨hm, ⟨hc1, hc2, hc3, _⟩, hpc⟩
    have hB := hbuilt hc3
    exact .done _ (.inr (.inr (.inr ⟨_, l3_edge (b := true) hpre hS' hA rfl rfl rfl hm hpc eL3_ok eL3_cov
      (hRt0 hB) ⟨fun _ => hB, fun _ => rfl⟩ (lt16_of heE he32 hc2) heE⟩)))
  · -- `e`'s low half failing its bounds check: dead
    intro st' ⟨_, ⟨hc1, _, hc3, _⟩, _⟩
    exfalso
    exact jbe_refute (hlens (hbuilt hc3)).1 hloE (Nat.mod_lt _ (by decide)) hc1
  · -- `e`'s high half failing its bounds check: dead
    intro st' ⟨_, ⟨hc1, _, _, hc4, _⟩, _⟩
    exfalso
    exact jbe_refute (hlens (hbuilt hc4)).2 hhiE (by omega) hc1
  · -- both checks passed: to `lo true`
    intro st' ⟨hm, ⟨_, _, _, hc4, _⟩, hpc⟩
    have hB := hbuilt hc4
    exact .done _ (.inr (.inr (.inl ⟨_, lo_edge (b := true) hpre hS' hA rfl rfl rfl hm hpc eLo_ok eLo_cov
      (hRt0 hB) ⟨fun _ => hB, fun _ => rfl⟩ he32 hloE hhiE⟩)))

/-! ## From `ini` -/

/-- **From `ini`**: `TABLES` built by the initializer, `lo false` or `l3 false`. -/
theorem ini_step (hp : Placed code k) (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtG k σ0 S m0 ini (PIni rt σ0 m0 e) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtG k σ0 S m0 (lo false) (PLo rt σ0 m0 e false) g st) ∨
      (∃ g, AtG k σ0 S m0 (l3 false) (PL3 rt σ0 m0 e false) g st)) st := by
  obtain ⟨hrtin, hB, hnB, he32, h20⟩ := hA.p
  set E := ini.envAt k g st.data with hE
  have hb1 : E.regions[1]? = some (addrOf gPowTablesLabel, 56) := region1 hA rfl rfl
  have hRt : Rt rt σ0 m0 st.data := ⟨hrtin, hB, fun h => absurd h hnB⟩
  obtain ⟨-, σ, -, htab, -⟩ := hrtin
  have heI : (eI.eval E).toNat = e := by
    show ((Sym.un .trunc .W32 (.var 20)).eval E).toNat = e
    rw [trunc32_toNat]
    show (g 20).toNat % _ = _
    rw [h20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt64_of_lt32 he32), Nat.mod_eq_of_lt he32]
  have hloI : (loI.eval E).toNat = e % 2 ^ 16 := by
    show ((Sym.un (.zext .W16) .W32 eI).eval E).toNat = _
    rw [zext16_toNat, heI]
  have hhiI : ((hiOf eI).eval E).toNat = e / 2 ^ 16 := by
    show ((Sym.bin .shr .W32 eI (.lit 16)).eval E).toNat = _
    rw [shr16_toNat, heI, Nat.mod_eq_of_lt he32]
  obtain ⟨_, _, _, hl16, _, _, _⟩ := tab_buf hb1 htab hB (k := 0) (by decide)
  obtain ⟨_, _, _, hl40, _, _, _⟩ := tab_buf hb1 htab hB (k := 1) (by decide)
  have hbm : false = true ↔ Built m0 := ⟨fun h => (by cases h), fun h => absurd h hnB⟩
  refine At2.walk hp hA wI ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro st' ⟨_, ⟨hc1, _, _⟩, _⟩
    exact (jbe_refute hl16 hloI (Nat.mod_lt _ (by decide)) hc1).elim
  · intro st' ⟨_, ⟨hc1, _, _, _⟩, _⟩
    exact (jbe_refute hl40 hhiI (by omega) hc1).elim
  · intro st' ⟨hm, _, hpc⟩
    exact .done _ (.inl ⟨_, lo_edge (b := false) hpre hS hA rfl rfl rfl hm hpc iLo_ok iLo_cov hRt hbm
      he32 hloI hhiI⟩)
  · intro st' ⟨_, ⟨hc1, hc2, _⟩, _⟩
    exact (jbe_refute hl16 heI (lt16_of heI he32 (not_eval_false hc2)) hc1).elim
  · intro st' ⟨hm, ⟨_, hc2, _⟩, hpc⟩
    exact .done _ (.inr ⟨_, l3_edge (b := false) hpre hS hA rfl rfl rfl hm hpc iL3_ok iL3_cov hRt hbm
      (lt16_of heI he32 (not_eval_false hc2)) heI⟩)

/-! ## The product and the returns -/

/-- **From `lo b`**: `clmul` of the two tables' words, back at `cl`. -/
theorem lo_step (hp : Placed code k) (hc : ClmulSpec Sc) (hpre : GPowPre rt S σ0 e m0)
    (hS : Sc + fsz ≤ S) {b : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtG k σ0 S m0 (lo b) (PLo rt σ0 m0 e b) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, AtG k σ0 S m0 cl (PCl rt σ0 m0 e) g st) st := by
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hS' : fsz ≤ S := by omega
  obtain ⟨hRt, hbm, he32, h21, h22⟩ := hA.p
  set E := (lo b).envAt k g st.data with hE
  have hb1 : E.regions[1]? = some (addrOf gPowTablesLabel, 56) :=
    region1 hA (by cases b <;> rfl) (by cases b <;> rfl)
  obtain ⟨⟨-, σ, -, htab, -, -, -, hnf, -, -⟩, hB, -⟩ := hRt
  obtain ⟨buf0, c0, hl0, -, hc0, hm0, hw0⟩ := tab_buf hb1 htab hB (k := 0) (by decide)
  obtain ⟨buf1, c1, hl1, -, hc1, hm1, hw1⟩ := tab_buf hb1 htab hB (k := 1) (by decide)
  have hregs : (lo b).regions g = [(g 17, fsz + 8), (g 18, 56), (g 23, 2 ^ 19), (g 24, 2 ^ 19)] := by
    cases b <;> rfl
  have hb2 : E.regions[2]? = some (g 23, 2 ^ 19) := by
    show ((lo b).regions g)[2]? = _
    rw [hregs]; rfl
  have hb3 : E.regions[3]? = some (g 24, 2 ^ 19) := by
    show ((lo b).regions g)[3]? = _
    rw [hregs]; rfl
  have g23 : g 23 = buf0 := by
    have h := hA.m.aliases (.load 1 8 8) 2 0 (by cases b <;> rfl)
    rw [Env.base_eq hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h.symm.trans hl0
  have g24 : g 24 = buf1 := by
    have h := hA.m.aliases (.load 1 32 8) 3 0 (by cases b <;> rfl)
    rw [Env.base_eq hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h.symm.trans hl1
  have hlo : e % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hhi : e / 2 ^ 16 < 2 ^ 16 := by omega
  have hw := wL
  rw [← lo_i b, ← lo_S b] at hw
  refine At2.walk hp hA hw ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) wL0_rsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region0 hA (lo_rs0 b))]
    exact BitVec.add_zero _
  obtain ⟨hs, hk, hdf⟩ := frame_leaf hpre hS' hA (lo_rs0 b) hm (callOk2_writes (cl_ok b))
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk
  have htab1 : ∀ t ∈ clmulRodata, ∀ i < t.2.length,
      st1.data.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
        m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun t ht i hi => by
    obtain ⟨-, -, hnw, hst⟩ := ((pre_consts hpre) _ (List.mem_cons_self ..)).1 t ht
    exact (hs _ (not_frame hrt hS' (ProverX64V3Clmul.Shim.ProgramNew.not_scratch_of_offStack hS0 hS1
      ⟨hnw, hst⟩ hi))).trans (consts_kept hpre hS' hA (lo_rs0 b) (by cases b <;> rfl)
        (by cases b <;> rfl) (by cases b <;> rfl) (List.mem_cons_self ..) ht hi)
  have hrdi : reg st1.data .rdi = gW (e % 2 ^ 16) := by
    have w := hw0 (e % 2 ^ 16) hlo
    rw [show 2 ^ (16 * 0) * (e % 2 ^ 16) = e % 2 ^ 16 by simp, ← g23] at w
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ wL0_rdi,
      loadx_eval hb2 (x := .var 21) (by show (g 21).toNat = _; rw [h21, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlo (by decide))]) hlo w, ofNat_lane]
    rfl
  have hrsi : reg st1.data .rsi = gW (2 ^ 16 * (e / 2 ^ 16)) := by
    have w := hw1 (e / 2 ^ 16) hhi
    rw [show 2 ^ (16 * 1) * (e / 2 ^ 16) = 2 ^ 16 * (e / 2 ^ 16) by norm_num, ← g24] at w
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ wL0_rsi,
      loadx_eval hb3 (x := .var 22) (by show (g 22).toNat = _; rw [h22, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hhi (by decide))]) hhi w, ofNat_lane]
    rfl
  refine Eventually.mono (At2.call hA hm hpc hc (clmulPre_of hpre hS hrsp1 hk1 htab1) rfl (cl_ok b)
    (B := cl) (Rc := scratch st1.data Sc) ?_) fun st2 h => ⟨_, h⟩
  intro st2 hq
  obtain ⟨hsv, hrax, hrdx, hso, hdf2⟩ := hq
  refine ⟨⟨hso.mono fun a h => .inr (.inl h), fun a h => .inl (scratch_out hrt hS hrsp1 h),
      fun r x n hx i hi h => ?_, Kept.toRel hsv.2, hsv.1⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide),
    fun q hq => absurd hq List.not_mem_nil, fun q hq => absurd hq List.not_mem_nil,
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) (cl_cov b) h)) (fun h => .inr (.inl h)),
    Rt.frame hpre (Rt.frame hpre hA.p.1 hs hk hdf fun a h => frame_stack hrt hS' h) hso hsv.2 hdf2
      (fun a h => (callee_scratch hrt hS hrsp1 h).1), he32, ?_, ?_⟩
  · have hsc := callee_scratch hrt hS hrsp1 h
    have hx' : ((lo b).regions g)[r]? = some (x, n) := hx
    rw [hregs] at hx'
    have hlt : r < 4 := by simpa using (List.getElem?_eq_some_iff.mp hx').1
    have hlo' := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
    have hg17 : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := base17 hA
    have hg18 : g 18 = addrOf gPowTablesLabel := by
      exact (Env.base_eq (env := E) (r := 1) (n := 56) (b := g 18)
        (by show ((lo b).regions g)[1]? = _; rw [hregs]; rfl)).symm.trans (Env.base_eq hb1)
    have hbuf : ∀ {t : HeapBlock}, t ∈ gPowBlocks st.data.dmem → 2 ^ 19 ≤ t.2 → i < 2 ^ 19 →
        ¬scratchRet m0 S (t.1 + BitVec.ofNat 64 i) := fun ht hsz hi' =>
      live_off_stack hrt (pre_sol hpre) hnf (gPowBlocks_live htab ht) (by omega)
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> cases hx'
    · have := hsc.2
      rw [hg17, toNat_add_ofNat _ _ (by rw [hlo']; omega), hlo'] at this
      omega
    · rw [hg18] at hsc
      exact tables_off hpre hi hsc.1
    · rw [g23] at hsc
      exact hbuf hm0 (by omega) hi hsc.1
    · rw [g24] at hsc
      exact hbuf hm1 (by omega) hi hsc.1
  · show reg st2.data .rax = _
    rw [hrax, hrdi, hrsi]
    rfl
  · show reg st2.data .rdx = _
    rw [hrdx, hrdi, hrsi]
    rfl

/-- The exit's frame: memory changed only on the call's stack, in `TABLES`, the runtime's memory and
what was not data memory. -/
theorem exit_frame (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtG k σ0 S m0 c P g st) (h0 : c.rs[0]? = some (17, fsz + 8)) (h1 : c.rs[1]? = some (18, 56))
    (hl : c.labels.lookup gPowTablesLabel = some 1) (hd : c.dirty = [(0, 0, fsz), (1, 0, 56)])
    {d : MachineData}
    (h : SameOutside m0.dmem d.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ []) q ∨
      Hp σ0 m0 g q ∨ Out σ0 S m0 q ∨ Unm m0 q)) :
    SameOutside m0.dmem d.dmem
      (fun a => scratch m0 S a ∨ InRange (addrOf gPowTablesLabel) 56 a ∨ σ0.own a ∨ Unm m0 a) :=
  h.mono fun a h => by
    rcases h with h | (h | h) | h | h
    · rw [List.append_nil] at h
      exact (dirty_cases hpre hS hA h0 h1 hl hd h).elim .inl fun h => .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact (out_cases (pre_rt hpre) h).elim (fun h => .inr (.inr (.inl h))) .inl
    · exact .inr (.inr (.inr h))

/-- The return's `Rt`: the exit's leaf writes nothing. -/
theorem exit_rt (hpre : GPowPre rt S σ0 e m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtG k σ0 S m0 c P g st) {Sy : SState}
    {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) (hw : writesWithin Sy [] = true)
    (h : Rt rt σ0 m0 st.data) : Rt rt σ0 m0 d :=
  Rt.frame hpre h (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) hm.df
    fun _ ⟨_, hq, _⟩ => absurd hq List.not_mem_nil

omit [Host] in
theorem exit_writes {A : Cut} {Sy : SState} {a : Sym} (h : exitOk fsz A Sy a [] = true) :
    writesWithin Sy [] = true := by
  simp only [exitOk, Bool.and_eq_true] at h
  exact h.2

/-- **From `cl`**: the reduction of `clmul`'s words, `g^e`'s, returned. -/
theorem cl_step (hp : Placed code k) (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtG k σ0 S m0 cl (PCl rt σ0 m0 e) g st) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      GPowPost rt S σ0 e m0 st.data) st := by
  obtain ⟨hRt, he32, h25, h26⟩ := hA.p
  refine At2.walk hp hA wC ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc exitC_ok
  refine .done _ ⟨h1, h2, post_of (exit_rt hpre hA hm (exit_writes exitC_ok) hRt) h3
    (exit_frame hpre hS hA rfl rfl rfl rfl h4) ?_⟩
  rw [show reg st'.data .rax = retC.eval (cl.envAt k g st.data) from hm.regs .rax retC wC0_rax,
    Lin.eval_eq_of_check retC_check, ProverAsm.Bus.X64.LayoutTables.eval_redS]
  · show (reduce (g 25) (g 26)).toNat = _
    rw [h25, h26, prod, NativeRustcVm.Field.reduce_clmul, gW_mul, gW_toNat]
  · show g 26 >>> 63 = 0#64
    rw [h26]
    exact ProverAsm.Bus.X64.LayoutTables.EMul.clmul_high63 _ _

/-- **From `l3 b`**: the first table's word `e`, `g^e`'s, returned. -/
theorem l3_step (hp : Placed code k) (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S) {b : Bool}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtG k σ0 S m0 (l3 b) (PL3 rt σ0 m0 e b) g st) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      GPowPost rt S σ0 e m0 st.data) st := by
  obtain ⟨hRt, hbm, he16, h21⟩ := hA.p
  set E := (l3 b).envAt k g st.data with hE
  have hb1 : E.regions[1]? = some (addrOf gPowTablesLabel, 56) :=
    region1 hA (by cases b <;> rfl) (by cases b <;> rfl)
  have hRt0 := hRt
  obtain ⟨⟨-, σ, -, htab, -⟩, hB, -⟩ := hRt
  obtain ⟨buf0, c0, hl0, -, -, -, hw0⟩ := tab_buf hb1 htab hB (k := 0) (by decide)
  have hb2 : E.regions[2]? = some (g 23, 2 ^ 19) := by
    show ((l3 b).regions g)[2]? = _
    cases b <;> rfl
  have g23 : g 23 = buf0 := by
    have h := hA.m.aliases (.load 1 8 8) 2 0 (by cases b <;> rfl)
    rw [Env.base_eq hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h.symm.trans hl0
  have hw := wL3
  rw [← l3_i b, ← l3_S b] at hw
  refine At2.walk hp hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (exitL3_ok b)
  refine .done _ ⟨h1, h2, post_of (exit_rt hpre hA hm (exit_writes (exitL3_ok b)) hRt0) h3
    (exit_frame hpre hS hA (l3_rs0 b) (by cases b <;> rfl) (by cases b <;> rfl) (by cases b <;> rfl) h4) ?_⟩
  have w := hw0 e he16
  rw [show 2 ^ (16 * 0) * e = e by simp, ← g23] at w
  rw [show reg st'.data .rax = _ from hm.regs .rax _ wL30_rax,
    loadx_eval hb2 (x := .var 21) (by show (g 21).toNat = _; rw [h21, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le he16 (by decide))]) he16 w, ofNat_lane]
  rfl

/-! ## The contract -/

/-- **`g_pow` meets its contract**, `GPowSpec`, with `S` bytes of stack, given the calls of
`TABLES`' initializer (`GInitCall`) and of `clmul` (`ClmulSpec`) with `Sc` bytes, `Sc + 16 ≤ S`.
Its bounds checks' panics are dead; it stops only where the initializer does. -/
theorem gPow_spec {k : Nat} (hp : Placed code k) (hgi : GInitCall rt Sc) (hc : ClmulSpec Sc)
    (hS : Sc + fsz ≤ S) : GPowSpec rt S := by
  intro σ0 e m0 hpre
  have hS' : fsz ≤ S := by omega
  have hl : Kraken.label! gPowLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have hlo : ∀ {b g st}, AtG k σ0 S m0 (lo b) (PLo rt σ0 m0 e b) g st →
      Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        GPowPost rt S σ0 e m0 st.data) ∨ AtAllocFailure st) st := fun hL =>
    Eventually.bind (lo_step hp hc hpre hS hL) fun _ ⟨_, hC⟩ =>
      (cl_step hp hpre hS' hC).mono fun _ h => .inl h
  have hl3 : ∀ {b g st}, AtG k σ0 S m0 (l3 b) (PL3 rt σ0 m0 e b) g st →
      Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        GPowPost rt S σ0 e m0 st.data) ∨ AtAllocFailure st) st := fun hL =>
    (l3_step hp hpre hS' hL).mono fun _ h => .inl h
  refine Eventually.bind (entry_step hp hgi hpre hS) fun st h => ?_
  rcases h with hs | ⟨g, hI⟩ | ⟨g, hL⟩ | ⟨g, hL3⟩
  · exact .done _ (.inr hs)
  · refine Eventually.bind (ini_step hp hpre hS' hI) fun st h => ?_
    rcases h with ⟨g, hL⟩ | ⟨g, hL3⟩
    · exact hlo hL
    · exact hl3 hL3
  · exact hlo hL
  · exact hl3 hL3

end

end

#guard_axioms gPow_spec

end ProverX64V3Clmul.Shim.ProgramNew.GPow
