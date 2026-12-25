module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.After
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Edge
public import ProverAsm.Runtime.Hole
public import ProverAsm.Contract.Layout.GPowInit

/-!
# The calls of the encode loop

The loop calls `g_pow` and `TABLES`' initializer, which may build `TABLES` and change memory only
there (`TabPost`: `gpowPost_tab`; the initializer's call `GInitCall`, from its precondition with
`TABLES` not built). `tab_call`: at such a call leaf from an inner cut `A` of the arm of
instruction `pc` (`Core`), the machine reaches the cut `B` after the call with `Core`, `TABLES`
built and the callee's result, or a stop entry (the contracts are `SpecOrStop`).
`gInitCall_of_gPowInitSpec`: the initializer's call from lane A's contract of it.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Shim (gPowWord)
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- A callee's scratch stack, entered `fsz` below the entry's RSP, is the function's outer
memory. -/
theorem scratch_out (hr : r.Ok rt S) (hS : Sc + fsz ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf r.m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (h : scratch d Sc a) :
    Out r.σ0 S r.m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hr.2
  have h1 : (rspOf d).toNat = (rspOf r.m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  unfold scratch at h
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega), h1] at h
  refine .inr ?_
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

variable {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st1 : MachineState} {Sy : SState}

/-- **The bytes the function only reads, at a leaf** that writes the frame only, from a cut whose
dirty ranges are the frame's, `TABLES`' or born regions': as at the entry, off `TABLES`. -/
theorem keep_leaf (hr : r.Ok rt S) (hS : fsz ≤ S)
    (hA : At2 r.k r.m0 fsz (Out r.σ0 S r.m0) (Hp r.σ0 r.m0) A P g st) (hdo : DirtyOk A = true)
    (h23 : g 23 = addrOf gPowTablesLabel) (hc0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt r.k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true) :
    Keep r.σ0 S r.m0 st1.data := fun a ha ht => by
  rw [(hm.sameOutside_within hA.wf hw) a fun hx => ha.2.2 (frame_stack hr.2 hS
    (inLim_frame hr.2 hS hA hc0 hl hx).1 (inLim_frame hr.2 hS hA hc0 hl hx).2)]
  exact mine_kept hr.2 hS hA hdo ha (by rw [h23]; exact ht)

end


/-! ## What the calls give -/

section
variable [Kraken.Labels]

/-- **A call that may build `TABLES`** from `d1` (the runtime at `σ`) to `d2`: the runtime at some
`σ'`, owning only what it owned or what was not data memory; memory changed only in `TABLES` (and
the runtime's memory, the stack and what was not data memory, `RtPost`); every live block kept,
the new ones `TABLES`' buffers handed out during the call; `TABLES` built; `TABLES`' buffers at
the call still its buffers, and its buffers after the call its buffers before or blocks not live
then; the direction flag clear; the hole left alone (`HoleKept`). -/
def TabPost (rt : Runtime) (Sc : Nat) (σ : RtState) (d1 d2 : MachineData) : Prop :=
  ∃ σ', d2.df = false ∧ RtPost rt Sc σ σ' (InRange tablesRegion.1 56) d1 d2 ∧
    (∀ p, σ'.own p → σ.own p ∨ (d1.dmem.get? p).isNone) ∧ KeepsLive σ σ' ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → b ∈ gPowBlocks d2.dmem ∧ ∀ i < b.2,
      σ.own (b.1 + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) ∧
    GPowTablesAt σ' d2.dmem ∧ Built d2 ∧ (∀ b ∈ gPowBlocks d1.dmem, b ∈ gPowBlocks d2.dmem) ∧
    (∀ b ∈ gPowBlocks d2.dmem, b ∈ gPowBlocks d1.dmem ∨ b ∉ σ.live) ∧ HoleKept d1 d2

/-- **`g_pow`'s return** from a call with `TABLES` built. -/
theorem gpowPost_tab {rt : Runtime} {Sc : Nat} {σ : RtState} {e : Nat} {d1 d2 : MachineData}
    (h : GPowPost rt Sc σ e d1 d2) (hb : Built d1) :
    TabPost rt Sc σ d1 d2 ∧ (reg d2 .rax).toNat = gPowWord e := by
  obtain ⟨σ', hdf, ⟨hpost, hown⟩, hkl, hnl, hgbf, hprov, htab, hbw, hsame, hrax, hhk⟩ := h
  have hgb := gPowBlocks_frame (hsame hb)
  refine ⟨⟨σ', hdf, hpost, hown, hkl, fun b hb hb0 => ⟨?_, hprov b hb hb0⟩, htab, hbw,
    fun b (h : b ∈ gPowBlocks d1.dmem) => hgb ▸ h, hgbf, hhk⟩, hrax⟩
  rcases hnl b hb hb0 with h | h
  · cases h
  · exact h

/-- The precondition of a call of the loop that may build `TABLES`, the runtime at `σ`, with `Sc`
bytes of stack: the runtime's, the direction flag clear, RSP `8` modulo `16`, the stack off the
live blocks; `TABLES` and the callees' constants. -/
def CallPre (rt : Runtime) (Sc : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt Sc σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    StackOffLive σ (rspOf m - BitVec.ofNat 64 Sc) (Sc + 8) ∧ TablesOk σ m Sc [] ∧
    ConstsOk σ m Sc [tablesRegion]

end

/-- **The loop's call of `TABLES`' initializer** (`OnceLock::initialize`, `gInitLabel`), with `Sc`
bytes of stack, for every runtime state: from `CallPre` with `TABLES` not built (its `Once` word
not `0`), `TABLES` built and memory changed only there (`TabPost`), or a stop entry. Lane A's
`GPowInitSpec` (`Contract.Layout.GPowInit`, the `TABLES` initializer's contract) gives it at
integration: its precondition from `CallPre`'s parts, `TabPost` from its return. -/
def GInitCall [Host] (rt : Runtime) (Sc : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! gInitLabel)
    (fun m ↦ CallPre rt Sc σ m ∧ wordOf m.dmem (addrOf gPowTablesLabel + 48#64) 4 ≠ 0)
    (TabPost rt Sc σ)

section
variable [Host] {rt : Runtime} {Sc : Nat}

/-- The call of `TABLES`' initializer, in `tab_call`'s form. -/
theorem ginit_call (hi : GInitCall rt Sc) {d : MachineData}
    (hn : wordOf d.dmem (addrOf gPowTablesLabel + 48#64) 4 ≠ 0) (σ : RtState)
    (h : CallPre rt Sc σ d) :
    Eventually (step1 Host.exe) (fun st2 ↦ (st2.pc = retOf d ∧
      rspOf st2.data = rspOf d + 8#64 ∧ TabPost rt Sc σ d st2.data ∧ True) ∨ AtStop st2)
      ⟨d, Kraken.Labels.label! gInitLabel⟩ :=
  (hi σ d ⟨h, hn⟩).mono fun _ h => h.imp (fun ⟨a, b, c⟩ => ⟨a, b, c, trivial⟩) id

/-- **`TABLES`' initializer's contract with the hole left alone**: lane A's `GPowInitSpec`, its post
with `HoleKept` (decision 11). Temporary: `GPowInitPost` gains `HoleKept` on lane A's line, and then
this is `GPowInitSpec`. -/
def GPowInitSpecH (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! ProverAsm.Contract.Layout.GPowInit.gPowInitializeLabel)
    (ProverAsm.Contract.Layout.GPowInit.GPowInitPre rt S σ)
    (fun m m' ↦ ProverAsm.Contract.Layout.GPowInit.GPowInitPost rt S σ m m' ∧ HoleKept m m')

/-- **The loop's call of `TABLES`' initializer from its contract**: `CallPre` holds its
precondition, and from `TABLES` not built its return is `TabPost` (the newly live blocks its fresh
buffers, none live at the call, `TABLES`' 56 bytes none of the runtime's). -/
theorem gInitCall_of_gPowInitSpec (h : GPowInitSpecH rt Sc) : GInitCall rt Sc := by
  rintro σ m ⟨⟨hrt, hdf, h16, -, htok, hcok⟩, hn⟩
  obtain ⟨htab, hoff, hgot, -, -, hvt, hvoff, -, -, -⟩ := htok
  obtain ⟨hta, hra, hsafe⟩ := hcok _ (List.mem_cons_self ..)
  have hl : gInitLabel = ProverAsm.Contract.Layout.GPowInit.gPowInitializeLabel := rfl
  have h0 : gPowBlocks m.dmem = [] := by simp [gPowBlocks, TablesBuilt, hn]
  rw [hl]
  refine (h σ m ⟨hrt, hdf, h16, htab, hoff, hgot, hvt, hvoff, hta, fun p hp hp' => hra p hp' hp,
    hsafe⟩).mono fun st hq => hq.imp (fun ⟨hpc, hrsp, ⟨σ', hdf', hpost, hkl, ⟨hnew, hfr⟩, htab',
      hw, _⟩, hhk⟩ => ⟨hpc, hrsp, σ', hdf', hpost, (fun p ho => ?_), hkl,
        (fun b hb hb0 => ⟨(hnew b hb hb0).1, fun i hi => ?_⟩), htab', hw,
        (fun b hb => by rw [h0] at hb; cases hb), (fun b hb => .inr (hfr hn b hb)), hhk⟩) id
  · rcases hpost.2.2.2.2.1 p ho with h | h | h
    · exact .inl h
    · exact .inr h
    · exfalso
      have hnw := htab'.2.2.1
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at h
      obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
      exact htab'.1 i hi ho
  · exact ((hnew b hb hb0).2.1.2.2 i hi).1.imp_right fun h => h.resolve_right id

/-- The call of `g_pow` on `e` with `TABLES` built, in `tab_call`'s form: RAX `g^e`'s word. -/
theorem gpow_call (hg : GPowSpec rt Sc) {d : MachineData} (hb : Built d) {e : Nat}
    (he : (reg d .rdi).toNat % 2 ^ 32 = e) (σ : RtState) (h : CallPre rt Sc σ d) :
    Eventually (step1 Host.exe) (fun st2 ↦ (st2.pc = retOf d ∧
      rspOf st2.data = rspOf d + 8#64 ∧ TabPost rt Sc σ d st2.data ∧
      (reg st2.data .rax).toNat = gPowWord e) ∨ AtStop st2)
      ⟨d, Kraken.Labels.label! gPowLabel⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact (hg σ e d ⟨h1, h2, h3, h4, he, h5, h6⟩).mono fun _ h =>
    h.imp (fun ⟨a, b, c⟩ => ⟨a, b, (gpowPost_tab c hb).1, (gpowPost_tab c hb).2⟩) id

end

/-! ## The call -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- The ghosts after a call with no memory result, of one of `res` or under `σ`. -/
theorem gC_of_not_res {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {E : Env}
    {d : MachineData} {q : Nat} (hq : ∀ p ∈ res, p.2 ≠ q) :
    gC σ res [] E d q = (sv σ q).eval E := by
  have h1 : (res.find? fun p => p.2 == q) = none :=
    List.find?_eq_none.mpr fun p hp he => hq p hp (by simpa using he)
  unfold gC
  rw [h1]
  rfl

theorem gC_res {σ : List (Nat × Sym)} {rg : Reg64} {x : Nat} {E : Env} {d : MachineData} :
    gC σ [(rg, x)] [] E d x = reg d rg := by
  unfold gC
  simp

/-- The base regions of a cut of the loop, its labels and its dirty ranges (`DirtyOk`). -/
def CutOk (A : Cut2) : Prop := (∀ q < 12, A.rs[q]? = rs12[q]?) ∧ A.labels = labsIdx ∧ DirtyOk A = true

/-- **A call of the loop that may build `TABLES`** from an inner cut `A` of instruction `pc`'s arm
(`Core`, its regions from `12` on parts of `TABLES`' buffers), its leaf checked (`callEdgeOk`):
given the callee's run from its precondition (`hcall`, a `SpecOrStop`), to the cut `B` after it
with `Core`, `TABLES` built and the callee's result `Res`, or a stop entry. -/
theorem tab_call (hr : r.Ok rt S) (hS : Sc + fsz ≤ S) {A B : Cut2}
    {Pa : (Nat → BitVec 64) → MachineData → Prop} {pc j : Nat} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : r.At S A Pa g st) (hcore : Core rt r pc j g st.data)
    (hAok : CutOk A)
    (hext : ∀ q b n, 12 ≤ q → (A.regions g)[q]? = some (b, n) → ∀ o < n,
      ∃ blk ∈ gPowBlocks st1.data.dmem, ∃ k < blk.2,
        b + BitVec.ofNat 64 o = blk.1 + BitVec.ofNat 64 k)
    {Sy : SState} (hm : Match (A.envAt r.k g st.data) Sy st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt r.k g st.data) r.k st1 (.call l i)) (hBi : B.i = i)
    {σc : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    (hok : callEdgeOk σc res A B Sy = true) (hres : ∀ p ∈ res, ¬(30 ≤ p.2 ∧ p.2 < 56))
    {Res : MachineData → Prop}
    (hcall : ∀ σ, CallPre rt Sc σ st1.data →
      Eventually (step1 Host.exe) (fun st2 ↦ (st2.pc = retOf st1.data ∧
        rspOf st2.data = rspOf st1.data + 8#64 ∧ TabPost rt Sc σ st1.data st2.data ∧
        Res st2.data) ∨ AtStop st2) ⟨st1.data, Kraken.Labels.label! l⟩)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ d2 : MachineData, Core rt r pc j (gC σc res [] (A.envAt r.k g st.data) d2) d2 →
      Built d2 → Res d2 → P' (gC σc res [] (A.envAt r.k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', r.At S B P' g' st2) ∨ AtStop st2) st1 := by
  obtain ⟨hrs, hlab, hdo⟩ := hAok
  simp only [callEdgeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨⟨⟨hcok, hcov⟩, hrsp⟩, hBlen⟩, hBal⟩, hBbd⟩, hkc⟩ := hok
  have hw : writesWithin Sy limF = true := by
    simp only [callOk2, Bool.and_eq_true] at hcok
    exact hcok.1.1.1.1.2
  have hl : FrOnly limF = true := by decide
  have hpre := hr.2
  have hS' : fsz ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hc0 : A.rs[0]? = some (17, fsz + 8) := hrs 0 (by omega)
  have hcore1 := core_leaf hpre hS' hA hc0 hm hw hl hcore (g' := g) fun _ _ _ => rfl
  have h23 : g 23 = addrOf gPowTablesLabel :=
    base_ghost hA (hrs 8 (by omega)) (by rw [hlab]; rfl)
  have hkeep := keep_leaf hr hS' hA hdo h23 hc0 hm hw hl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept r.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = rspOf r.m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt r.k g st.data).base 0 + BitVec.ofInt 64 0 = _
    have hb0 : (A.envAt r.k g st.data).regions[0]? = some (g 17, fsz + 8) := by
      show (A.regions g)[0]? = _
      rw [Cut.regions_get, hc0]; rfl
    rw [Env.base_eq hb0, base17 hA]
    exact BitVec.add_zero _
  have hcore1' := hcore1
  obtain ⟨hpcl, -, -, -, h35, hencg, hrtin, hws⟩ := hcore1
  have h33 := hencg.2.2.2.2.1
  obtain ⟨hdf1, σ, hrt, htab, hkl, hnl, how, hnf, hnt, htf, hhk1⟩ := hrtin
  have htok := tablesOk_call hpre hS hrt htab hnf hrsp1 hkeep
  have h16 : (rspOf st1.data).toNat % 16 = 8 := by
    have h8 := hpre.2.2.1
    have hf : fsz = 544 := rfl
    rw [hrsp1, toNat_sub_ofNat (by omega)]
    omega
  have hrun := hcall σ ⟨rtPre_call hpre hS hrt hk0 hrsp1, hdf1, h16,
    stackOffLive_call hpre hS hrt.2.1.1 hnf hrsp1, htok, constsOk_call hpre hS hrt hrsp1 hk0 hkeep⟩
  -- a region byte of `A` is the frame's, the function's to read, or a live block's
  have hreg : ∀ q b n, (A.regions g)[q]? = some (b, n) → ∀ o < n,
      RegOk r.σ0 S r.m0 σ (b + BitVec.ofNat 64 o) := fun q b n hb o ho => by
    by_cases hq : q < 12
    · exact (base_regOk hr hS' hA hrs hlab hpcl h33 h35 hq hb ho).elim .inl (fun h => .inr (.inl h))
    · obtain ⟨blk, hblk, k, hk, he⟩ := hext q b n (by omega) hb o ho
      exact .inr (.inr ⟨blk, gPowBlocks_live htab hblk, k, hk, he⟩)
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc (Pc := fun m => m = st1.data)
    (Qc := fun _ d2 => TabPost rt Sc σ st1.data d2 ∧ Res d2)
    (fun m hm' => by subst hm'; exact hrun.mono fun _ h => h.imp (fun h => ⟨h.1, h.2.1, h.2.2⟩) id)
    rfl hBi (σ := σc) (res := res) (resM := []) (p := 12) (lim := limF) (clim := climT) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sc a ∨ (st1.data.dmem.get? a).isNone)
    hcok ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 ⟨hq, hres2⟩
  obtain ⟨σ', hdf2, hpost, hownW, hkl', hnew, htab', hbw, hgb, hgbf, hhq⟩ := hq
  have hb8 : (A.envAt r.k g st.data).regions[8]? = some (g 23, 56) := by
    show (A.regions g)[8]? = _
    rw [Cut.regions_get, hrs 8 (by omega)]; rfl
  have hnwT : NoWrap (addrOf gPowTablesLabel) 56 := (pre_tables hpre).2.1.1
  have hg' : ∀ q, 30 ≤ q → q < 56 → gC σc res [] (A.envAt r.k g st.data) st2.data q = g q :=
    fun q h1 h2 => by
      rw [gC_of_not_res fun p hp he => hres p hp (he ▸ ⟨h1, h2⟩), keepsCore_spec hkc h1 h2]
      rfl
  refine ⟨CallEff.of_rtpost_in hpost hk0 (fun a h => (hrt.2.2 a h).imp .inl id)
      (fun a h => .inl (scratch_out hr hS hrsp1 h)) (fun a h => ?_)
      (fun q b n hb o ho => hk1 _ (hA.wf.mapped q b n hb o ho))
      (fun q b n hb o ho hx => hx.elim (regOk_not_own hpre hS' hrt (hreg q b n hb o ho))
        (regOk_not_scratch hpre hS hnf hrsp1 (hreg q b n hb o ho))),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none hBlen,
    (fun q (hq : q ∈ B.aliases) => absurd (hBal ▸ hq) List.not_mem_nil),
    (fun q (hq : q ∈ B.bounds) => absurd (hBbd ▸ hq) List.not_mem_nil),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _)
      hcov h)) (fun h => .inr (.inl h)),
    hP st2.data ?_ hbw hres2⟩
  · -- `TABLES`' bytes are region 8's
    have hin : InRange (addrOf gPowTablesLabel) 56 a := h
    unfold NoWrap at hnwT
    rw [inRange_iff hnwT] at hin
    refine ⟨(8, 0, 56), List.mem_singleton_self _, g 23, 56, hb8, ?_, ?_⟩
    · show (g 23).toNat + 0 ≤ a.toNat
      rw [h23]; omega
    · show a.toNat < (g 23).toNat + 56
      rw [h23]; omega
  · -- the instruction's state after the call
    have hblk : (g 31, 128 * r.prog.length) ∈ σ.live := (how.2 _ (List.mem_singleton_self _)).2.1
    have hnwb := (hrt.2.1.1.2.2 _ hblk).2.1
    refine core_ghosts hcore1' hg' (rtIn_after hk0 hdf2 hrt hkl hnl how hnf hpost.2.1 hpost.2.2.1
        hpost.2.2.2.2.2 hownW hkl' hnew htab' hgb (fun b hb hb2 => ?_) (fun b hb => ?_)
        (hhk1.trans hhq))
      (words_after hpost.2.2.2.1 hrt.2.1.1 hblk
        (fun o ho hsc => regOk_not_scratch hpre hS hnf hrsp1 (.inr (.inr ⟨_, hblk, o, ho, rfl⟩)) hsc)
        (fun o ho => not_inRange_of_apart hnwb hnwT (htok.2.2.2.2.1 _ hblk) ho)
        (by rw [Array.length_toList, size_stackedUpTo]; omega) hws)
    · rcases hgbf b hb2 with h | h
      · exact hnt b hb h
      · exact h ((how.2 b hb).2.1)
    · rcases hgbf b hb with h | h
      · exact htf b h
      · exact .inr fun h0 => h (hkl b h0)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
