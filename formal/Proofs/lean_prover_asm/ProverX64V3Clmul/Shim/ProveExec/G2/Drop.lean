module

public import ProverX64V3Clmul.Shim.ProveExec.G2.Common
public import ProverX64V3Clmul.Shim.ProveExec.G0.Tail
public import ProverX64V3Clmul.Shim.ProveExec.TraceFrame
public import ProverX64V3Clmul.Shim.ProveExec.DropTrace
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# G2's first step: `drop_glue::<Trace>` (B2.7)

`g2_drop`: from the build fragment's stop (`c2656`, `DropIn`) the call `drop_glue::<Trace>(536(%rsp))` reaches
`c2658` (`G2Base` with the trace's blocks taken off the live ones). `DropIn`: G2's base facts (`G2Base`: the cut's
regions the function's, DF clear, the hole left alone, the facts `R`, the runtime at `σ1`), a trace at `536(%rsp)`,
its blocks live and of `fr` (the run's blocks the function is handed), and what the drop's precondition asks of the
trace and its blocks with its stack below the frame's base.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.G2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Layout (traceBlocks TraceAt DropTracePre dropTraceLabel)
open ProverAsm.Runtime.X64.FinishGrow (unm_of_kept)
open ProverX64V3Clmul.Shim.ProveExec.G0 (Hyp Framed)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Kraken.Labels]

/-- The trace at `536(%rsp)`. -/
def traceA (m0 : MachineData) : BitVec 64 := base m0 + BitVec.ofNat 64 544

/-- **G2's base facts** at `d` (ghosts `g`): the cut's regions the function's, DF clear, the hole left alone, the
facts `R`, the runtime at `σ1`. -/
def G2Base (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (fr : List (BitVec 64 × Nat))
    (R : DataMem → Prop) (σ1 : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RegsEnt σ0 S m0 fr g ∧ d.df = false ∧ HoleKept m0 d ∧ R d.dmem ∧ RtAt rt σ0 m0 fr σ1 d

/-- **At the build's stop**: G2's base facts; a trace at `536(%rsp)`; with `drop_glue`'s stack of `Sd` bytes below
the frame's base, the trace's 224 bytes and its blocks apart from it and from each other, off the runtime's GOT
slots; the blocks live and of `fr`. -/
def DropIn (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (fr : List (BitVec 64 × Nat)) (Sd : Nat)
    (R : DataMem → Prop) (σ1 : RtState) : (Nat → BitVec 64) → MachineData → Prop := fun g d ↦
  let tbs := traceBlocks d.dmem (traceA m0)
  G2Base rt σ0 S m0 fr R σ1 g d ∧ (∃ tr bc n, TraceAt d.dmem (traceA m0) tr bc n) ∧
    TranscriptTier.Disjoint (callStack m0 Sd :: (traceA m0, 224) :: tbs) ∧
    (∀ r ∈ (traceA m0, 224) :: tbs, GotApart r.1 r.2) ∧ (∀ b ∈ tbs, b ∈ σ1.live) ∧
    ∀ p, Commit.X64.InRegions tbs p → Commit.X64.InRegions fr p

/-- **After the drop**: G2's base facts with the runtime at some `σ2` whose live blocks are `σ1`'s less the trace's
blocks `tbs`. -/
def DropOut (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (fr : List (BitVec 64 × Nat))
    (R : DataMem → Prop) (σ1 : RtState) (tbs : List (BitVec 64 × Nat)) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d ↦ ∃ σ2, G2Base rt σ0 S m0 fr R σ2 g d ∧ σ2.live = tbs.foldl List.erase σ1.live

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc Sd : Nat} {σ0 σ1 : RtState} {m0 : MachineData}
  {fr : List (BitVec 64 × Nat)} {R : DataMem → Prop}

/-- The ghosts after a call with no result and no new ghost are the cut's. -/
theorem gC_nil (env : Env) (d2 : MachineData) : gC [] [] [] env d2 = env.vars := by
  funext j
  rfl

/-- **The function's byte off the frame is kept by a call into the runtime** with `Sd` bytes of stack below the
frame's base, whose gift is in `fr`. -/
theorem ent_keep_callS {σ' : RtState} {d1 d2 : MachineData} {G : BitVec 64 → Prop}
    (h : Hyp rt S Sc σ0 m0 fr) (hSd : Sd + frameSize ≤ S) (hrt : RtAt rt σ0 m0 fr σ1 d1)
    (hk : Kept m0.dmem d1.dmem) (hrsp : rspOf d1 = base m0) (hpost : RtPost rt Sd σ1 σ' G d1 d2)
    (hG : ∀ a, G a → Commit.X64.InRegions fr a) {a : BitVec 64} (ha : Ent σ0 S m0 fr a) :
    d2.dmem.get? a = d1.dmem.get? a :=
  hpost.2.2.2.1 a fun hw ↦ by
    rcases hw with hw | hw | hw | hw
    · exact not_ent (hrt.2.2.2 a hw) ha
    · exact ha.2 (scratch_out h.rt hSd hrsp hw)
    · exact ha.2 (.inr (.inr (hG a hw)))
    · exact not_ent (.inr (.inl (unm_of_kept hk hw))) ha

/-- **`drop_glue::<Trace>`** from the build's stop to `c2658`: the trace's blocks go back to the runtime. -/
theorem g2_drop (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hdrop : DropTraceSpecH rt Sd)
    (hSd : Sd + frameSize ≤ S) (hR : Framed σ0 S m0 fr R) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c2656 (DropIn rt σ0 S m0 fr Sd R σ1) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k m0 frameSize (Out σ0 S m0 fr) NoH c2658
      (DropOut rt σ0 S m0 fr R σ1 (traceBlocks st.data.dmem (traceA m0))) g st2) st := by
  obtain ⟨⟨hregs, hdf, hhole, hRd, hrt⟩, ⟨tr, bc, n, htr⟩, hdisj, hgot, hlive, hfr⟩ := hA.p
  have h17 := g17 hA
  have he : (c2656.envAt k g st.data).regions = (g 17, frameSize + 8) :: (g 18, 216) :: (g 19, 48) ::
      (g 20, 16) :: (g 21, 8) :: (g 22, 8) :: [] := regions_mk ..
  have he0 : (c2656.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8) := by rw [he, h17]; rfl
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id h.rt
  have hfs : frameSize = 2944 := rfl
  have hb := base_toNat (m0 := m0) (by have := h.hS0; omega)
  have hn : Sd ≤ (base m0).toNat := by omega
  have hb8 : (base m0).toNat + 8 ≤ 2 ^ 64 := by omega
  have hfent : ∀ i < frameSize + 8, Ent σ0 S m0 fr (base m0 + BitVec.ofNat 64 i) :=
    fun i hi ↦ ent_frame h.rt h.hS0 h.frStack hi
  refine At2.walk hp hA (jt := jt) (cuts := cuts) w2656 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hrdi, hrsp, hok⟩ := w2656_ok
  have hslot : ∀ a, InLim (c2656.envAt k g st.data) [(0, 0, 8)] a → ∃ i < 8, a = base m0 + BitVec.ofNat 64 i := by
    rintro a ⟨q, hq, b, sz, hbq, h1, h2⟩
    rw [List.mem_singleton] at hq
    subst hq
    dsimp only at hbq h1 h2
    rw [he0, Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    exact addr_of_range (by omega) h2
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf w2656_wl
  have hrsp1 : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (c2656.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq he0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = traceA m0 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 544) hrdi]
    show (c2656.envAt k g st.data).base 0 + BitVec.ofInt 64 544 = _
    rw [Env.base_eq he0]
    rfl
  have hrt1 : RtAt rt σ0 m0 fr σ1 st1.data := hrt.frame hso1 hk1
    (fun a ha hf ↦ by obtain ⟨i, hi, rfl⟩ := hslot a ha; exact not_ent hf (hfent i (by omega)))
    (fun l hl i hi ha ↦ by
      obtain ⟨j, hj, he'⟩ := hslot _ ha
      exact h.rt.2.2.2.2.2 l hl i hi (he' ▸ scratchRet_frame h.rt h.hS0 (by omega)))
  -- the trace and its blocks are as they were
  have hoff : ∀ q ∈ (traceA m0, 224) :: traceBlocks st.data.dmem (traceA m0), ∀ i < 8,
      ¬InRange q.1 q.2 (base m0 + BitVec.ofNat 64 i) := fun q hq i hi ↦ slot_off hn hb8 hdisj hq hi
  have hcong := ProverAsm.Contract.Layout.TraceAt.congr htr (d' := st1.data.dmem) fun q hq ↦
    hso1 q fun hl ↦ by
      obtain ⟨i, hi, rfl⟩ := hslot q hl
      rcases hq with hq | ⟨b, hbm, hq⟩
      · exact hoff _ (List.mem_cons_self ..) i hi hq
      · exact hoff b (List.mem_cons_of_mem _ hbm) i hi hq
  set tbs := traceBlocks st.data.dmem (traceA m0) with htbs
  have hstack : ∀ q ∈ (traceA m0, 224) :: tbs, Commit.X64.OffStack st1.data Sd q.1 q.2 := fun q hq ↦ by
    refine ⟨hdisj.1 q (List.mem_cons_of_mem _ hq), ?_⟩
    have hap := (List.pairwise_cons.mp hdisj.2).1 q hq
    dsimp only [callStack] at hap
    rw [hrsp1]
    unfold Apart at hap ⊢
    omega
  have htrEnt : ∀ i < 224, Ent σ0 S m0 fr (traceA m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold traceA
    rw [addr_add]
    exact hfent _ (by omega)
  have hPc : DropTracePre rt Sd σ1 st1.data := by
    dsimp only [DropTracePre]
    rw [hrdi1, hcong.2]
    refine ⟨rtpre_callee h.rt hSd h.frStack hrsp1 hk01 hrt1, hm.df.trans hdf, ⟨tr, bc, n, hcong.1⟩,
      fun i hi ↦ hk01 _ (htrEnt i hi).1, ⟨fun q hq ↦ ⟨hstack q hq, fun i hi ho ↦ ?_, hgot q hq⟩,
        (List.pairwise_cons.mp hdisj.2).2⟩, fun b hb ↦ ⟨hlive b hb, (hrt1.2.1.2.2 b (hlive b hb)).1,
        (hrt1.2.1.2.2 b (hlive b hb)).2.1⟩⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact not_ent (hrt1.2.2.2 _ ho) (htrEnt i hi)
    · exact hrt1.2.1.1 q (hlive q hq) i hi ho
  -- the callee's footprint
  let Rc : BitVec 64 → Prop := fun a ↦ σ1.own a ∨ scratch st1.data Sd a ∨
    Commit.X64.InRegions (traceBlocks st1.data.dmem (reg st1.data .rdi)) a ∨ (st1.data.dmem.get? a).isNone
  have hRc : ∀ a, Rc a → Out σ0 S m0 fr a ∨ Unm m0 a := fun a h' ↦ by
    rcases h' with h' | h' | h' | h'
    · rcases hrt1.2.2.2 a h' with h'' | h'' | h''
      · exact .inl (.inl h'')
      · exact .inr h''
      · exact .inl (.inr (.inr h''))
    · exact .inl (scratch_out h.rt hSd hrsp1 h')
    · rw [hrdi1, hcong.2] at h'
      exact .inl (.inr (.inr (hfr a h')))
    · exact .inr (unm_of_kept hk01 h')
  have hnotRc : ∀ (r : Nat) (b : BitVec 64) (nn : Nat), (c2656.envAt k g st.data).regions[r]? = some (b, nn) →
      ∀ i < nn, ¬Rc (b + BitVec.ofNat 64 i) := fun r b nn hr i hi hrc' ↦ by
    have he' := regions_ent h hregs h17 he hr i hi
    rcases hRc _ hrc' with h' | h'
    · exact he'.2 h'
    · exact not_ent (.inr (.inl h')) he'
  refine At2.call (l := dropTraceLabel) hA hm hpc (hdrop σ1) hPc rfl (B := c2658) (H' := NoH)
    (P' := DropOut rt σ0 S m0 fr R σ1 tbs) (σ := []) (res := []) (resM := []) (p := 6) (lim := limF)
    (clim := []) (cp := []) (Rc := Rc) hok ?_
  rintro st2 ⟨σ', hrp, hlv, hhk, hdf2⟩
  have hso2 := hrp.2.2.2.1
  refine ⟨⟨hso2.mono fun a h' ↦ .inr (.inl h'), hRc, hnotRc, hrp.1.2, hrp.1.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq),
    (fun q hq ↦ bounds0_of (env := c2658.envAt k _ st2.data) hA rfl rfl rfl q hq),
    fun a h' ↦ .inl (covered_all (gC_gok _ _ _ _ _) c2656_cov (h'.elim id False.elim)), ?_⟩
  · -- `DropOut`
    refine ⟨σ', ⟨by rw [gC_nil]; exact hregs, hdf2, ?_, ?_, ⟨hrp.2.1, hrp.2.2.1, hrp.2.2.2.2.2, fun a ha ↦ ?_⟩⟩, ?_⟩
    · refine hhole.trans ((HoleKept.of_sameOutside hso1 fun a ha ↦ ?_).trans hhk)
      obtain ⟨i, hi, rfl⟩ := hslot a ha
      exact hA.kept _ (hfent i (by omega)).1
    · refine hR st.data.dmem st2.data.dmem hRd fun a hent hnf ↦
        (ent_keep_callS h hSd hrt1 hk01 hrsp1 (G := Commit.X64.InRegions (traceBlocks st1.data.dmem
          (reg st1.data .rdi))) hrp (fun a ha ↦ by rw [hrdi1, hcong.2] at ha; exact hfr a ha) hent).trans
          (hso1 a fun hin ↦ ?_)
      obtain ⟨i, hi, rfl⟩ := hslot a hin
      exact hnf (inRange_add (by omega))
    · rcases hrp.2.2.2.2.1 a ha with h' | h' | h'
      · exact hrt1.2.2.2 a h'
      · exact .inr (.inl (unm_of_kept hk01 h'))
      · rw [hrdi1, hcong.2] at h'
        exact .inr (.inr (hfr a h'))
    · rw [hlv, hrdi1, hcong.2]

end

end

#guard_axioms g2_drop

end ProverX64V3Clmul.Shim.ProveExec.G2
