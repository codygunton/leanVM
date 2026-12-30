module

public import ProverX64V3Clmul.Shim.ExecuteWithCalls
public meta import ProverX64V3Clmul.Shim.ExecuteWith
public meta import ProverX64V3Clmul.Shim.ExecuteWithCuts
public meta import ProverX64V3Clmul.Shim.ExecuteWithKit
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy
import all ProverX64V3Clmul.Shim.ExecuteWith
import all Init.Data.Nat.Power2.Basic
import Elf.X64.Sym.Cfg.RtPost

/-!
# `execute_with`, cut at its second call of `execute_once` and at that call's return (x86-64)

A first call with the result `None` truncates the `Vec` and calls `execute_once` again, without segments. `after1_step` goes over this call. Here it is in two parts, with the call's state between them:

- `OnceLeft`: `execute_once`'s postcondition, for the runtime and the heap that the call left; `AtFirstOnce.back_left`: the state after the first call, for these two;
- `AtSecondOnce`: the state at that call, with `execute_once`'s precondition, and the state from which `after2_step` starts for each return with the postcondition;
- `AtFirstOnce.slot`: where the first call's result is;
- `second_called`: from the first call's return to `execute_with`'s return, or to that call;
- `AtSecondOnce.rest`: from the second call's return to `execute_with`'s return.
-/

namespace ProverX64V3Clmul.Shim.ExecuteWith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecuteExecuteWith (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat wfro_of)
open ProverX64V3Clmul.Shim.CpuProve (stack_ok word_toNat wordOf_at wordOf_known copyOk leaf_copy fieldOf_move
  fieldOf_zero resultAt_exec)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

variable {Trace Block : Type}

/-- **The body of `ExecuteOncePost`**, for the runtime `σ'` and the heap `H'` that the call left. -/
def OnceLeft [Kraken.Labels] (V : ExecVocab) (R : OnceRel Trace Block) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop)
    (program : ProverAsm.Model.Shim.Program) (seg : Bool) (m m' : MachineData) (σ' : RtState) (H' : BitVec 64 → Prop) : Prop :=
  SharedStep V rt S σ σ' H H' (fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p ∨ ∃ b ∈ onceBuf m, InRange b.1 b.2 p) (fun b ↦ b ∈ onceBuf m ∨ V.frees σ m.dmem H b) m m' ∧
    ∃ o ks ebl kbl, R program seg o ks ∧ XR.vecAt m'.dmem (reg m .r9) ks kbl ∧ HandedOut σ m (fun b ↦ b ∈ onceBuf m ∨ V.frees σ m.dmem H b) σ' H' (ebl ++ kbl) ∧
      OnceSlot XR m'.dmem (reg m .rdi) ebl o ∧ ((∃ e, o = .ok (some e)) → ∃ T, TopologyAt T m'.dmem)

/-- `OnceP` for the runtime `σ1` and the heap `H1` that the call left. -/
def OnceAt [Kraken.Labels] (V : ExecVocab) (Z : BitVec 64 → Prop) (σz : RtState) (mz : MachineData) (XR : ExecRepr Trace Block) (rt : Runtime) (σ0 : RtState) (H0 : BitVec 64 → Prop)
    (m0 : MachineData) (Q : OnceRes Trace Block) (off : Nat) (σ1 : RtState) (H1 : BitVec 64 → Prop) (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ o ks ebl kbl, Now V Z σz mz rt σ0 H0 m0 σ1 H1 (ebl ++ kbl) d ∧ Q o ks ∧ XR.vecAt d.dmem (reg m0 .r9) ks kbl ∧
    OnceSlot XR d.dmem (base m0 + BitVec.ofNat 64 off) ebl o ∧ ((∃ e, o = .ok (some e)) → ∃ T, TopologyAt T d.dmem)

/-- **The state at `execute_with`'s second call of `execute_once`**, in the call of `execute_with` at `m0`: the first call's result was `None`, with the blocks `ks`. The precondition is that of a run with no
segments, for the runtime `σ1` and the heap `H1`: `second_called` has it for those that the first call left. Each return with the postcondition is at `after2` with the second call's result. -/
def AtSecondOnce [Host] (V : ExecVocab) (Z : BitVec 64 → Prop) (σz : RtState) (mz : MachineData) (PR : ProgramRepr) (R : OnceRel Trace Block) (XR : ExecRepr Trace Block) (rt : Runtime)
    (S Sc : Nat) (σ0 : RtState) (H0 : BitVec 64 → Prop) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m0 : MachineData) (k : Nat) (σ1 : RtState)
    (H1 : BitVec 64 → Prop) (st1 : MachineState) : Prop :=
  ∃ ks, R program true (.ok none) ks ∧ st1.pc = Kraken.label! executeOnceLabel ∧ retOf st1.data = Host.addrOf (k + after2.i) ∧
    ExecuteOncePre V Z σz mz PR rt Sc σ1 H1 x program bl false st1.data ∧
    ∀ st2 : MachineState, st2.pc = retOf st1.data → rspOf st2.data = rspOf st1.data + 8#64 → ExecuteOncePost V R XR rt Sc σ1 H1 program false st1.data st2.data →
      ∃ g', At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after2 (OnceP V Z σz mz XR rt σ0 H0 m0 (Rerun R program) 32) g' st2 (rtRel (Rl V H0 σ0 m0))

end

public section

section
variable {Trace Block : Type}
variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime}
  {S Sc : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {m0 : MachineData} {k : Nat}

/-- The first call's result is in the frame's slot: its address is that call's `rdi`. -/
theorem AtFirstOnce.slot {st1 : MachineState} (h : AtFirstOnce k m0 st1) : reg st1.data .rdi = base m0 + BitVec.ofNat 64 328 := by
  show st1.data.regs.get64 _ = _
  rw [h.1.regs _ (.ptr 0 328) (by heavy_decide)]
  show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 _ = _
  rw [base0 (entry_regions m0)]
  rfl

/-- **The state after a call of `execute_once`, for the runtime `σ2` and the heap `H2` that this call left.** `once_post` has it for some runtime and heap. -/
theorem now_after {σ1 σ2 : RtState} {H1 H2 : BitVec 64 → Prop} {kbl0 hd : List HeapBlock} {d d2 : MachineData} (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : Sc + frameSize ≤ S)
    (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 kbl0 d) (hrsp : rspOf d = base m0) (hk : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem d.dmem) (hr9 : reg d .r9 = reg m0 .r9) {o : Nat}
    (hrdi : reg d .rdi = base m0 + BitVec.ofNat 64 o) (hon : o + 296 ≤ frameSize + 8) (hkb : kbl0 = vecBlock 200 (fieldOf d.dmem (reg m0 .r9) 0) (fieldOf d.dmem (reg m0 .r9) 1))
    (hS2 : SharedStep V rt Sc σ1 σ2 H1 H2 (fun p ↦ InRange (reg d .rdi) 296 p ∨ InRange (reg d .r9) 24 p ∨ ∃ b ∈ onceBuf d, InRange b.1 b.2 p)
      (fun b ↦ b ∈ onceBuf d ∨ V.frees σ1 d.dmem H1 b) d d2) (ho : HandedOut σ1 d (fun b ↦ b ∈ onceBuf d ∨ V.frees σ1 d.dmem H1 b) σ2 H2 hd) :
    Now V Z σz mz rt σ0 H0 m0 σ2 H2 hd d2 := by
  obtain ⟨hnd, hout⟩ := ho
  have hB : onceBuf d = kbl0 := by unfold onceBuf; rw [hr9]; exact hkb.symm
  rw [hB] at hS2 hout
  rw [hr9, hrdi] at hS2
  have hfd : ∀ {b : HeapBlock}, (b ∈ kbl0 ∨ V.frees σ1 d.dmem H1 b) → ∀ {p}, InRange b.1 b.2 p → Src V H0 σ0 m0 p :=
    fun hb _ hp ↦ hb.elim (fun hb ↦ N.hd_src hb hp) fun hb ↦ N.fr_src hb hp
  have tr : ∀ {p}, Source σ1 d (fun b ↦ b ∈ kbl0 ∨ V.frees σ1 d.dmem H1 b) p → Src V H0 σ0 m0 p := fun {p} h ↦ by
    rcases h with h | h | ⟨b, hb, hp⟩
    · exact N.own p h
    · exact kept_none hk h
    · exact hfd hb hp
  obtain ⟨hsaved, hinv, hla, hso, -, hgot⟩ := hS2.post
  have hrel : ∀ p, (σ1.own p ∨ ∃ b, (b ∈ kbl0 ∨ V.frees σ1 d.dmem H1 b) ∧ InRange b.1 b.2 p) → Src V H0 σ0 m0 p :=
    fun p h ↦ h.elim (N.own p) fun ⟨b, hb, hp⟩ ↦ hfd hb hp
  -- What the callee changes, the run from `mz` may write.
  have hchg : ∀ q, (σ1.own q ∨ scratch d Sc q ∨ ((InRange (base m0 + BitVec.ofNat 64 o) 296 q ∨
      InRange (reg m0 .r9) 24 q ∨ ∃ b ∈ kbl0, InRange b.1 b.2 q) ∨ V.writes σ1 d.dmem H1 q ∨
      ∃ b, (b ∈ kbl0 ∨ V.frees σ1 d.dmem H1 b) ∧ InRange b.1 b.2 q) ∨ (d.dmem.get? q).isNone) → HeapByte Z σz mz q :=
    fun q h ↦ by
      rcases h with h | h | ((h | h | ⟨b, hb, h⟩) | h | ⟨b, hb, h⟩) | h
      · exact (N.seg.own q h).heap
      · exact H.seg.2 q (.inl (scratchRet_callee H.rtp hS hrsp (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))))
      · exact H.seg.2 q (.inl (scratchRet_of_frame H.rtp (by omega) hon h))
      · exact H.seg.2 q (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩)
      · exact (H.src_seg (N.hd_src hb h)).heap
      · exact (N.next q h).elim (fun h ↦ H.held q (V.writes_held H.shared.1 h)) fun h ↦ (H.src_seg h).heap
      · exact (H.src_seg (hfd hb h)).heap
      · exact (N.seg.gone q h).heap
  exact
      { df := hS2.df
        hole := N.hole.trans hS2.hole
        inv := hinv
        apart := hla
        got := hgot
        own := fun p hp ↦ tr (hS2.own p hp)
        live := fun b hb ↦ (hS2.live b hb).elim (N.live b) fun h ↦ .inr fun i hi ↦ tr (h i hi)
        keeps := fun b hb hn ↦ by
          have h0 : 0 < b.2 := (H.rtp.2.2.1.2.2 b hb).2.2.2.2.1
          exact hS2.keeps b (N.keeps b hb hn) fun h ↦ H.live_not_src hb hn h0 (hfd h (inRange_of h0))
        state := hS2.state
        grow := fun p hp ↦ (hS2.grow p hp).elim (N.grow p) fun h ↦ .inr (tr h)
        next := fun p hp ↦ (hS2.next p hp).elim (N.next p) fun h ↦ .inr (tr h)
        nextFrees := fun b hb ↦ (hS2.nextFrees b hb).elim
          (fun h ↦ h.elim (fun h ↦ .inr fun i hi ↦ N.hd_src h (inRange_of hi)) (N.nextFrees b))
          fun h ↦ .inr fun i hi ↦ tr (h i hi)
        out := ⟨hnd, fun b hb ↦ ⟨(hout b hb).1, (hout b hb).2.1, (hout b hb).2.2.1, fun i hi ↦
          tr ((hout b hb).2.2.2 i hi)⟩⟩
        seg :=
          { own := fun q hq ↦ H.src_seg (tr (hS2.own q hq))
            live := fun b hb q hq ↦ (hS2.live b hb).elim (fun h ↦ N.seg.live b h q hq) fun h ↦ by
              obtain ⟨i, hi, rfl⟩ := range_offset hq
              exact H.src_seg (tr (h i hi))
            gone := fun q hq ↦ by
              refine Classical.byContradiction fun hn ↦ ?_
              have hm : (d.dmem.get? q).isSome := by
                cases h : d.dmem.get? q with
                | none => exact absurd (N.seg.gone q (by rw [h]; rfl)) hn
                | some _ => rfl
              have h2 := hsaved.2 q (fun h ↦ hn (H.src_seg (hrel q h))) hm
              rw [Option.isNone_iff_eq_none.mp hq] at h2
              cases h2
            same := fun q hq ↦ (hso q fun h ↦ hq (hchg q h)).trans (N.seg.same q hq)
            hole := N.seg.hole.trans hS2.hole } }

/-- **`AtFirstOnce.back` for the runtime `σ1` and the heap `H1` that the first call left** (`OnceLeft`). -/
theorem AtFirstOnce.back_left {σ1 : RtState} {H1 : BitVec 64 → Prop} {st1 st2 : MachineState} (h : AtFirstOnce k m0 st1) (hS : Sc + frameSize ≤ S)
    (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (h1 : st2.pc = retOf st1.data) (h2 : rspOf st2.data = rspOf st1.data + 8#64)
    (h3 : OnceLeft V R XR rt Sc σ0 H0 program true st1.data st2.data σ1 H1) :
    ∃ g', At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceAt V Z σz mz XR rt σ0 H0 m0 (R program true) 328 σ1 H1) g' st2 (rtRel (Rl V H0 σ0 m0)) := by
  obtain ⟨g', hB⟩ := h.back hS H h1 h2 ⟨σ1, H1, h3⟩
  refine ⟨g', { hB with p := ?_ }⟩
  have hm := h.1
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 672 := rfl
  have hA := entry_at (k := k) H hS1
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨⟨hS0, -, -⟩, -⟩ := id H.rtp
  have hbt := base_toNat (m0 := m0) (by omega)
  have hb0 := base0 hreg
  have hptr : ∀ {r : Reg64} {o : Nat}, wEntry.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
    show st1.data.regs.get64 _ = _
    rw [hm.regs _ _ h]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 _ = _
    rw [hb0]
    rfl
  have hvar : ∀ (r : Reg64), wEntry.S0.reg r = some (.var r.idx) → reg st1.data r = reg m0 r :=
    fun r h ↦ (hm.regs _ _ h).trans (g0_reg r)
  have hrsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by heavy_decide)]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 328 := hptr (by heavy_decide)
  have hr9 : reg st1.data .r9 = reg m0 .r9 := by
    show st1.data.regs.get64 .r9 = _
    rw [hm.regs .r9 (.ptr 2 0) (by heavy_decide)]
    show (entry.envAt k (g0 m0) m0).base 2 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region2 hreg)]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk1r : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem st1.data.dmem := Kept.toRel hk1
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, frameSize)]) (by heavy_decide)
  have hkeepS : ∀ a, ¬scratchRet m0 S a → st1.data.dmem.get? a = m0.dmem.get? a :=
    fun a ha ↦ hso1 a fun h ↦ ha (inLim_stack H hS1 hreg h)
  have hso1' : SameOutside m0.dmem st1.data.dmem (W0 m0) :=
    hso1.mono fun a h ↦ inLim_w0' H hS1 hreg (by decide) h
  -- the `Vec`, off the stack: as at the entry
  obtain ⟨hmv, hnwv, hov⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  have hvk : ∀ j < 3, fieldOf st1.data.dmem (reg m0 .r9) j = fieldOf m0.dmem (reg m0 .r9) j :=
    fun j hj ↦ by
      unfold fieldOf
      exact wordOf_congr fun t ht ↦ by
        rw [addr_add]
        exact hkeepS _ (hov _ (by omega)).2
  have hv0' : fieldOf st1.data.dmem (reg m0 .r9) 0 = 0 := (hvk 0 (by decide)).trans H.pre.2.2.2.2.2.2.2.2.2.1
  have N1 := H.now.walk H hS1 hm.df (Kept.toRel (Kept.refl _)) hk1 hso1'
  have hkb : ([] : List HeapBlock) = vecBlock 200 (fieldOf st1.data.dmem (reg m0 .r9) 0)
      (fieldOf st1.data.dmem (reg m0 .r9) 1) := by rw [hv0']; rfl
  obtain ⟨hstep, o, ks, ebl, kbl, hR, hvec, hout, hslot, htop⟩ := h3
  rw [hr9] at hvec
  rw [hrdi] at hslot
  exact ⟨o, ks, ebl, kbl, now_after H hS N1 hrsp hk1r hr9 hrdi (by decide) hkb hstep hout, hR, hvec, hslot, htop⟩

/-- **From the first call's return**: an error or an execution returns from `execute_with`; `None`, whose first word is `2 ^ 64 - 1`, comes to the second call, with the
runtime and the heap that the first call left. -/
theorem second_called (hp : Placed code k) (hrun : OnceRuns C R x program) (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    {g : Nat → BitVec 64} {st : MachineState} {σ1 : RtState} {H1 : BitVec 64 → Prop}
    (hA1 : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceAt V Z σz mz XR rt σ0 H0 m0 (R program true) 328 σ1 H1) g st (rtRel (Rl V H0 σ0 m0))) :
    Eventually (step1 Host.exe) (fun st' ↦ (fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 ≠ 2 ^ 64 - 1 ∧ Done V C XR rt S σ0 H0 x program m0 st') ∨
      fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 = 2 ^ 64 - 1 ∧ AtSecondOnce V Z σz mz PR R XR rt S Sc σ0 H0 x program bl m0 k σ1 H1 st') st := by
  have hA : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceP V Z σz mz XR rt σ0 H0 m0 (R program true) 328) g st (rtRel (Rl V H0 σ0 m0)) := { hA1 with p := ⟨σ1, H1, hA1.p⟩ }
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 672 := rfl
  have hreg : after1.regions g = frameRs m0 := mk_regions hA
  have hreg' : (after1.envAt k g st.data).regions = frameRs m0 := hreg
  have hb0 := base0 hreg'
  obtain ⟨⟨hS0, -, -⟩, -⟩ := id H.rtp
  have hbt := base_toNat (m0 := m0) (by omega)
  have h30 := ghost30 hA hreg (off := 328) (by heavy_decide)
  have hv30 : (after1.envAt k g st.data).vars 30 = g 30 := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAfter1 ⟨rfl, rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- `ja` on `0 > len`: never
    rintro st1 ⟨-, hc, -⟩
    have h0 : ((SBool.cmp .ult .W64 (.lit 0) (.var 22)).not.and
        (SBool.cmp .eq .W64 (.lit 0) (.var 22)).not).eval (after1.envAt k g st.data) = true := hc.1
    rw [ja0_spec] at h0
    cases h0
  · -- `None`: the rerun
    rintro st1 ⟨hm, hc, hpc⟩
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after1.envAt k g st.data) = true := hc.2.1
    rw [eqLit_spec (by decide), hv30, h30] at hc2
    have hn1 : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 = 2 ^ 64 - 1 :=
      of_decide_eq_true hc2
    obtain ⟨o, ks, ebl, kbl, N, hR, hvec, hslot, -⟩ := hA1.p
    -- the first run is `None`
    have ho : o = .ok none := by
      match o, hslot with
      | .ok none, _ => rfl
      | .ok (some r), hs => exact absurd hn1 hs.1
      | .error e, hs => exact absurd (hs.1.symm.trans hn1) (by decide)
    subst ho
    have hptr : ∀ {r : Reg64} {o : Nat}, wAfter1.S1.reg r = some (.ptr 0 o) →
        reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
      show st1.data.regs.get64 _ = _
      rw [hm.regs _ _ h]
      show (after1.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
      rw [hb0]
      rfl
    have hvar : ∀ (r : Reg64), wAfter1.S1.reg r = some (.var r.idx) → reg st1.data r = reg m0 r :=
      fun r h ↦ (hm.regs _ _ h).trans (hA.fixed.regs r)
    have hrsp : rspOf st1.data = base m0 := by
      rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by heavy_decide)]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 32 := hptr (by heavy_decide)
    have hr9 : reg st1.data .r9 = reg m0 .r9 := by
      show st1.data.regs.get64 .r9 = _
      rw [hm.regs .r9 (.ptr 2 0) (by heavy_decide)]
      show (after1.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (region2 hreg')]
      exact BitVec.add_zero _
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hw1 : writesWithin wAfter1.S1 [(0, 0, frameSize), (2, 16, 24)] = true := by heavy_decide
    have hso1 := hm.sameOutside_within hA.wf hw1
    have hso1' : SameOutside st.data.dmem st1.data.dmem (W0 m0) :=
      hso1.mono fun a h ↦ inLim_w0' H hS1 hreg' (by decide) h
    obtain rfl : ebl = [] := hslot.2
    have N1 := N.walk H hS1 hm.df hA.kept hk1 hso1'
    have hfix : ∀ a, Fix V H0 σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a := fun a ha ↦
      (hm.sameOutside_within hA.wf hw1 a fun h ↦
        (inLim_frame_vec H hS1 hreg' (by decide) h).elim ha.2.2.1 ha.2.2.2.1).trans
            (stable H hS1 hA hreg (by decide) ha)
    -- the `Vec`: its capacity and buffer as the first run left them, its length `0`
    have hvk : ∀ i < 16, st1.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) := fun i hi ↦
      leaf_keep_vec H hS1 hreg' hm hA.wf hw1 (lo := 16) (by decide) hi (by omega)
    have hvf : ∀ j < 2, fieldOf st1.data.dmem (reg m0 .r9) j = fieldOf st.data.dmem (reg m0 .r9) j :=
      fun j hj ↦ fieldOf_move (N := 16) hvk (by omega)
    have hv2 : fieldOf st1.data.dmem (reg m0 .r9) 2 = 0 := by
      have := field_at hm (region2 hreg') (off := 16) (v := .lit 0) (by decide) (by heavy_decide)
      unfold fieldOf at this ⊢
      rw [BitVec.add_zero] at this
      rw [show 8 * 2 = 16 from rfl, this]
      rfl
    obtain ⟨hle, hcap, hlanes, hkbl⟩ := hvec
    have hflag : WordAt st1.data.dmem (rspOf st1.data + 8#64) 1 (false : Bool).toNat := by
      have hb := hm.mem 0 _ _ (region0 hreg') 8 (by decide)
      rw [show memByte (after1.envAt k g st.data) wAfter1.S1.mem 0 (base m0) 8 =
        some (Sym.byteOf ((Sym.lit 0).eval (after1.envAt k g st.data)) 0) by
          unfold memByte; rw [show findWrite 0 8 wAfter1.S1.mem = some (.lit 0, 0) by heavy_decide]]
        at hb
      rw [hrsp, show (false : Bool).toNat = (Sym.byteOf ((Sym.lit 0).eval
        (after1.envAt k g st.data)) 0).toNat by simp only [Sym.eval, Sym.byteOf]; decide]
      exact wordAt1 hb
    have hkb : [] ++ kbl = vecBlock 200 (fieldOf st1.data.dmem (reg m0 .r9) 0)
        (fieldOf st1.data.dmem (reg m0 .r9) 1) := by
      rw [hvf 0 (by decide), hvf 1 (by decide), ← hkbl]
      rfl
    have hPre : ExecuteOncePre V Z σz mz PR rt Sc σ1 H1 x program bl false st1.data :=
      once_pre H hS N1 hrsp hk01 hfix (hvar .rsi (by heavy_decide)) (hvar .rdx (by heavy_decide))
        (hvar .rcx (by heavy_decide)) (hvar .r8 (by heavy_decide)) hr9 hrdi (by decide) (by decide) hv2
        (by rw [hvf 0 (by decide)]; exact hcap) (by rw [hvf 1 (by decide)]; exact XR.lanesAt_ptr hlanes) hkb hflag
    refine .done _ (.inr ⟨hn1, ks, hR, hpc.1, hpc.2, hPre, fun st2 hpc2 hsp2 hq ↦ ⟨_, At2.call_result (Qc := ExecuteOncePost V R XR rt Sc σ1 H1 program false) (H' := NoH) hA hm (i := after2.i) rfl
      (σ := []) (res := []) (resM := resOf 0 32 30 37) (p := 3)
      (lim := [(0, 0, frameSize), (2, 16, 24)]) (clim := [(0, 32, 328), (2, 0, 24)]) (cp := [])
      (Rc := fun a ↦ Out V H0 σ0 S m0 a ∨ Unm m0 a)
      (B := after2) (P' := OnceP V Z σz mz XR rt σ0 H0 m0 (Rerun R program) 32)
      (by heavy_decide) (hpc2.trans hpc.2) hsp2 hq ?_⟩⟩)
    clear hq hsp2 hpc2 st2
    intro st2 hq
    obtain ⟨hP, hsv, hso2⟩ := once_post H hS N1 hrsp hk01 hr9 hrdi (by decide) hkb hq
    refine ⟨⟨hso2.mono fun a h ↦ ?_, fun a h ↦ h, fun r b n hr i hi h ↦
        not_ent h ((regions_ent H hS1 hreg' hr).2 i hi), hsv.kept.map_rt fun _ h ↦ h, hsv.regs⟩,
      (fun c hc ↦ by cases hc), fresh2_none (by decide : after2.rs.length ≤ 3),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] (resOf 0 32 30 37))
        (gC_gok _ _ _ _ _) (by heavy_decide) (h.elim id False.elim)), ?_⟩
    · rcases h with h | h | h
      · exact .inl (inLim_frame H hS1 hreg' (o := 32) (n := 296) (by decide) h (by decide) (by decide))
      · exact .inl (inLim_vec H hreg' (by decide) h)
      · exact .inr (.inl h)
    · obtain ⟨σ2, H2, on, ks2, ebl2, kbl2, h1, h2, h3⟩ := hP
      exact ⟨σ2, H2, on, ks2, ebl2, kbl2, h1, ⟨h2, ks, hR⟩, h3⟩
  · -- an error
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after1.envAt k g st.data) = true := hc.1
    rw [eqLit_spec (by decide), hv30] at hc1
    exact .done _ (.inl ⟨fun h ↦ absurd (h.symm.trans (h30.symm.trans (of_decide_eq_true hc1))) (by decide), exit_step H hS1 ⟨hrun.ok, hrun.err⟩ (by decide) hA hreg (by heavy_decide) hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (.inr ⟨by heavy_decide, by heavy_decide, of_decide_eq_true hc1⟩)⟩)
  · -- an execution
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after1.envAt k g st.data) = false := hc.1
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after1.envAt k g st.data) = false := hc.2.1
    rw [eqLit_spec (by decide), hv30] at hc1 hc2
    exact .done _ (.inl ⟨fun h ↦ of_decide_eq_false hc2 (h30.trans h), exit_step H hS1 ⟨hrun.ok, hrun.err⟩ (by decide) hA hreg (by heavy_decide) hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (.inl ⟨by heavy_decide, of_decide_eq_false hc2, of_decide_eq_false hc1⟩)⟩)

theorem AtSecondOnce.pc {σ1 : RtState} {H1 : BitVec 64 → Prop} {st1 : MachineState} (h : AtSecondOnce V Z σz mz PR R XR rt S Sc σ0 H0 x program bl m0 k σ1 H1 st1) : st1.pc = Kraken.label! executeOnceLabel := by
  obtain ⟨_, -, h, -⟩ := h
  exact h

/-- **From the second call's return to `execute_with`'s.** The second call has no segments, so its result is never `None`. -/
theorem AtSecondOnce.rest {σ1 : RtState} {H1 : BitVec 64 → Prop} {st1 : MachineState} (h : AtSecondOnce V Z σz mz PR R XR rt S Sc σ0 H0 x program bl m0 k σ1 H1 st1) (hp : Placed code k) (hrun : OnceRuns C R x program)
    (hS : frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) :
    ∃ ks, R program true (.ok none) ks ∧ ExecuteOncePre V Z σz mz PR rt Sc σ1 H1 x program bl false st1.data ∧
      ∀ st2 : MachineState, st2.pc = retOf st1.data → rspOf st2.data = rspOf st1.data + 8#64 → ExecuteOncePost V R XR rt Sc σ1 H1 program false st1.data st2.data →
        Eventually (step1 Host.exe) (Done V C XR rt S σ0 H0 x program m0) st2 := by
  obtain ⟨ks, h1, -, -, h2, h3⟩ := h
  exact ⟨ks, h1, h2, fun st2 a b c ↦ (h3 st2 a b c).elim fun _ hA ↦ after2_step hp hrun hS H hA⟩

end

end

end ProverX64V3Clmul.Shim.ExecuteWith

#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce.back_left
#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.second_called
#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtSecondOnce.rest
