module

public import ProverAsm.Transcript.X64Tier.Announce.Step

/-!
# `announce_public` inlined into `cpu::prove_execution`: `duplex` before the fifth scalar

`dup_step`: from 3137, four scalars waiting, the walk `wD` calls `duplex(480(%rsp), 960(%rsp))`; its contract returns at
3146 with nothing waiting, the state between two scalars (`St`) on the `duplexed` sponge.
-/

namespace ProverAsm.Transcript.X64Tier.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.Transcript NativeProver.Transcript
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {n : Nat} {σ0 : RtState} {m0 : MachineData} {σ : RtState}
  {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {v : Nat → BitVec 64}

/-- **`duplex` before the fifth scalar.** -/
theorem dup_step (hp : Placed code k) (hD : DuplexSpec) (hn : duplexStack + 16 ≤ n) (hb : Base rt n σ0 m0)
    (hw : WordsHold m0 v [w6, w7] m0) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3137))
    (hst : St rt n σ0 m0 σ sponge proof pv st.data) (hr : RegsHold m0 v (rspR :: r4) st.data)
    (hg : sponge.ground = none) (h4 : sponge.pending.length = 4) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3146) ∧
      St rt n σ0 m0 σ (duplexed sponge) proof pv st'.data ∧ RegsHold m0 v (rspR :: r4) st'.data) st := by
  have hDS : duplexStack = 296 := rfl
  rw [hDS] at hn
  have hnw := hb.noWrap
  have hlow := hb.low
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hnw' : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hnw
  obtain ⟨g, hge⟩ : ∃ g, g = gS m0 v 0 0 := ⟨_, rfl⟩
  have hreg : (c4.envAt k g st.data).regions = [(Fragment.fragBase m0, 2896)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (c4.envAt k g st.data) = gS m0 v 0 0 j := by rw [hge]; exact fun _ => rfl
  have h0 : (c4.envAt k g st.data).regions[0]? = some (Fragment.fragBase m0, 2896) := by rw [hreg]; rfl
  have hb0 : (c4.envAt k g st.data).base 0 = Fragment.fragBase m0 := Env.base_eq h0
  have hsome := frame_some hb (d := st.data) fun p hp => (hst.held hp).1
  have hwfE : (c4.envAt k g st.data).WFRo := by rw [hge]; exact cutF_wf (by omega) hnw hsome
  have hwd := words_keep (d := st.data) hb hw (by decide) hst.same
  have hmatch : Match (c4.envAt k g st.data) c4.S st.data := by
    obtain ⟨ht, hc⟩ := fs_words hst.ps.1 hg
    rw [hge]
    refine cutF_match hr (by decide) (fun w hw' i hi => ?_) (by decide)
    rcases List.mem_append.mp hw' with hw' | hw'
    · simp only [fsW, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · have := ht i hi
        rwa [Init.frame_add] at this
      · have := hc i hi
        rw [Init.frame_add, h4, show 960 + (232 + i) = 1192 + i by omega] at this
        exact this
    · exact hwd w hw' i hi
  refine walk_then hp wD hwfE ⟨rfl, trivial⟩ hpc hmatch ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := wD_ok
  have hk1 := hm.kept_ro hwfE
  have hs1 := hm.sameOutside_within hwfE d1
  have hptr : ∀ o : Nat, 8 ≤ o → (Sym.ptr 0 (o : Int)).eval (c4.envAt k g st.data) = frameAt m0 (o - 8) :=
    fun o ho => by
      show (c4.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) = _
      rw [hb0, BitVec.ofInt_natCast]
      exact Init.frag_at m0 ho
  have hrdi : reg st1.data .rdi = frameAt m0 480 := (hm.regs _ _ d3).trans (hptr 488 (by decide))
  have hrsi : reg st1.data .rsi = frameAt m0 960 := (hm.regs _ _ d4).trans (hptr 968 (by decide))
  have hrsp : rspOf st1.data = Fragment.fragBase m0 := by
    refine (hm.regs _ _ d5).trans ?_
    show (c4.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  -- the state at the call: the walk wrote the return slot
  have hret : ∀ a, InLim (c4.envAt k g st.data) [(0, 0, 8)] a →
      (rspOf m0).toNat - 8 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := fun a ha => by
    obtain ⟨q, hq, e1, e2⟩ := Init.lim_addr h0 (by omega) (by decide) ha
    rw [List.mem_singleton] at hq
    subst hq
    simp only at e1 e2
    omega
  have hst1 : St rt n σ0 m0 σ sponge proof pv st1.data := by
    refine St.keep hst hb (hm.df.trans hst.df) hk1 hs1 (fun a ha => ?_) (FsAt.keep hst.ps.1 hs1 fun i hi ha => ?_)
    · have h1 := hret a ha
      exact ⟨by omega, by omega, .inr (.inl (hb.low_iff.mpr (by omega))), by omega⟩
    · have h1 := hret _ ha
      have hi' : i < 240 := hi
      rw [Init.frame_add, Init.slotN hnw (by omega)] at h1
      omega
  have hsubN : (rspOf st1.data - BitVec.ofNat 64 duplexStack).toNat = (rspOf m0).toNat - 304 := by
    rw [hrsp, hDS, Fragment.sub_toNat (by rw [hfb]; omega), hfb]; omega
  have hslot : ∀ o l, o + l ≤ 2888 → Mapped st1.data.dmem (frameAt m0 o) l := fun o l hol i hi => by
    rw [Init.frame_add]
    exact (hst1.held (hb.slot_held (by omega))).1
  have hpre : DuplexPre sponge st1.data := by
    refine ⟨hst1.df, ⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun i hi => ?_⟩, St.rc hb hst1,
      hrsi ▸ hst1.ps.1, by rw [hrdi]; exact hslot 480 24 (by decide), ?_⟩
    · refine (hst1.held (hb.held _ (hb.stk_iff.mpr ?_))).1
      rw [hDS] at hi
      rw [toNat_add_ofNat _ _ (by rw [hsubN]; omega), hsubN]
      omega
    · have a3 := hb.rcApart
      have n3 := hb.rcNoWrap
      have e1 := Init.slotN hnw (o := 480) (by decide)
      have e2 := Init.slotN hnw (o := 960) (by decide)
      have hstk := hb.stk_toNat
      have hsz : (stkFrame m0 n).2 = n + 2880 := rfl
      have hRS : rcSize = 192 := rfl
      have hSS : stateSize = 240 := rfl
      have hXS : scalarSize = 24 := rfl
      unfold Apart at a3
      rw [hstk, hsz] at a3
      unfold NoWrap at n3
      show Statement.TranscriptTier.Disjoint [(rspOf st1.data - BitVec.ofNat 64 duplexStack, duplexStack + 8),
        (Statement.TranscriptTier.rcAddr, rcSize), (reg st1.data .rsi, stateSize), (reg st1.data .rdi, scalarSize)]
      rw [hrsi, hrdi]
      generalize Statement.TranscriptTier.rcAddr = rc at n3 a3 ⊢
      generalize rspOf st1.data - BitVec.ofNat 64 duplexStack = sb at hsubN ⊢
      refine disjoint4_iff.mpr ⟨⟨?_, n3, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (first | unfold NoWrap | unfold Apart) <;> omega
  refine call_leaf hpc1 (hD sponge) hpre fun st2 hpc2 hsp2 hq => .done _ ⟨hpc2, ?_, ?_⟩
  · obtain ⟨-, hfs2, hso, hsv, hdf2⟩ := hq
    rw [hrsi] at hfs2
    rw [hrsi, hrdi] at hso
    refine St.keep hst1 hb hdf2 hsv.2 hso (fun a ha => ?_) hfs2
    rcases ha with ha | ha | ha
    · have h1 := (Init.slot_inRange (o := 960) (n := 240) hnw (by decide) (by decide)).mp ha
      refine ⟨by omega, by omega, .inr (.inr (.inl ?_)), by omega⟩
      exact (Init.slot_inRange (o := 960) (n := 288) hnw (by decide) (by decide)).mpr (by omega)
    · have h1 := (Init.slot_inRange (o := 480) (n := 24) hnw (by decide) (by decide)).mp ha
      exact ⟨by omega, by omega, .inr (.inr (.inr ha)), by omega⟩
    · have h1 := Init.callee_scratch hrsp (n := 296) (by omega) ha
      clear ha
      exact ⟨by omega, by omega, .inr (.inl (hb.low_iff.mpr (by omega))), by omega⟩
  · intro q hq'
    rcases List.mem_cons.mp hq' with rfl | hq'
    · refine hsp2.trans ?_
      rw [hrsp]
      rfl
    · refine (hq.2.2.2.1.1 q.1 ?_).trans ((regs_of_leaf hv hb0 hm d2 (by decide)) q hq')
      have : ∀ q ∈ r4, calleeSaved q.1 = true := by decide
      exact this q hq'

end

end

end ProverAsm.Transcript.X64Tier.Announce
