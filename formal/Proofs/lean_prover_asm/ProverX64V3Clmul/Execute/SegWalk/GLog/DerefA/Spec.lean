module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA.Index
public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheProbe
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Ends
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref`, `a2`'s first `g_log_below` (x86-64): the copy's contract

`spec`: `derefA`'s `GLog.Spec`, the key `x` in RBX, the segment in RDI, the bound `MAX_CELLS`.

- the shared index (`index`): found, the logarithm at the join or the miss (`gLogBelow_lookup`);
- else the cache (`cache`, the probe `cache_probe` from `cache_walks`): found, the same
  (`gLogBelow_cache`);
- else `find_phase`: `GPow::find` (`find_call`), `None` to the miss (`gLogBelow_find_none`), else
  the cache's insert (`insert_call`) and the logarithm at the join or the miss
  (`gLogBelow_find_some`).

Along the way the machine is on its segment (`GSt`), as at the entry until `GPow::find`; `Inv`
is the walks' invariant: memory, RSP, RAX and the direction flag as at the entry (`GI`), the
copy's registers kept.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem SharedGPowTable)
open LeanVM.Parameters (K)

@[expose] public section

/-- The walks' invariant: the machine as at the entry (`GI`), the copy's registers kept. -/
def Inv [Kraken.Labels] (z : HCtx) (m : MachineData) : Prop :=
  GI z m ∧ ∀ r ∈ kept, reg m r = reg z.m0 r

end

public section

variable [Kraken.Labels] {z : HCtx}

omit [Kraken.Labels] in
theorem kept_saved : ∀ r ∈ kept, calleeSaved r = true := by decide

omit [Kraken.Labels] in
/-- The key read back from its lane. -/
theorem key_of_lane (x : K) : (⟨UInt64.ofBitVec x.lane.toBitVec⟩ : K) = x := by
  cases x; rfl

/-- **A quiet leaf keeps `Inv`.** -/
theorem keeps_of {S : SState} (hq : Quiet S kept) (hax : S.reg .rax = some (.ptr 2 0)) :
    Keeps z (Inv z) S := fun _ _ _ _ P hwf hm ↦
  ⟨P.1.quiet hwf hm hq.1 hq.2.1 hax, fun r hr ↦ (hm.regs r _ (hq.2.2 r hr)).trans (P.2 r hr)⟩

/-- A cache word at the segment's `192 + o`, in a walk's environment. -/
theorem cache_load {m : MachineData} (hd : m.dmem = z.m0.dmem) {ex : List Region}
    {ret : BitVec 64} {o v : Nat} (hw : WordAt z.m0.dmem (z.sa + 192#64 + BitVec.ofNat 64 o) 8 v) :
    (genv z m ex ret).load 1 (192 + o) 8 = BitVec.ofNat 64 v :=
  LoopEnv.load_of_wordAt genv_base1 (by
    rw [show (genv z m ex ret).mem0 = m.dmem from rfl, hd, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hw)

omit [Kraken.Labels] in
/-- The return slot, from a walk's writes at region `0`'s first 8 bytes. -/
theorem within_retSlot [Kraken.Labels] (H : HFrame z) {m : MachineData} {ex : List Region}
    {ret a : BitVec 64}
    (h : ∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))], ∃ b sz,
      (genv z m ex ret).regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧
        a.toNat < b.toNat + p.2.2) :
    InRange (z.R - 8#64) 8 a := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hp
  subst hp
  rw [show (genv z m ex ret).regions[0]? = some (z.R - 8#64, frameRegBytes) from
    LoopEnv.env_fixed (show (gRegs z)[0]? = some (z.R - 8#64, frameRegBytes) from rfl)] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  have hnwF : NoWrap (z.R - 8#64) frameRegBytes := H.frame.noWrap
  have hnw : NoWrap (z.R - 8#64) 8 := by unfold NoWrap at hnwF ⊢; simp only [frameRegBytes] at hnwF; omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  exact ⟨by simpa using h1, h2⟩

/-- RSP at a call leaf, `R - 8`. -/
theorem genv_ret {m : MachineData} {ex : List Region} {ret : BitVec 64} :
    (Sym.ptr 0 0).eval (genv z m ex ret) = z.R - 8#64 := by
  rw [show (Sym.ptr 0 0).eval (genv z m ex ret) = z.R - 8#64 + BitVec.ofNat 64 0 from
    LoopEnv.env_ptr (show (gRegs z)[0]? = some (z.R - 8#64, frameRegBytes) from rfl) 0]
  exact BitVec.add_zero _

/-- The cache's header, in a walk's environment. -/
theorem genv_cache {m : MachineData} {ex : List Region} {ret : BitVec 64} :
    (Sym.ptr 1 192).eval (genv z m ex ret) = z.sa + 192#64 :=
  LoopEnv.env_ptr (show (gRegs z)[1]? = some (z.sa, segBytes) from rfl) 192


end

public section

variable [Host] {k : Nat} {z : HCtx}

/-- **A walk at a cut's machine on its segment** (no region of its own, no register): well
formed, matching. -/
theorem genv_at (H : HFrame z) (hw0 : GWords z z.m0.dmem) {σ : RtState} {h : SegHdrs}
    {s : SegMem ProverAsm.Model.Hints.GPow} {tb : Option GPowHdr} {m : MachineData}
    (hS : GSt z σ h s tb m) (hr : rspOf m = z.R) (hdf : m.df = false) (ret : BitVec 64) :
    (genv z m [] ret).WFRo ∧ Match (genv z m [] ret) (sNone []) m :=
  ⟨genv_wf H (fun p hp ↦ hS.step.frame.1 p hp) (by simp) (by simp),
    genv_match hr (hS.gWords H hw0 hr hdf) (by simp) (by simp)⟩

/-- **The cache** (5491), from a machine of `Inv`, the key `x` in RBX: `x` cached with exponent
`e` (R12) at the join (6305) below `MAX_CELLS` or else the miss (6312); or not cached, at
`GPow::find`'s call (5537). -/
theorem cache (hpl : Placed code k) (H : HFrame z) (hw0 : GWords z z.m0.dmem) {x : K}
    (hx : reg z.m0 .rbx = x.lane.toBitVec) {R : MachineState → Prop}
    (found : ∀ (st : MachineState) (e : Nat),
      (st.pc = Host.addrOf (k + 6305) ∧ e < 268435456 ∨
        st.pc = Host.addrOf (k + 6312) ∧ 268435456 ≤ e) →
      Inv z st.data → reg st.data .r12 = BitVec.ofNat 64 e → z.s.seg.cache x = some e →
      Eventually (step1 Host.exe) R st)
    (miss : ∀ st : MachineState, st.pc = Host.addrOf (k + 5537) → Inv z st.data →
      z.s.seg.cache x = none → Eventually (step1 Host.exe) R st)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 5491)) (P : Inv z st.data) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨hd, hr, hax, hdf⟩, hk⟩ := P
  obtain ⟨hwf, hm⟩ := genv_none H hd hr (by rw [hd]; exact hw0) hax 0
  set env := genv z st.data [] 0 with henv
  obtain ⟨hwC, q0, a0, q1, a1, c1cx, c1x0, c1dx, c1si, c1di⟩ := cache_leaves
  have hc := cache_at H
  have hrbx : (Sym.reg .rbx).eval env = x.lane.toBitVec := (hk .rbx (by simp [kept])).trans hx
  have hitems : env.load 1 216 8 = BitVec.ofNat 64 z.h.cx.t.items :=
    cache_load (o := 24) hd hc.1.items
  have hmask : env.load 1 200 8 = BitVec.ofNat 64 z.h.cx.t.mask := cache_load (o := 8) hd hc.1.mask
  have hptr : env.load 1 192 8 = z.h.cx.ctrl := by
    rw [show (192 : Nat) = 192 + 0 from rfl, cache_load (o := 0) hd (by rw [BitVec.add_zero]; exact hc.1.ptr),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have P0 : Inv z st.data := ⟨⟨hd, hr, hax, hdf⟩, hk⟩
  refine walk_then hpl hwC hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc0, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- No items: nothing cached.
    have hlt : z.h.cx.t.items < 2 ^ 64 :=
      lt_of_lt_of_eq (LoopEnv.lt_of_wordAt hc.1.items) (by norm_num)
    have h0 : z.h.cx.t.items = 0 := by
      have h' : CmpOp.apply .eq .W64 (env.load 1 216 8) (BitVec.ofNat 64 0) = true := hc0
      rw [LoopEnv.eq64_apply, hitems, LoopEnv.toNat_ofNat64 hlt] at h'
      simpa using h'
    exact miss st1 hpc1 (keeps_of ⟨q0.1, q0.2.1, fun r hr ↦ q0.2.2 r (List.mem_cons_of_mem _ hr)⟩
      a0 P0 hwf hm1) (cache_none_of_empty H h0 x)
  -- The probe.
  obtain ⟨W, hq, hr12⟩ := cache_walks
  have kq : ∀ S ∈ [wG.S0, wG.S1, wG.S2, wB.S0, wK.S0, wK.S1, wK.S2, wK.S3], Keeps z (Inv z) S :=
    fun S hS ↦ keeps_of (hq S hS).1 (hq S hS).2
  refine cache_probe (I := Inv z) hpl H hw0 (fun P ↦ ⟨P.1.1, P.1.2.1, P.1.2.2.1⟩) W
    (kq _ (by simp)) (kq _ (by simp)) (kq _ (by simp)) (kq _ (by simp)) (kq _ (by simp))
    (kq _ (by simp)) (kq _ (by simp)) (fun _ _ _ P ↦ (P.2 .rbx (by simp [kept])).trans hx) hpc1
    (keeps_of ⟨q1.1, q1.2.1, fun r hr ↦ q1.2.2 r (List.mem_cons_of_mem _ hr)⟩ a1 P0 hwf hm1)
    ((hm1.regs _ _ c1cx).trans (eval_hashOf hrbx)) (hm1.regs _ _ c1di)
    ((hm1.regs _ _ c1si).trans hmask) ((hm1.regs _ _ c1dx).trans hptr)
    (h2_bytes hrbx (hm1.vregs .mm0 _ c1x0)) (fun st' hpc' P' hce ↦ miss st' hpc' P' hce)
    (fun lf hlf m ex st' e Pm hwfm hH hval he32 hce ↦ ?_)
  have hsm : smallE.eval (genv z m ex 0) = decide (e < 268435456) := by
    show CmpOp.apply .ult .W32 ((genv z m ex 0).load 3 8 4) (BitVec.ofNat 64 268435456) = _
    rw [hval, LoopEnv.ult32_apply, LoopEnv.toNat_ofNat64 (by omega), Nat.mod_eq_of_lt he32]
    rfl
  obtain ⟨hm', hc', hpc'⟩ := hH
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  have P' : Inv z st'.data := by
    rcases hlf with rfl | rfl <;> exact kq wK.S0 (by simp) Pm hwfm hm'
  have h12 : reg st'.data .r12 = BitVec.ofNat 64 e := by
    rcases hlf with rfl | rfl <;> exact (hm'.regs .r12 _ hr12).trans hval
  rcases hlf with rfl | rfl
  · have hb : smallE.eval (genv z m ex 0) = true := hc'.1
    rw [hsm] at hb
    exact found st' e (.inl ⟨hpc', of_decide_eq_true hb⟩) P' h12 hce
  · have hb : smallE.eval (genv z m ex 0) = false := hc'.1
    rw [hsm] at hb
    exact found st' e (.inr ⟨hpc', by have := of_decide_eq_false hb; omega⟩) P' h12 hce

/-- **`GPow::find` and the insert** (5537), from a machine of `Inv`, the key `x` in neither the
index nor the cache: `g_log_below`'s result. -/
theorem find_phase (hpl : Placed code k) (H : HFrame z) (hw0 : GWords z z.m0.dmem) {T : Nat}
    (hF : FindSpec z.rt T) (hT : T + findFrame = z.S) (hI : CacheInsertSpec z.rt z.S) {x : K}
    (hx : reg z.m0 .rbx = x.lane.toBitVec)
    (hl : SharedGPowTable.lookup z.s.mem.g x = none) (hc : z.s.seg.cache x = none)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 5537)) (P : Inv z st.data) :
    Eventually (step1 Host.exe) (Post k derefA z x 268435456) st := by
  obtain ⟨⟨hd, hr, hax, hdf⟩, hk⟩ := P
  have hS0 : GSt z z.σ z.h z.s z.tb st.data := (GSt.start H).congr hd
  obtain ⟨hwf, hm⟩ := genv_none H hd hr (by rw [hd]; exact hw0) hax
    (Host.addrOf (k + 5543)).toBitVec
  obtain ⟨hwF, fw, frsp, frdi, frsi, frdx, fkeep, hwR, rq0, rw1, rrsp1, rrdi1, rrsi1, rr12, rrdx,
    rkeep⟩ := find_leaves
  have stop : ∀ st', AtStop st' → Eventually (step1 Host.exe) (Post k derefA z x 268435456) st' :=
    fun st' h ↦ .done _ (.inr (.inr h))
  refine walk_then hpl hwF hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  set env := genv z st.data [] (Host.addrOf (k + 5543)).toBitVec with henv
  have k1 : ∀ r ∈ kept, reg st1.data r = reg z.m0 r := fun r hr ↦
    (hm1.regs r _ (fkeep r (List.mem_cons_of_mem _ hr))).trans (hk r hr)
  have hx1 : (⟨UInt64.ofBitVec (reg st1.data .rsi)⟩ : K) = x := by
    rw [show reg st1.data .rsi = _ from hm1.regs _ _ frsi]
    show (⟨UInt64.ofBitVec (reg st.data .rbx)⟩ : K) = x
    rw [hk .rbx (by simp [kept]), hx, key_of_lane]
  refine find_call hF hT H hS0 hr hdf hpc1.1 hpc1.2 ((hm1.regs .rsp _ frsp).trans genv_ret)
    (hm1.df.trans hdf) (hm1.kept_ro hwf)
    ((hm1.sameOutside_within hwf fw).mono fun _ h ↦ within_retSlot H h)
    ((hm1.regs _ _ frdi).trans genv_gpow) (hm1.regs _ _ frdx)
    (by unfold ProverAsm.Model.Hints.maxIndex; decide)
    (fun st2 σ2 h2 tb2 hpc2 hr2 hsv2 hdf2 hS2 hopt ↦ ?_) stop
  rw [hx1] at hopt
  have k2 : ∀ r ∈ kept, reg st2.data r = reg z.m0 r := fun r hr ↦
    (hsv2.1 r (kept_saved r hr)).trans (k1 r hr)
  obtain ⟨hwf2, hm2⟩ := genv_at H hw0 hS2 hr2 hdf2 (Host.addrOf (k + 5549)).toBitVec
  set env2 := genv z st2.data [] (Host.addrOf (k + 5549)).toBitVec with henv2
  have hfind : SharedGPowTable.find z.s.mem.g x 268435456 = z.s.mem.g.findBelow x 268435456 := rfl
  have hnoneF : noneF.eval env2 = !decide ((reg st2.data .rax).toNat % 2 ^ 32 = 1) := by
    show (!CmpOp.apply .eq .W32 (reg st2.data .rax) (BitVec.ofNat 64 1)) = _
    rw [LoopEnv.eq32_apply]
    rfl
  have hrax : ((reg st2.data .rax).setWidth 32).toNat = (reg st2.data .rax).toNat % 2 ^ 32 :=
    BitVec.toNat_setWidth _ _
  refine walk_then hpl hwR hwf2 ⟨trivial, rfl, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, trivial⟩
  · -- `None`: the miss.
    have hn : z.s.mem.g.findBelow x 268435456 = none := by
      have h' : noneF.eval env2 = true := hc3
      rw [hnoneF, Bool.not_eq_true', decide_eq_false_iff_not] at h'
      cases hf : z.s.mem.g.findBelow x 268435456 with
      | none => rfl
      | some e =>
        have := hopt.1
        rw [hf] at this
        exact absurd (by rw [← hrax, this]; rfl) h'
    exact .done _ (post_none (gLogBelow_find_none hl hc (hfind.trans hn)) hpc3
      (GSt.toEnd H (hS2.congr (hm3.dmem_eq_ro hwf2 rq0.1)) ((hm3.regs .rsp _ rq0.2.1).trans genv_rsp)
        (hm3.df.trans hdf2) fun r hr ↦
          (hm3.regs r _ (rq0.2.2 r (List.mem_cons_of_mem _ hr))).trans (k2 r hr)))
  -- `Some e`: the insert.
  have h1 : (reg st2.data .rax).toNat % 2 ^ 32 = 1 := by
    have h' : noneF.eval env2 = false := hc3
    rw [hnoneF, Bool.not_eq_false', decide_eq_true_eq] at h'
    exact h'
  obtain ⟨e, hf⟩ : ∃ e, z.s.mem.g.findBelow x 268435456 = some e := by
    cases hf : z.s.mem.g.findBelow x 268435456 with
    | some e => exact ⟨e, rfl⟩
    | none =>
      have := hopt.1
      rw [hf] at this
      rw [← hrax, this] at h1
      cases h1
  have he : e < 268435456 :=
    ((H.on.held.inv.findBelow x (by unfold ProverAsm.Model.Hints.maxIndex; decide) e).mp hf).1
  have hdx : (reg st2.data .rdx).setWidth 32 = BitVec.ofNat 32 e := hopt.2 e hf
  have hdxn : (reg st2.data .rdx).toNat % 2 ^ 32 = e := by
    have := congrArg BitVec.toNat hdx
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  have k3 : ∀ r ∈ kept, reg st3.data r = reg z.m0 r := fun r hr ↦
    (hm3.regs r _ (rkeep r hr)).trans (k2 r hr)
  have h12 : reg st3.data .r12 = BitVec.ofNat 64 e := by
    rw [show reg st3.data .r12 = _ from hm3.regs _ _ rr12]
    show UnOp.apply .trunc .W32 (reg st2.data .rdx) = _
    rw [LoopEnv.trunc32_eval, hdxn]
  have hnote : cacheNote z.s (cacheArgs st3.data).1 (cacheArgs st3.data).2 =
      { z.s with seg.cache := fun y ↦ if y = x then some e else z.s.seg.cache y } := by
    have hsi : reg st3.data .rsi = x.lane.toBitVec :=
      (hm3.regs _ _ rrsi1).trans ((hsv2.1 .rbx rfl).trans (k1 .rbx (by simp [kept]) |>.trans hx))
    have hdx3 : reg st3.data .rdx = reg st2.data .rdx := hm3.regs _ _ rrdx
    have hv : (UInt32.ofBitVec ((reg st3.data .rdx).setWidth 32)).toNat = e := by
      rw [hdx3, hdx]
      show (BitVec.ofNat 32 e).toNat = e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [cacheNote, cacheArgs, hsi, hv, key_of_lane]
  refine insert_call hI H hS2 hr2 hdf2 hpc3.1 hpc3.2 ((hm3.regs .rsp _ rrsp1).trans genv_ret)
    (hm3.df.trans hdf2) (hm3.kept_ro hwf2)
    ((hm3.sameOutside_within hwf2 rw1).mono fun _ h ↦ within_retSlot H h)
    ((hm3.regs _ _ rrdi1).trans genv_cache) (fun st4 σ4 h4 tb4 hpc4 hr4 hsv4 hdf4 hS4 ↦ ?_) stop
  rw [hnote] at hS4
  have k4 : ∀ r ∈ kept, reg st4.data r = reg z.m0 r := fun r hr ↦
    (hsv4.1 r (kept_saved r hr)).trans (k3 r hr)
  have h124 : reg st4.data .r12 = BitVec.ofNat 64 e := (hsv4.1 .r12 rfl).trans h12
  obtain ⟨hwf4, hm4⟩ := genv_at H hw0 hS4 hr4 hdf4 0
  obtain ⟨hwI, iq⟩ := ins_leaves
  have hsr : smallR.eval (genv z st4.data [] 0) = decide (e < 268435456) := by
    show CmpOp.apply .ult .W32 (reg st4.data .r12) (BitVec.ofNat 64 268435456) = _
    rw [h124, LoopEnv.ult32_apply, LoopEnv.toNat_ofNat64 (by omega), Nat.mod_eq_of_lt (by omega)]
    rfl
  have hend : ∀ st5 : MachineState, Match (genv z st4.data [] 0) wI.S0 st5.data →
      GLogEnd z derefA { z.s with seg.cache := fun y ↦ if y = x then some e else z.s.seg.cache y }
        st5.data ∧ reg st5.data .r12 = BitVec.ofNat 64 e := fun st5 hm5 ↦
    ⟨GSt.toEnd H (hS4.congr (hm5.dmem_eq_ro hwf4 iq.1)) ((hm5.regs .rsp _ iq.2.1).trans genv_rsp)
      (hm5.df.trans hdf4) fun r hr ↦
        (hm5.regs r _ (iq.2.2 r (List.mem_cons_of_mem _ hr))).trans (k4 r hr),
     (hm5.regs .r12 _ (iq.2.2 .r12 List.mem_cons_self)).trans h124⟩
  have hg := gLogBelow_find_some (b := 268435456) hl hc (hfind.trans hf)
  refine walk_then hpl hwI hwf4 ⟨trivial, trivial, trivial⟩ hpc4 hm4
    ⟨fun st5 ⟨hm5, ⟨hc5, _⟩, hpc5⟩ ↦ ?_, fun st5 ⟨hm5, ⟨hc5, _⟩, hpc5⟩ ↦ ?_, trivial⟩
  · have hb : smallR.eval (genv z st4.data [] 0) = true := hc5
    rw [hsr] at hb
    exact .done _ (post_of hg (fun _ ↦ ⟨hpc5, (hend st5 hm5).2⟩)
      (fun h ↦ absurd (of_decide_eq_true hb) h) (hend st5 hm5).1)
  · have hb : smallR.eval (genv z st4.data [] 0) = false := hc5
    rw [hsr] at hb
    exact .done _ (post_of hg (fun h ↦ absurd h (of_decide_eq_false hb)) (fun _ ↦ hpc5)
      (hend st5 hm5).1)

/-- **`derefA`'s contract**: from the entry (5456), the key `x` in RBX and the segment in RDI,
`g_log_below(x, MAX_CELLS)`'s logarithm in R12 at the join (6305), its miss at the miss (6312), or
a stop entry in `GPow::find` or the insert. -/
theorem spec (hpl : Placed code k) (H : HFrame z) (hw0 : GWords z z.m0.dmem) {T : Nat}
    (hF : FindSpec z.rt T) (hT : T + findFrame = z.S) (hI : CacheInsertSpec z.rt z.S)
    (hdi : reg z.m0 .rdi = z.sa) {x : K} (hx : derefA.key.Key z z.m0 x) :
    Spec k derefA z x 268435456 := by
  have hx' : reg z.m0 .rbx = x.lane.toBitVec := hx
  have hdf := H.on.df
  have hend : ∀ {m : MachineData}, Inv z m → GLogEnd z derefA z.s m := fun P ↦
    GSt.toEnd H ((GSt.start H).congr P.1.1) P.1.2.1 P.1.2.2.2 P.2
  refine index hpl H hw0 hdf hdi hx' (fun st e hpe P hk h12 hf ↦ ?_) (fun st hpc P hk hf ↦ ?_)
  · -- In the shared index.
    have hg := gLogBelow_lookup (b := 268435456) (s := z.s) (x := x) (by rw [lookup_eq]; exact hf)
    exact .done _ (post_of hg (fun he ↦ ⟨(hpe.resolve_right fun h ↦ absurd h.2 (by omega)).1, h12⟩)
      (fun he ↦ (hpe.resolve_left fun h ↦ he h.2).1) (hend ⟨P, hk⟩))
  have hl : SharedGPowTable.lookup z.s.mem.g x = none := by rw [lookup_eq]; exact hf
  refine cache hpl H hw0 hx' (fun st' e hpe P' h12 hce ↦ ?_)
    (fun st' hpc' P' hce ↦ find_phase hpl H hw0 hF hT hI hx' hl hce hpc' P') hpc
    ⟨P, fun r hr ↦ hk r (List.mem_cons_of_mem _ hr)⟩
  -- In the cache.
  have hg := gLogBelow_cache (b := 268435456) hl hce
  exact .done _ (post_of hg (fun he ↦ ⟨(hpe.resolve_right fun h ↦ absurd h.2 (by omega)).1, h12⟩)
      (fun he ↦ (hpe.resolve_left fun h ↦ he h.2).1) (hend P'))

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA
