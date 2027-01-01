module

public import ProverX64V3Clmul.Execute.SegRun.Worker.OutKit
public import ProverAsm.Runtime.X64.CallRule

/-!
# The segment worker (x86-64): the output path's calls that give blocks back

- `Mid.release`: the segment's facts after the runtime took back some of its blocks;
- `drop_call`: `drop_glue::<Out>` of the out at frame 888 (`OutDropSpec`), its blocks given back;
- `free_call`: `free` of one of the segment's blocks (`FreeSpec`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region LiveSwap BlocksLive)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- **The segment's facts after the runtime took back its blocks `bo`**, a call from the frame's
base given `G` within them. -/
theorem Mid.release (he : c.Entry) {cc : Nat} {σ' σ'' : RtState} {bl : Nat → List Region}
    {bo rest : List Region} {F : Option (Nat → Cell)} {d1 d2 : MachineData}
    (h : Mid c cc σ' bl (bo ++ rest) F d1) (h1 : c.lo ≤ cc) (h2 : cc < c.hi)
    (hd : rspOf d1 = c.fr.base) {G : BitVec 64 → Prop} (hG : ∀ q, G q → InRegions bo q)
    (hpost : RtPost c.rt c.S σ' σ'' G d1 d2) (hk2 : Kept d1.dmem d2.dmem) (hsw : LiveSwap σ' σ'' bo [])
    (hh : HoleKept d1 d2) : Mid c cc σ'' bl rest F d2 := by
  have hpos := h.xbDisj.2
  have hpw := List.pairwise_append.mp h.xbDisj.1.2
  have hrt : c.fr.RtNow σ'' (rest ++ doneBlocks bl c.lo cc) d2 := by
    refine Fr.RtNow.take he.ok (bo := bo) (by rw [← List.append_assoc]; exact h.rt) h.kept hpost hk2
      hG hsw (fun b hb ↦ hpos b (List.mem_append_left _ hb)) (fun b hb hbo ↦ ?_) hh
    have hb0 := hpos b (List.mem_append_left _ hbo)
    rcases List.mem_append.mp hb with hb | hb
    · exact not_apart_self hb0 (hpw.2.2 b hbo b hb)
    · exact h.xbFoot b (List.mem_append_left _ hbo) 0 hb0
        (.inr (.inl ⟨b, hb, inRange_of_lt _ hb0⟩))
  refine h.call he h1 h2 hd (fun a ha ↦ ?_) (fun a ha hf ↦ ?_) hpost hk2 hrt
    (fun b hb ↦ h.xbFoot b (List.mem_append_right _ hb))
    ⟨⟨fun b hb ↦ h.xbDisj.1.1 b (List.mem_append_right _ hb), hpw.2.1⟩,
      fun b hb ↦ hpos b (List.mem_append_right _ hb)⟩
  · obtain ⟨b, hb, hin⟩ := hG a ha
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact .inl (h.rt.heapish (List.mem_append_left _ (List.mem_append_left _ hb)) i hi)
  · obtain ⟨b, hb, hin⟩ := hG a ha
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact h.xbFoot b (List.mem_append_left _ hb) i hi hf

omit [GPowTable T] [SharedGPowTable T] in
/-- **The out at frame 888 and its blocks lie where its drop asks** (`OutPlace`), at a call from the
frame's base: the out in the frame, above the callee's stack, its blocks from the allocator. -/
theorem outPlace_frame (he : c.Entry) {σ' : RtState} {xb bo : List Region}
    {d : MachineData} (hrt : c.fr.RtNow σ' xb d) (hd : rspOf d = c.fr.base)
    (hk : Kept c.m0.dmem d.dmem) (hrdi : reg d .rdi = c.outF) (hbo : ∀ b ∈ bo, b ∈ xb) :
    OutPlace σ' d c.S bo := by
  have hfc : c.fr.Clean c.fr.base (2096 + 8) := he.ok.frame_clean
  have hc : c.fr.Clean c.outF outBytes := hfc.sub (o := 888) (by decide) (by decide)
  have hnot : ∀ p, InRange c.outF outBytes p → ¬ c.fr.Heapish p := fun p hp hh ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_addr hp
    exact Fr.heapish_not_clean hh hc hj rfl
  have hbh : ∀ p, InRegions bo p → c.fr.Heapish p := fun p ⟨b, hb, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact hrt.heapish (hbo b hb) i hi
  have hO : c.outF.toNat = c.fr.base.toNat + 888 := by
    have : c.fr.base.toNat + (2096 + 8) ≤ 2 ^ 64 := hfc.1
    exact toNat_add_ofNat _ _ (by omega)
  unfold OutPlace
  rw [hrdi]
  refine ⟨fun j hj ↦ hk _ (hc.2.1 j hj), hc.1, fun l hl j hj h ↦ ?_, fun p hp ↦
    ⟨fun ho ↦ hnot p hp (hrt.own p ho), fun h ↦ ?_, fun h ↦ hnot p hp (hbh p h)⟩,
    fun p hp h ↦ he.ok.not_scratchRet_of_heapish (hbh p hp) (he.ok.scratch_sub hd h)⟩
  · obtain ⟨i, hi, e⟩ := inRange_addr h
    refine he.ok.2.2.2.2.2 l hl j hj ?_
    rw [e, show c.outF + BitVec.ofNat 64 i = c.fr.base + BitVec.ofNat 64 (888 + i) from addr_add _ _ _]
    exact he.ok.frame_scratch (inRange_of_lt _ (show 888 + i < 2096 + 8 by unfold outBytes at hi; omega))
  · obtain ⟨h1, h2, h3, h4⟩ := he.ok.rsp_toNat
    have h1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := h1
    have h3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
        (rspOf c.m0).toNat - (c.S + workerFrame) := h3
    have h4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := h4
    have hF : workerFrame = 2096 := rfl
    have h' : InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)) (c.S + 8) p := by
      unfold scratchRet at h
      rw [hd, show c.fr.base - BitVec.ofNat 64 c.S =
        rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame) from he.ok.base_sub] at h
      exact h
    rw [inRange_iff hc.1, hO] at hp
    rw [inRange_iff (by rw [h3']; omega), h3'] at h'
    omega

end

section
variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [GPowTable T] [SharedGPowTable T] in
/-- **A call into the runtime from a later cut**, its `RtPost` given the segment's blocks `bo`: the
call's effect, every region of the cut clean. -/
theorem seg_callEff (he : c.Entry) {A B : Cut2} {j : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) (hArs : A.rs = segRs)
    (hAlab : A.labels = gotLs) {cc : Nat} (hgh : Ghosts c g cc) (hcc : cc < c.hi)
    {σ' σ'' : RtState} {xb : List Region} {bo : List Region} (hbo : ∀ b ∈ bo, b ∈ xb)
    {d1 d2 : MachineData} (hrt : c.fr.RtNow σ' xb d1) (hd : rspOf d1 = c.fr.base)
    (hk0 : Kept c.m0.dmem d1.dmem) (hk1 : Kept st.data.dmem d1.dmem) {G : BitVec 64 → Prop}
    (hG : ∀ q, G q → InRegions bo q) (hpost : RtPost c.rt c.S σ' σ'' G d1 d2) (hk2 : Kept d1.dmem d2.dmem)
    {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} :
    CallEff (A.envAt k g st.data) c.Out c.m0 B g' p clim (c.fr.rtFoot σ' d1 G) d1 d2 := by
  have hA16 : A.rs.take 16 = segRs := by rw [hArs]; rfl
  have hbg : BaseG c g := base_of (segRs_take7 hA16) hAlab he hA
  have hcl : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[r]? = some (b, n) → c.fr.Clean b n := fun r b n hr ↦ by
    have hr16 : r < 16 := by
      have := regions_lt (B := A.toCut) hr
      rw [show A.toCut.rs = A.rs from rfl, hArs] at this
      simpa [segRs, entryRs, envRs] using this
    exact seg_clean16 he hbg hgh hcc hA16 hr16 hr
  have hheap : ∀ q, G q → c.fr.Heapish q := fun q hq ↦ by
    obtain ⟨b, hb, hin⟩ := hG q hq
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact hrt.heapish (hbo b hb) i hi
  refine CallEff.mono (CallEff.full (Fr.callEff_rt he.ok hrt hd hk0.toRel hheap hpost
    (fun r b n hr i hi ↦ hk1 _ (hA.wf.mapped r b n hr i hi)) fun r b n hr i hi ↦ ?_) hk2)
    fun _ h ↦ .inl h
  have hc := hcl r b n hr
  exact ⟨Fr.not_own_clean hrt.own hc hi, he.ok.not_scratch_clean hd hc hi,
    fun h ↦ Fr.heapish_not_clean (hheap _ h) hc hi rfl⟩

/-- **`drop_glue::<Out>` of the out at frame 888** from a later cut `A`, the leaf writing only the
frame (`lim`): the out holding `og` and owning the segment's blocks `bo`, the runtime takes them
back; at `B` with the ghosts `gC σ`, the segment's blocks `rest`, or a stop. -/
theorem drop_call (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hdrop : OutDropE ρ c.K c.rt c.S) {A B : Cut2} {j j' : Nat}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) (hArs : A.rs = segRs)
    (hAlab : A.labels = gotLs) (hBrs : B.rs = segRs) (hal : B.aliases = segAl)
    (hbd : B.bounds = segBd) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call ExecuteRunVec2.entryLabel B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callL σ A B 16 S [] [] lim [] = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InRange c.fr.base frameSize a)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 888))
    {cc : Nat} {bo rest : List Region} {F : Option (Nat → Cell)}
    (hseg : InSeg c g cc (bo ++ rest) F st.data)
    (hgh : Ghosts c (gC σ [] [] (A.envAt k g st.data) st.data) cc)
    (hn : gC σ [] [] (A.envAt k g st.data) st.data 39 = BitVec.ofNat 64 c.nn)
    (hnlt : c.nn < 2 ^ 60) {og : SegOut}
    (hout : ∃ x, OutAt st1.data.dmem c.outF x og)
    (hheap : c.K.Heap st1.data.dmem c.outF (c.outF + 288#64) (c.outF + 560#64) og.1 og.2.1
      og.2.2 bo)
    (hP : ∀ st2 : MachineState,
      InSeg c (gC σ [] [] (A.envAt k g st.data) st2.data) cc rest F st2.data →
      P' (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually ρ.tr (fun st2 ↦ At2 k c.m0 frameSize c.Out (heap c j') B P'
      (gC σ [] [] (A.envAt k g st.data) st2.data) st2 ∨ ρ.Stp st2) st1 := by
  simp only [callL, Bool.and_eq_true] at hok
  obtain ⟨hok, hcv⟩ := hok
  set E := A.envAt k g st.data with hE
  have hA16 : A.rs.take 16 = segRs := by rw [hArs]; rfl
  have hB16 : B.rs.take 16 = segRs := by rw [hBrs]; rfl
  have h0 := region0 (segRs_take1 hA16) hA
  have hW : writesWithin S lim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hseg1 : InSeg c g cc (bo ++ rest) F st1.data :=
    hseg.frame he (d1 := st1.data) hk1 (hm.sameOutside_within hA.wf hW)
      (fun q h ↦ FrameW.of_frame (hlim q h)) (hm.df.trans hseg.df) fun _ _ ↦ rfl
  obtain ⟨h1, h2, hg1, hdf1, σ', bl, hmid⟩ := hseg1
  have hrsp1 : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp,
      show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, eval_ptr h0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = c.outF := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi,
      show (Sym.ptr 0 888 : Sym) = Sym.ptr 0 ((888 : Nat) : Int) from rfl, eval_ptr h0]
  have hxbo : ∀ b ∈ bo, b ∈ bo ++ rest ++ doneBlocks bl c.lo cc := fun b hb ↦
    List.mem_append_left _ (List.mem_append_left _ hb)
  have hPc : RtPre c.rt c.S σ' st1.data ∧ CallRule st1.data ∧
      (∃ x, OutAt st1.data.dmem (reg st1.data .rdi) x og) ∧
      c.K.Heap st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdi + 288#64)
        (reg st1.data .rdi + 560#64) og.1 og.2.1 og.2.2 bo ∧
      BlocksLive σ' st1.data.dmem bo ∧ ProverAsm.Statement.TranscriptTier.Disjoint bo ∧
      OutPlace σ' st1.data c.S bo := by
    have hpl := outPlace_frame he hmid.rt hrsp1 hmid.kept hrdi1 hxbo
    rw [hrdi1]
    refine ⟨he.ok.rtPre_call hmid.rt hrsp1 hmid.kept.toRel, .of (by rw [hrsp1]; exact he.base_al) hdf1, hout, hheap, fun b hb ↦
      ⟨(hmid.rt.live b).mpr (.inl (hxbo b hb)), (hmid.rt.handed b (hxbo b hb)).1,
        (hmid.rt.handed b (hxbo b hb)).2.1⟩,
      ⟨fun b hb ↦ hmid.xbDisj.1.1 b (List.mem_append_left _ hb),
        (List.pairwise_append.mp hmid.xbDisj.1.2).1⟩, hpl⟩
  have hpc' : Stop.Ok E k st1 (.call ExecuteRunVec2.entryLabel B.i) := hpc
  have hin : OutDropIn ρ c.K c.S σ' bo st1.data := by
    refine ⟨hρ.onStk he hrsp1, ?_, fun d q hq ↦ ?_, ?_⟩
    · rw [hrdi1]
      intro d q hq
      obtain ⟨i, hi, rfl⟩ := inRange_addr hq
      exact hρ.ok.stk d _ (hρ.stk _ (by rw [show c.outF = c.fb 888 from rfl, addr_add]; exact he.fb_scratchRet (by simp only [outBytes, frameSize] at *; omega)))
    · obtain ⟨r, hr, hin⟩ := he.kitRo q hq
      exact hρ.ro d q ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hin⟩
    · refine hρ.thaw he h2.le hmid.rt hmid.kept hmid.table hrsp1 fun q ⟨b, hb, hin⟩ ↦ ?_
      obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      exact ⟨hmid.xbFoot b (List.mem_append_left _ hb) i hi, .inl (hmid.rt.heapish (hxbo b hb) i hi)⟩
  refine At2.callSR (B := B) (P' := P') (H' := heap c j') hA hm hpc'
    (Pc := fun m ↦ (RtPre c.rt c.S σ' m ∧ CallRule m ∧ (∃ x, OutAt m.dmem (reg m .rdi) x og) ∧
      c.K.Heap m.dmem (reg m .rdi) (reg m .rdi + 288#64) (reg m .rdi + 560#64) og.1 og.2.1 og.2.2 bo ∧
      BlocksLive σ' m.dmem bo ∧ ProverAsm.Statement.TranscriptTier.Disjoint bo ∧ OutPlace σ' m c.S bo) ∧ OutDropIn ρ c.K c.S σ' bo m)
    (Qc := fun m m' ↦ ∃ σ'', RtPostRel c.rt c.S σ' σ'' (InRegions bo) (InRegions bo) m m' ∧ LiveSwap σ' σ'' bo [] ∧ m'.df = false ∧ HoleKept m m')
    (hdrop σ' og bo) ⟨hPc, hin⟩ rfl
    (σ := σ) (res := []) (resM := []) (p := 16) (lim := lim) (clim := []) (cp := [])
    (Rc := c.fr.rtFoot σ' st1.data (InRegions bo)) hok fun st2 ⟨σ'', hpost, hsw, hdf2, hhD⟩ ↦ ?_
  have hk12 : Kept st1.data.dmem st2.data.dmem := hρ.kept hmid.rt.at'.1 hpost fun q ⟨b, hb, hin⟩ ↦ ⟨b, (hmid.rt.live b).mpr (.inl (hxbo b hb)), hin⟩
  replace hpost := hpost.full hk12
  have hgg : gC σ [] [] E st2.data = gC σ [] [] E st.data := rfl
  refine ⟨seg_callEff he hA hArs hAlab hg1 h2 hxbo hmid.rt hrsp1 hmid.kept hk1 (fun q h ↦ h) hpost hk12,
    (fun x hx ↦ by cases hx), fresh2_none (by rw [hBrs]; decide), ?_, ?_, fun a h ↦ ?_, ?_⟩
  · rw [hal, hgg]
    exact seg_aliases hgh (segRs_get10 hB16 _) (segRs_get15 hB16 _) fun _ ↦ rfl
  · rw [hbd]
    intro q hq
    simp only [segBd, List.mem_singleton] at hq
    subst hq
    show ((gC σ [] [] E st2.data) 39).toNat < _
    rw [hgg, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnlt (by decide))]
    exact hnlt
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) hcv h)
    · exact .inr (.inl h)
  · exact hP st2 ⟨h1, h2, by rw [hgg]; exact hgh, hdf2, σ'', bl,
      hmid.release he h1 h2 hrsp1 (fun q h ↦ h) hpost hk12 hsw hhD⟩


/-- **`free` of one of the segment's blocks** `(p, n)` from a later cut `A`, the leaf writing only
the frame (`lim`), RDI the value `x`: the runtime takes it back; at `B` with the ghosts `gC σ`, the
segment's blocks `rest`, memory changed only in the leaf's writes, the block, the callees' stack and
the runtime's memory off `rest`. -/
theorem free_call (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {A B : Cut2} {j j' : Nat}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) (hArs : A.rs = segRs)
    (hAlab : A.labels = gotLs) (hBrs : B.rs = segRs) (hal : B.aliases = segAl)
    (hbd : B.bounds = segBd) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callL σ A B 16 S [] [] lim [] = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InRange c.fr.base frameSize a)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {x : Sym} (hrdi : S.reg .rdi = some x)
    {p : BitVec 64} {n : Nat} (hx : x.eval (A.envAt k g st.data) = p) (hp0 : p ≠ 0)
    {cc : Nat} {rest : List Region} {F : Option (Nat → Cell)}
    (hseg : InSeg c g cc ((p, n) :: rest) F st.data)
    (hgh : Ghosts c (gC σ [] [] (A.envAt k g st.data) st.data) cc)
    (hn : gC σ [] [] (A.envAt k g st.data) st.data 39 = BitVec.ofNat 64 c.nn)
    (hnlt : c.nn < 2 ^ 60)
    (hP : ∀ st2 : MachineState,
      InSeg c (gC σ [] [] (A.envAt k g st.data) st2.data) cc rest F st2.data →
      SameOutside st.data.dmem st2.data.dmem (fun q ↦ InLim (A.envAt k g st.data) lim q ∨
        InRange p n q ∨ (rspOf st1.data = c.fr.base ∧ scratch st1.data c.S q) ∨
        (c.fr.Heapish q ∧ ¬InRegions rest q)) →
      P' (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually ρ.tr (fun st2 ↦ At2 k c.m0 frameSize c.Out (heap c j') B P'
      (gC σ [] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callL, Bool.and_eq_true] at hok
  obtain ⟨hok, hcv⟩ := hok
  set E := A.envAt k g st.data with hE
  have hA16 : A.rs.take 16 = segRs := by rw [hArs]; rfl
  have hB16 : B.rs.take 16 = segRs := by rw [hBrs]; rfl
  have h0 := region0 (segRs_take1 hA16) hA
  have hW : writesWithin S lim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hW
  have hseg1 : InSeg c g cc ([(p, n)] ++ rest) F st1.data :=
    hseg.frame he (d1 := st1.data) hk1 (hm.sameOutside_within hA.wf hW)
      (fun q h ↦ FrameW.of_frame (hlim q h)) (hm.df.trans hseg.df) fun _ _ ↦ rfl
  obtain ⟨h1, h2, hg1, hdf1, σ', bl, hmid⟩ := hseg1
  have hrsp1 : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp,
      show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, eval_ptr h0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = p := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi, hx]
  have hb : (p, n) ∈ [(p, n)] ++ rest ++ doneBlocks bl c.lo cc :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))
  have hPc : RtPre c.rt c.S σ' st1.data ∧ (reg st1.data .rdi, n) ∈ σ'.live ∧ (∀ i < n, ¬ scratchRet st1.data c.S (reg st1.data .rdi + BitVec.ofNat 64 i)) ∧
      CallRule st1.data ∧ ∀ q, InRange (reg st1.data .rdi) n q → ¬ ρ.Frozen st1.data.dmem q := by
    rw [hrdi1]
    exact ⟨he.ok.rtPre_call hmid.rt hrsp1 hmid.kept.toRel, (hmid.rt.live _).mpr (.inl hb),
      fun i hi h ↦ ((hmid.rt.handed _ hb).2.2 i hi).2.2 (he.ok.scratch_sub hrsp1 h), .of (by rw [hrsp1]; exact he.base_al) hdf1,
      fun q hq ↦ hρ.unfrozen he h2.le hmid (List.mem_append_left _ (List.mem_singleton_self _)) hq⟩
  have hpc' : Stop.Ok E k st1 (.call "free" B.i) := hpc
  refine At2.callR (B := B) (P' := P') (H' := heap c j') hA hm hpc' (hρ.free σ' n) ⟨hPc, hρ.onStk he hrsp1⟩ rfl
    (σ := σ) (res := []) (resM := []) (p := 16) (lim := lim) (clim := []) (cp := [])
    (Rc := c.fr.rtFoot σ' st1.data (InRange p n)) hok fun st2 ⟨⟨σ'', hpost⟩, hdf2⟩ ↦ ?_
  rw [hrdi1] at hpost
  have hhF : HoleKept st1.data st2.data := hpost.2
  obtain ⟨-, hpost, hlive⟩ : p ≠ 0 ∧ RtPostRel c.rt c.S σ' σ'' (InRange p n) (InRange p n) st1.data st2.data ∧
      σ''.live = σ'.live.erase (p, n) := hpost.1.resolve_left fun h ↦ hp0 h.1
  have hk12 : Kept st1.data.dmem st2.data.dmem := hρ.kept hmid.rt.at'.1 hpost fun q hq ↦ ⟨_, (hmid.rt.live _).mpr (.inl hb), hq⟩
  replace hpost := hpost.full hk12
  have hpos : 0 < n := hmid.xbDisj.2 _ (List.mem_append_left _ (List.mem_singleton_self _))
  have hsw := liveSwap_erase hpos hmid.rt.at'.2.1.2.1 hlive
  have hG : ∀ q, InRange p n q → InRegions [(p, n)] q := fun q h ↦ ⟨_, List.mem_singleton_self _, h⟩
  have hgg : gC σ [] [] E st2.data = gC σ [] [] E st.data := rfl
  refine ⟨seg_callEff he hA hArs hAlab hg1 h2 (bo := [(p, n)]) (fun b hb' ↦ by
      rw [List.mem_singleton.mp hb']; exact hb) hmid.rt hrsp1 hmid.kept hk1 hG hpost hk12,
    (fun x hx ↦ by cases hx), fresh2_none (by rw [hBrs]; decide), ?_, ?_, fun a h ↦ ?_, ?_⟩
  · rw [hal, hgg]
    exact seg_aliases hgh (segRs_get10 hB16 _) (segRs_get15 hB16 _) fun _ ↦ rfl
  · rw [hbd]
    intro q hq
    simp only [segBd, List.mem_singleton] at hq
    subst hq
    show ((gC σ [] [] E st2.data) 39).toNat < _
    rw [hgg, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnlt (by decide))]
    exact hnlt
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) hcv h)
    · exact .inr (.inl h)
  · refine hP st2 ⟨h1, h2, by rw [hgg]; exact hgh, hdf2, σ'', bl,
      hmid.release he h1 h2 hrsp1 hG hpost hk12 hsw hhF⟩ fun q hq ↦ ?_
    -- a byte of `rest` is mapped and not the runtime's at `st1`
    have hrest : ∀ b ∈ rest, ∀ i < b.2, (st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome ∧
        ¬σ'.own (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦ by
      have hb' : b ∈ [(p, n)] ++ rest ++ doneBlocks bl c.lo cc :=
        List.mem_append_left _ (List.mem_append_right _ hb)
      exact ⟨(hmid.rt.handed b hb').1 i hi, ((hmid.rt.handed b hb').2.2 i hi).2.1⟩
    refine (hpost.2.2.2.1 q fun h ↦ ?_).trans (hs1 q fun h ↦ hq (.inl h))
    rcases h with ho | hsc | hg | hn
    · refine hq (.inr (.inr (.inr ⟨hmid.rt.own q ho, fun ⟨b, hb, hin⟩ ↦ ?_⟩)))
      obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      exact (hrest b hb i hi).2 ho
    · exact hq (.inr (.inr (.inl ⟨hrsp1, hsc⟩)))
    · exact hq (.inr (.inl hg))
    · refine hq (.inr (.inr (.inr ⟨.inr (unm_of_kept hmid.kept hn), fun ⟨b, hb, hin⟩ ↦ ?_⟩)))
      obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      have := (hrest b hb i hi).1
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
