module

public import ProverX64V3Clmul.Shim.StartK.PNewFrame
import ProverX64V3Clmul.Shim.ProgramNew.Kit
import ProverAsm.Heavy

/-!
# `start`'s phase H: `Program::new`'s precondition and the `Program` it builds

- `programNew_pre`: `Program::new`'s whole precondition at its call (693), from `start`'s facts and
  what the entry gives (`SHyp.tail`).
- The helpers the walks past the checks use (frame words, kept blocks and areas).
- `programAt_new`: the `Program` `Program::new` built (`ProgramOk`) from its post.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverAsm.Model.Execute (Op RHint)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open ProverAsm.Model.Shim (Leads start fail programNew)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Statement.Commit.X64 (OffStack RegionsApart)
open ProverAsm.Statement.TranscriptTier (InRegions)

set_option linter.unusedSectionVars false

set_option Elab.async false

@[expose] public section

/-! ## `Program::new`'s precondition at its call -/

/-- The read-only tables `Program::new`'s callees read are nonempty. -/
theorem rodata_pos : ((Bus.clmulRodata ++ Keccak.keccakFTables).all fun t ↦ decide (0 < t.2.length)) = true := by
  decide +kernel

/-- `Program::new`'s jump tables and its drop's are nonempty. -/
theorem jumpTables_pos : ((ProgramNew.jumpTables ++ [ProgramNew.compiledDropJt]).all fun t ↦
    decide (0 < 4 * t.2.length)) = true := by
  decide +kernel

section
variable [Host] {c : SC}

/-- `TABLES` with more blocks live. -/
theorem GPowTablesMem.mono [Kraken.Labels] {L L' : BitVec 64 × Nat → Prop} {d : DataMem}
    (h : Build.X64.GPowTablesMem L d) (hL : ∀ b, L b → L' b) : Build.X64.GPowTablesMem L' d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, h4.imp id fun ⟨hw, hk⟩ ↦ ⟨hw, fun k hk' ↦ ?_⟩⟩
  obtain ⟨buf, cap, a, b, e, f, g, i⟩ := hk k hk'
  exact ⟨buf, cap, a, b, e, f, hL _ g, i⟩

/-- A statics' region: not wrapping around, apart from the GOT slots. -/
theorem static_nw (h : SHyp c) {r : BitVec 64 × Nat} (hr : r ∈ staticsIn c.m0.dmem) :
    NoWrap r.1 r.2 ∧ GotApart r.1 r.2 :=
  let ⟨hnw, hg, _⟩ := h.statics.2.2.1 r hr; ⟨hnw, hg⟩

/-- **A statics' region at a call** (RSP the frame's base): off the call's stack. -/
theorem static_offStack (h : SHyp c) {m : MachineData} (hrsp : rspOf m = c.base)
    {r : BitVec 64 × Nat} (hr : r ∈ staticsIn c.m0.dmem) (hpos : 0 < r.2) :
    OffStack m c.S r.1 r.2 := by
  have hnw := (static_nw h hr).1
  have := h.rsp
  have hbt := SC.base_toNat h
  have hlo : (rspOf m - BitVec.ofNat 64 c.S).toNat = c.base.toNat - c.S := by
    rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hl := low_toNat h
  refine ⟨hnw, apart_symm (apart_of_bytes (by unfold NoWrap; omega) hnw (by omega) hpos
    fun i hi hin ↦ ?_)⟩
  refine (static_byte h hr hi).2.2.1 ((stack_scratch h).mp ?_)
  rw [inRange_iff (by omega), hlo] at hin
  rw [inRange_iff (by omega), BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **A statics' byte is in none of a call's objects**: ranges of the frame or fresh blocks. -/
theorem static_not_objs (h : SHyp c) {r : BitVec 64 × Nat} (hr : r ∈ staticsIn c.m0.dmem)
    {objs : List (BitVec 64 × Nat)}
    (hobj : ∀ o ∈ objs, ∀ p, InRange o.1 o.2 p → InRange c.base (fsz + 8) p ∨ c.rc.Fresh p) :
    ∀ p, InRange r.1 r.2 p → ¬ InRegions objs p := by
  intro p hp ⟨o, ho, hin⟩
  obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (static_nw h hr).1 hp
  obtain ⟨-, hf, hs, -, -⟩ := static_byte h hr hi
  rcases hobj o ho _ hin with hx | hx
  · exact hs (frame_scratch h hx)
  · exact hf hx

/-- A range of the frame from offset `o` lies in the frame. -/
theorem inFrame_ofs (h : SHyp c) {o n : Nat} (hon : o + n ≤ fsz + 8) {p : BitVec 64}
    (hp : InRange (c.base + BitVec.ofNat 64 o) n p) : InRange c.base (fsz + 8) p := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hlt := (c.base + BitVec.ofNat 64 o).isLt
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [inRange_iff (by omega)] at hp
    omega
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hp
  rw [inRange_iff (by omega)]
  omega

/-- A byte of the frame is not fresh. -/
theorem frame_not_fresh (h : SHyp c) {p : BitVec 64} (hp : InRange c.base (fsz + 8) p) :
    ¬ c.rc.Fresh p := by
  have := h.rsp
  have hbt := SC.base_toNat h
  obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (by unfold NoWrap; omega) hp
  exact (held_frame h hi).not_fresh

/-- A live block of fresh bytes is apart from `n` bytes none of which is fresh. -/
theorem fresh_apart {σ : RtState} {d : DataMem} (hn : RtNow c.rc σ d) {b : HeapBlock}
    (hb : b ∈ σ.live) (hf : ProverX64V3Clmul.Shim.FreshB c.rc b) {a : BitVec 64} {n : Nat}
    (hnw : NoWrap a n) (hn0 : 0 < n) (hnf : ∀ i < n, ¬ c.rc.Fresh (a + BitVec.ofNat 64 i)) :
    Apart b.1 b.2 a n := by
  obtain ⟨-, hnwb, -, -, hpos, -⟩ := hn.2.1.2.2 b hb
  refine apart_of_bytes hnwb hnw hpos hn0 fun i hi hin ↦ ?_
  obtain ⟨j, hj, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hnwb hin
  exact hnf i hi (he ▸ hf j hj)

/-- **The live blocks at a call** (RSP the frame's base) are off its stack: those live at the
entry by `TailPre`'s `StackOffLive`, the others fresh. -/
theorem stackOffLive_call (h : SHyp c)
    (hB0 : StackOffLive c.σ₀ (rspOf c.m0 - BitVec.ofNat 64 (c.S + fsz)) (c.S + fsz + 8))
    {σ : RtState} {d : MachineData} (hn : RtNow c.rc σ d.dmem) {T : List HeapBlock} (hlf : LiveFrom c T σ)
    (hrsp : rspOf d = c.base) :
    StackOffLive σ (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8) := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hl := low_toNat h
  rw [hrsp]
  intro b hb
  rcases hlf.2 b hb with hb0 | ⟨hf, -⟩
  · have := hB0 b hb0
    unfold Apart at this ⊢
    rw [← low_eq h, hl] at this
    rw [hl]
    omega
  · exact fresh_apart hn hb hf (by unfold NoWrap; omega) (by omega) fun i hi ↦
      stack_not_fresh h (inRange_mono (by
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), hl]
        omega) (Nat.le_refl _))

/-- A list of distinct live blocks is pairwise apart. -/
theorem live_pairwise {σ : RtState} {d : DataMem} (hn : RtNow c.rc σ d) {bl : List HeapBlock}
    (hnd : bl.Nodup) (hl : ∀ b ∈ bl, b ∈ σ.live) : bl.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
  hnd.pairwise_of_forall_ne fun a ha b hb hne ↦
    @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hn.2.1.2.1 _ (hl a ha) _ (hl b hb) hne

/-- **`Program::new`'s precondition** at its call (RSP the frame's base): RDI the slot at
`608(%rsp)`, RSI the compiled program's 128 bytes `cbs` at `480(%rsp)`, holding `prog` and `hints`
through the restriction to their blocks `cbl` (`start`'s), fewer than `2 ^ 56` instructions; the
statics from `StartPreK`'s `StartStatics` and `TailPre`. -/
theorem programNew_pre (h : SHyp c)
    {σ : RtState} {d : MachineData} (hn : RtNow c.rc σ d.dmem) {T : List HeapBlock} (hlf : LiveFrom c T σ)
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) (hrsp : rspOf d = c.base) (hdf : d.df = false)
    (hag : StKept c (staticsIn c.m0.dmem) d.dmem) {cbl : List HeapBlock}
    (hcbl : TodoOk c.rc σ cbl d.dmem d.dmem) (hrdi : reg d .rdi = c.base + BitVec.ofNat 64 616)
    (hrsi : reg d .rsi = c.base + BitVec.ofNat 64 488) {cbs : List UInt8} {prog : List Op}
    {hints : List (Nat × List RHint)} (hlen : cbs.length = 128)
    (hbytes : BytesAt d.dmem (c.base + BitVec.ofNat 64 488) cbs)
    (hcb : cbl = Repr.compiledBlocks cbs (Repr.restrict d.dmem cbl))
    (hca : Repr.CompiledAt (Repr.restrict d.dmem cbl) cbs prog hints) (hplen : prog.length < 2 ^ 56)
    (hht : HintsTableOk d.dmem (c.base + BitVec.ofNat 64 488 + 72#64)) :
    ProgramNew.ProgramNewPre c.rt c.S σ cbs prog hints cbl d := by
  obtain ⟨hD, hB0, hC, hF, hVt, -, ⟨hEm, hEw, hEs⟩, hEo, hET⟩ := h.tail
  have := h.rsp
  have hbt := SC.base_toNat h
  have hf : fsz = 976 := rfl
  have hcont : StaticsContent c.σ₀ d.dmem := h.statics.2.1 d.dmem hag.1
  have hstat : ∀ r ∈ staticsIn c.m0.dmem, Mapped d.dmem r.1 r.2 := fun r hr i hi ↦
    hk.getRt ((h.statics.2.2.2 r hr).2 i hi) ((h.statics.2.2.2 r hr).1 i hi)
  -- The call's objects: two ranges of the frame, then the compiled program's blocks.
  have hobj : ∀ o ∈ [(c.base + BitVec.ofNat 64 616, 216), (c.base + BitVec.ofNat 64 488, 128)] ++ cbl,
      ∀ p, InRange o.1 o.2 p → InRange c.base (fsz + 8) p ∨ c.rc.Fresh p := by
    intro o ho p hp
    rcases List.mem_append.mp ho with ho | ho
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl
      · exact .inl (inFrame_ofs h (o := 616) (by omega) hp)
      · exact .inl (inFrame_ofs h (o := 488) (by omega) hp)
    · obtain ⟨hl, hfr, -, -⟩ := hcbl.2 o ho
      obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (hn.2.1.2.2 o hl).2.1 hp
      exact .inr (hfr i hi)
  have hTr : ProgramNew.tablesRegion ∈ staticsIn c.m0.dmem := List.mem_append_left _ tablesRegion_mem
  have hTnw := static_nw h hTr
  -- A static region's bytes are none of the runtime's at `σ`.
  have hnown : ∀ r ∈ staticsIn c.m0.dmem, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ho ↦ (static_byte h hr hi).2.1 (hn.2.2.2 _ ho)
  have hstatic : ∀ r ∈ staticRegions, r ∈ staticsIn c.m0.dmem := fun r hr ↦ List.mem_append_left _ hr
  have hro : ∀ r ∈ startRo, r ∈ staticsIn c.m0.dmem := fun r hr ↦
    hstatic r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have htabs : ∀ ts, (ts = Bus.clmulRodata ∨ ts = Keccak.keccakFTables) →
      ∀ r ∈ tableRegions ts, r ∈ staticsIn c.m0.dmem := by
    rintro ts (rfl | rfl) r hr
    · exact hstatic r (List.mem_append_left _ (List.mem_append_right _ hr))
    · exact hstatic r (List.mem_append_right _ hr)
  have hpos : ∀ ts, (ts = Bus.clmulRodata ∨ ts = Keccak.keccakFTables) → ∀ t ∈ ts, 0 < t.2.length := by
    rintro ts hts t ht
    refine of_decide_eq_true (List.all_eq_true.mp rodata_pos t ?_)
    rcases hts with rfl | rfl
    · exact List.mem_append_left _ ht
    · exact List.mem_append_right _ ht
  have hFsym : ∀ rs, (∀ p, InRegions rs p → InRegions (tableRegions Bus.clmulRodata ++
      tableRegions Keccak.keccakFTables ++
      (ProgramNew.jumpTables ++ [ProgramNew.compiledDropJt]).map fun t ↦
        ((Kraken.label! t.1).toBitVec, 4 * t.2.length)) p) →
      RegionsApart rs [ProgramNew.tablesRegion] := fun rs hsub p hp hT ↦ hF p hT (hsub p hp)
  have hrsp16 : (rspOf d).toNat % 16 = 8 := by rw [hrsp, hbt]; omega
  -- `TABLES`' buffers: the entry's, live there.
  have hgpb : Build.X64.gPowBlocks d.dmem = Build.X64.gPowBlocks c.m0.dmem :=
    gPowBlocks_congr fun i hi ↦ hag.1 _ hTr i hi
  -- The jump tables of `Program::new` and of the compiled program's drop.
  have hjro : ∀ t ∈ ProgramNew.jumpTables ++ [ProgramNew.compiledDropJt],
      (((Kraken.label! t.1).toBitVec, 4 * t.2.length) : BitVec 64 × Nat) ∈ startRo := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (f := fun t ↦ ((Kraken.label! t.1).toBitVec, 4 * t.2.length)) ht))
    · obtain rfl := List.mem_singleton.mp ht
      exact List.mem_append_left _ (List.mem_append_left _
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have hjt : ∀ t ∈ ProgramNew.jumpTables ++ [ProgramNew.compiledDropJt],
      ProgramNew.JumpTableOk σ d c.S (ProgramNew.tablesRegion ::
        ([(c.base + BitVec.ofNat 64 616, 216), (c.base + BitVec.ofNat 64 488, 128)] ++ cbl)) t := by
    intro t ht
    have hrj := hro _ (hjro t ht)
    have hjpos : 0 < 4 * t.2.length := of_decide_eq_true (List.all_eq_true.mp jumpTables_pos t ht)
    have hent : RelJtAt d.dmem t.1 t.2 := by
      rcases List.mem_append.mp ht with ht | ht
      · exact hcont.2.2.2.2.2.2.2.2.2.1 t ht
      · obtain rfl := List.mem_singleton.mp ht
        exact hcont.2.2.2.2.2.2.2.1
    refine ⟨static_offStack h hrsp hrj hjpos, hstat _ hrj, fun p ⟨r, hr, hin⟩ hin' ↦ ?_,
      fun i hi ↦ hnown _ hrj i hi, hent.2.2⟩
    simp only [List.mem_singleton] at hr
    subst hr
    rcases hin' with ⟨q, hq, hinq⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hF p ⟨_, List.mem_singleton_self _, hinq⟩
        ⟨_, List.mem_append_right _ (List.mem_map_of_mem ht), hin⟩
    · exact static_not_objs h hrj hobj p hin ⟨q, hq, hinq⟩
  unfold ProgramNew.ProgramNewPre
  dsimp only
  rw [hrdi, hrsi]
  refine ⟨rtpre_of h hn hk hrsp, hdf, hrsp16, stackOffLive_call h hB0 hn hlf hrsp, hlen, hbytes,
    hcb, hca, hcbl.1, fun b hb ↦ (hcbl.2 b hb).1, ?_, ?_, gotApart_frame h (o := 616) (by omega)
    (by omega), gotApart_frame h (o := 488) (by omega) (by omega), ?_, ?_, ?_, ?_, ?_, hplen, ?_⟩
  · -- `CallerObjs`.
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact callerObjs_frame h hn hk hrsp (fun q hq ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨616, 216, rfl, by omega, by omega, by omega⟩
        · exact ⟨488, 128, rfl, by omega, by omega, by omega⟩) q hq
    · obtain ⟨hl, hfr, -, -⟩ := hcbl.2 q hq
      obtain ⟨hm, hnw, -⟩ := hn.2.1.2.2 q hl
      exact ⟨hm, hnw, fun i hi ↦ ⟨hn.2.1.1 q hl i hi, fun hs ↦ scratchRet_not_fresh h hrsp hs (hfr i hi)⟩⟩
  · -- `Disjoint`.
    have hnwF : ∀ o n, 0 < n → o + n ≤ fsz + 8 → NoWrap (c.base + BitVec.ofNat 64 o) n :=
      fun o n hn0 hon ↦ by
        unfold NoWrap
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
    refine ⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨?_, live_pairwise hn hcbl.1 fun b hb ↦ (hcbl.2 b hb).1,
      fun a ha b hb ↦ ?_⟩⟩
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl
        · exact hnwF 616 216 (by omega) (by omega)
        · exact hnwF 488 128 (by omega) (by omega)
      · exact (hn.2.1.2.2 r (hcbl.2 r hr).1).2.1
    · refine List.pairwise_pair.mpr ?_
      unfold Apart
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · have hfr := (hcbl.2 b hb).2.1
      have hpos' := (hcbl.2 b hb).2.2.2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      have hsym : ∀ o n, 0 < n → o + n ≤ fsz + 8 → Apart (c.base + BitVec.ofNat 64 o) n b.1 b.2 :=
        fun o n hn0 hon ↦ apart_symm (fresh_apart hn (hcbl.2 b hb).1 hfr (hnwF o n hn0 hon) hn0
          fun i hi ↦ by
            rw [ProverAsm.Model.End.Repr.addr_add]
            exact (held_frame h (by omega)).not_fresh)
      rcases ha with rfl | rfl
      · exact hsym 616 216 (by omega) (by omega)
      · exact hsym 488 128 (by omega) (by omega)
  · -- `TablesOk`.
    have hvt : (ProverAsm.Runtime.addrOf Build.X64.gPowInitVtableLabel + 32#64, 8) ∈ staticsIn c.m0.dmem :=
      hstatic _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
    refine ⟨⟨fun i hi ↦ hnown _ hTr i hi, GPowTablesMem.mono hcont.1.2 fun b hb ↦ hlf.1 b hb⟩,
      static_offStack h hrsp hTr (by show 0 < 56; decide), hTnw.2, fun p ⟨r, hr, hin⟩ ↦ ?_,
      fun b hb ↦ ?_, hcont.2.1, static_offStack h hrsp hvt (by show 0 < 8; decide),
      fun i hi ↦ hnown _ hvt i hi, hVt, fun p ⟨r, hr, hin⟩ ↦ ?_,
      ⟨fun i hi ↦ hk.getRt (hEo i hi) (hEm i hi), hEw, fun i hi hs ↦ hEs i hi (scratchRet_stack h hrsp hs)⟩,
      fun i hi ho ↦ Ctx.not_fresh (hEm i hi) (hEo i hi) (hn.2.2.2 _ ho), hET, fun p ⟨r, hr, hin⟩ ⟨o, ho, hin'⟩ ↦ ?_⟩
    · simp only [List.mem_singleton] at hr
      subst hr
      exact static_not_objs h hTr hobj p hin
    · rcases hlf.2 b hb with hb0 | ⟨hfr, -⟩
      · exact hC b hb0
      · exact fresh_apart hn hb hfr hTnw.1 (by show 0 < 56; decide) fun i hi ↦
          (static_byte h hTr hi).2.1
    · simp only [List.mem_singleton] at hr
      subst hr
      exact static_not_objs h hvt hobj p hin
    · -- `__errno_location`'s GOT slot: off the entry's stack, not fresh.
      simp only [List.mem_singleton] at hr
      subst hr
      obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hEw hin
      rcases hobj o ho _ hin' with hx | hx
      · exact hEs i hi (frame_scratch h hx)
      · exact Ctx.not_fresh (hEm i hi) (hEo i hi) hx
  · -- `cbl`'s blocks are fresh, `TABLES`' buffers static: none of them.
    intro b hb hg
    rw [hgpb] at hg
    obtain ⟨-, hfr, -, hpos⟩ := hcbl.2 b hb
    exact (static_byte h (List.mem_append_right _ hg) hpos).2.1 (hfr 0 hpos)
  · -- `TABLES`' buffers are live at the entry, off its stack, the slot among it.
    intro b hg
    have hB := hB0 b (ProgramNew.gPowBlocks_live hcont.1 hg)
    have hl := low_toNat h
    unfold Apart at hB ⊢
    rw [← low_eq h, hl] at hB
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · -- `ConstsOk`.
    intro ts hts
    have hts' : ts = Bus.clmulRodata ∨ ts = Keccak.keccakFTables := by
      simpa only [List.mem_cons, List.mem_nil_iff, or_false] using hts
    have hdata : ∀ t ∈ ts, TableDataAt d.dmem t := hcont.2.2.1 ts hts
    have hreg : ∀ t ∈ ts, ((Kraken.label! t.1).toBitVec, t.2.length) ∈ staticsIn c.m0.dmem :=
      fun t ht ↦ htabs ts hts' _ (List.mem_map_of_mem ht)
    refine ⟨fun t ht ↦ ⟨hdata t ht, hstat _ (hreg t ht), (static_offStack h hrsp (hreg t ht)
      (hpos ts hts' t ht)).1, (static_offStack h hrsp (hreg t ht) (hpos ts hts' t ht)).2⟩,
      fun p ⟨r, hr, hin⟩ hin' ↦ ?_, fun t ht i hi ↦ hnown _ (hreg t ht) i hi⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    rcases hin' with ⟨q, hq, hinq⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · refine hFsym (tableRegions ts) (fun p' ⟨r', hr', hin''⟩ ↦ ⟨r', ?_, hin''⟩) p
        ⟨_, List.mem_map_of_mem ht, hin⟩ ⟨_, List.mem_singleton_self _, hinq⟩
      rcases hts' with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ hr')
      · exact List.mem_append_left _ (List.mem_append_right _ hr')
    · exact static_not_objs h (hreg t ht) hobj p hin ⟨q, hq, hinq⟩
  · exact fun t ht ↦ hjt t (List.mem_append_left _ ht)
  · -- `DropJtOk`.
    exact ⟨⟨hjt _ (List.mem_append_right _ (List.mem_singleton_self _)),
      (h.statics.2.2.1 _ (hro _ (hjro _ (List.mem_append_right _ (List.mem_singleton_self _))))).2.1⟩, hht⟩

end

/-! ## Helpers for the walks past the checks -/

section
variable [Host] {c : SC}

theorem cmpEq_true [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.cmp .eq .W64 a b).eval env = true) : a.eval env = b.eval env := by
  simpa [SBool.eval, CmpOp.apply] using h

theorem cmpEq_false [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.cmp .eq .W64 a b).eval env = false) : a.eval env ≠ b.eval env := by
  simpa [SBool.eval, CmpOp.apply] using h

omit [Host] in
/-- A word below `2^64` read as the niche `N = 2^64 - 1`, the literal kept a variable so that nothing evaluates it. -/
theorem niche_of_eq {x N : Nat} (hx : x < 2 ^ 64) (hN : N = 2 ^ 64 - 1)
    (h : BitVec.ofNat 64 x = BitVec.ofNat 64 N) : x = 2 ^ 64 - 1 := by
  have hN' : N < 2 ^ 64 := by
    rw [hN]
    exact Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hN'] at h'
  exact h'.trans hN

omit [Host] in
/-- A word not read as the niche `N = 2^64 - 1` is not it. -/
theorem niche_ne {x N : Nat} (hN : N = 2 ^ 64 - 1)
    (h : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 N) : x ≠ 2 ^ 64 - 1 := fun he ↦ h (by rw [he, ← hN])

omit [Host] in
/-- Field `k` is field `0` of the value `8 k` bytes on. -/
theorem field_shift (d : DataMem) (a : BitVec 64) (k : Nat) :
    fieldOf d (a + BitVec.ofNat 64 (8 * k)) 0 = fieldOf d a k := by
  unfold fieldOf
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Host] in
/-- A word whose four bytes are a value's. -/
theorem word4_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) :
    wordOf d a 4 = x.toNat % 2 ^ 32 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, h0, h1, h2, h3, Option.getD_some]
  simp only [byteOf, UInt8.toNat_ofNat']
  omega

/-- **A frame word of a cut** (`⟨0, slot X, n, v⟩`): its bytes `v`'s. -/
theorem frame_bytes {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 fsz c.Out H A P g s (rtRel c.σ₀.own)) {X n : Nat}
    {v : Sym} (hw : (⟨0, slot X, n, v⟩ : Write) ∈ A.words) :
    ∀ i < n, s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot X + i)) =
      some (byteOf (v.eval (A.envAt c.k g s.data)) i) := by
  have hb : (A.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 hA0 hA.fixed s.data _)
  intro i hi
  have := hA.m.known _ hw i hi
  rw [hb] at this
  exact this

/-- A frame word of a cut holding ghost `j` (`slotW X (.var j)`), read from field `k`. -/
theorem slot_field {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {X k : Nat} {v : Sym} (hw : slotW (X + 8 * k) v ∈ A.words) :
    fieldOf s.data.dmem (c.base + BitVec.ofNat 64 (slot X)) k =
      (v.eval (A.envAt c.k g s.data)).toNat := by
  unfold fieldOf
  rw [Repr.addr_add, show slot X + 8 * k = slot (X + 8 * k) by unfold slot; omega]
  exact word_bytes fun i hi ↦ by rw [Repr.addr_add]; exact frame_bytes hA0 hA hw i hi

/-- A frame byte is in none of a leaf's writes that miss it: frame ranges missing it, or `res`'. -/
theorem frame_not_in1 (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    {i : Nat} (hi : i < fsz + 8)
    (hl : ∀ q ∈ lim, (q.1 = 1 ∧ q.2.2 ≤ 296) ∨ (q.1 = 0 ∧ (q.2.2 ≤ i ∨ i < q.2.1))) :
    ¬ InLim (A.env g d ret) lim (c.base + BitVec.ofNat 64 i) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  rcases hl q hq with ⟨hq1, hq2⟩ | ⟨hq0, hqi⟩
  · rw [hq1, base1 (rs_get hrs (by decide)) hfx, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hnw := nw_res h
    have hin : InRange c.res 296 (c.base + BitVec.ofNat 64 i) := by
      rw [inRange_iff hnw]
      omega
    obtain ⟨j, hj, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hnw hin
    exact ((h.objs (c.res, 296) (by simp [SC.res])).2.2 j hj).2 (he ▸ frame_scratch0 h hi)
  · exact frame_not_in h hrs hfx hi (lim := [q]) (by simp [hq0, hqi]) ⟨q, by simp, b, sz, hb, h1, h2⟩

/-- A byte of a range of the frame from `o` is in the call's frame writes `[(0, lo, hi)]`. -/
theorem inLim_frame (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lo hi o n : Nat} (h1 : lo ≤ o)
    (h2 : o + n ≤ hi) (h3 : hi ≤ fsz + 8) {p : BitVec 64} (hp : InRange (c.base + BitVec.ofNat 64 o) n p) :
    InLim (A.env g d ret) [(0, lo, hi)] p := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hlt := (c.base + BitVec.ofNat 64 o).isLt
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [inRange_iff (by omega)] at hp
    omega
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hp
  exact ⟨(0, lo, hi), List.mem_singleton_self _, c.base, fsz + 8,
    base0 (rs_get hrs (by decide)) hfx d ret, by simp only; omega, by simp only; omega⟩

/-- **A live block of fresh bytes kept by a call** (RSP the frame's base) writing `W`, none of
its bytes in `W`. -/
theorem block_kept (h : SHyp c) {σ σ' : RtState} {W Gr : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hn : RtNow c.rc σ d1.dmem) (hrsp : rspOf d1 = c.base) (hpost : RtPostGive c.rt c.S σ σ' W Gr d1 d2)
    {b : HeapBlock} (hl : b ∈ σ.live) (hf : ProverX64V3Clmul.Shim.FreshB c.rc b)
    (hW : ∀ i < b.2, ¬ W (b.1 + BitVec.ofNat 64 i)) :
    ∀ i < b.2, d2.dmem.get? (b.1 + BitVec.ofNat 64 i) = d1.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
  intro i hi
  refine hpost.2.2.2.1 _ fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact hn.2.1.1 b hl i hi hx
  · unfold scratch at hx
    rw [hrsp] at hx
    exact below_not_fresh h hx (hf i hi)
  · exact hW i hi hx
  · have := (hn.2.1.2.2 b hl).1 i hi
    rw [Option.isNone_iff_eq_none.mp hx] at this
    cases this

/-- **The input's areas kept** by a call (RSP the frame's base) writing frame bytes, the statics
memory and fresh bytes. -/
theorem areas_kept (h : SHyp c) {σ σ' : RtState} {W Gr : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hn : RtNow c.rc σ d1.dmem) (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base)
    (hpost : RtPostGive c.rt c.S σ σ' W Gr d1 d2)
    (hW : ∀ a, W a → InRange c.base (fsz + 8) a ∨ c.SM a ∨ c.rc.Fresh a)
    (hR : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d1.dmem.get? p = c.m0.dmem.get? p) :
    ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d2.dmem.get? p = c.m0.dmem.get? p := by
  intro p hp hm0
  rw [← hR p hp hm0]
  refine hpost.2.2.2.1 p fun hx ↦ ?_
  obtain ⟨ho, hsc, -, -⟩ := h.areas p hp
  rcases hx with hx | hx | hx | hx
  · exact Ctx.not_fresh hm0 ho (hn.2.2.2 _ hx)
  · unfold scratch at hx
    rw [hrsp] at hx
    exact hsc ((stack_scratch h).mp (below_stack h hx))
  · rcases hW p hx with hx | hx | hx
    · exact hsc (frame_scratch h hx)
    · exact (h.sm p hx).2.2.2.2.1 hp
    · exact Ctx.not_fresh hm0 ho hx
  · have := hk.getRt ho hm0
    rw [Option.isNone_iff_eq_none.mp hx] at this
    cases this

end

/-! ## A `Program` built by `Program::new` -/

section
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At)

theorem bsWord_take {bs cbs : List UInt8} {N : Nat} (h : bs.take N = cbs.take N) {o n : Nat}
    (hon : o + n ≤ N) : Repr.bsWord bs o n = Repr.bsWord cbs o n := by
  unfold Repr.bsWord
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  have e := congrArg (·[o + i]?) h
  simp only [List.getElem?_take, show o + i < N by omega, ↓reduceIte] at e
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, e]

/-- A compiled program's facts read from the bytes' first `124`. -/
theorem CompiledAt.of_take {d : DataMem} {bs cbs : List UInt8} {prog : List Op}
    {hints : List (Nat × List RHint)} (h : Repr.CompiledAt d cbs prog hints)
    (ht : bs.take 124 = cbs.take 124) : Repr.CompiledAt d bs prog hints := by
  have e : ∀ o, o + 8 ≤ 124 → Repr.bsWord bs o 8 = Repr.bsWord cbs o 8 :=
    fun o ho ↦ bsWord_take ht ho
  unfold Repr.CompiledAt at h ⊢
  rw [e 16 (by omega), e 0 (by omega), e 8 (by omega), e 24 (by omega), e 40 (by omega),
    e 48 (by omega), e 64 (by omega), e 72 (by omega), e 80 (by omega), e 96 (by omega)]
  exact h

theorem compiledBlocks_take {d : DataMem} {bs cbs : List UInt8} (ht : bs.take 124 = cbs.take 124) :
    Repr.compiledBlocks bs d = Repr.compiledBlocks cbs d := by
  unfold Repr.compiledBlocks
  rw [bsWord_take ht (o := 0) (n := 8) (by omega), bsWord_take ht (o := 8) (n := 8) (by omega),
    bsWord_take ht (o := 72) (n := 8) (by omega), bsWord_take ht (o := 80) (n := 8) (by omega),
    bsWord_take ht (o := 96) (n := 8) (by omega)]

/-- **The `Program` `Program::new` built at `a`**, its bytes `bs` (the compiled program's first
`124`, then the stacked bytecode), its heap the compiled program's blocks `cbl` (unchanged) and
the blocks `nbl` it added. -/
theorem programAt_new {d0 d : DataMem} {cbs bs : List UInt8} {prog : List Op}
    {hints : List (Nat × List RHint)} {stacked : Array Nat} {cbl nbl : List HeapBlock}
    {a : BitVec 64} {mf : Nat} {w : List (String × List (List E))} {pi : E × E}
    (hca : Repr.CompiledAt (Repr.restrict d0 cbl) cbs prog hints)
    (hcb : cbl = Repr.compiledBlocks cbs (Repr.restrict d0 cbl)) (hmf : Repr.bsWord cbs 120 4 = mf)
    (hagC : Agree d0 d cbl) (hlenb : bs.length = 216) (hbs : BytesAt d a bs)
    (htake : bs.take 124 = cbs.take 124)
    (hnbl : nbl = Repr.stackedBlocks bs (Repr.restrict d (cbl ++ nbl)))
    (hst : Repr.StackedAt (Repr.restrict d (cbl ++ nbl)) bs stacked)
    (hlt : ∀ b ∈ cbl ++ nbl, b.2 < 2 ^ 64) (hHok : HintsTableOk d (a + BitVec.ofNat 64 72)) :
    shimRepr.programAt d a ⟨⟨prog, hints, mf, w, pi⟩, stacked⟩ (cbl ++ nbl) := by
  set X := Repr.restrict d (cbl ++ nbl) with hX
  have hXd : ∀ b ∈ cbl ++ nbl, ∀ i < b.2, X.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ Repr.restrict_of_mem hb hi (Nat.lt_trans hi (hlt b hb))
  have h0d : ∀ b ∈ cbl, ∀ i < b.2, (Repr.restrict d0 cbl).get? (b.1 + BitVec.ofNat 64 i) =
      d0.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ Repr.restrict_of_mem hb hi (Nat.lt_trans hi (hlt b (List.mem_append_left _ hb)))
  -- The compiled program in `X`.
  have hagX : Agree (Repr.restrict d0 cbl) X (Repr.compiledBlocks bs (Repr.restrict d0 cbl)) := by
    rw [compiledBlocks_take htake, ← hcb]
    intro b hb i hi
    rw [hXd b (List.mem_append_left _ hb) i hi, hagC b hb i hi, h0d b hb i hi]
  obtain ⟨hcaX, hcbX⟩ := CompiledAt.frame (CompiledAt.of_take hca htake) hagX
  rw [compiledBlocks_take (d := X) htake, compiledBlocks_take (d := Repr.restrict d0 cbl) htake, ← hcb] at hcbX
  have hpb : Repr.progBlocks bs X = cbl ++ nbl := by
    unfold Repr.progBlocks
    rw [compiledBlocks_take htake, hcbX, ← hnbl]
  have hw : ∀ o n, o + n ≤ 124 → Repr.bsWord bs o n = Repr.bsWord cbs o n := fun o n h ↦ bsWord_take htake h
  obtain ⟨-, -, h24, h40, h48, -, -⟩ := hca
  have e24 : Repr.bsWord bs 24 8 = 0 := (hw 24 8 (by omega)).trans h24
  have e40 : Repr.bsWord bs 40 8 = 0 := (hw 40 8 (by omega)).trans h40
  have e48 : Repr.bsWord bs 48 8 = 0 := (hw 48 8 (by omega)).trans h48
  have hsh := hst.2.2.2.1
  -- The blocks the drop reads, at `a` in `d`, are the bytes' in `X`.
  have hXd' : ∀ B, B ⊆ cbl ++ nbl → Agree X d B := fun B hB b hb i hi ↦ (hXd b (hB hb) i hi).symm
  have hpbd : programBlocks d a = cbl ++ nbl := by
    rw [programBlocks_eq hbs hlenb e24 e40 e48, ← hpb]
    unfold Repr.progBlocks Repr.compiledBlocks Repr.stackedBlocks
    have hHA := hcaX.2.2.2.2.2.2
    obtain ⟨-, hH⟩ := HintsAt.frame hHA (hXd' _ fun x hx ↦ by
      rw [← hpb]; unfold Repr.progBlocks Repr.compiledBlocks
      exact List.mem_append_left _ (List.mem_append_right _ hx))
    rw [hH, bytecodeR_congr hsh (hXd' _ fun x hx ↦ by
      rw [← hpb]; unfold Repr.progBlocks Repr.stackedBlocks
      exact List.mem_append_right _ (List.mem_append_right _ hx))]
  have hf : ∀ o k, o + 8 * k + 8 ≤ 216 → fieldOf d (a + BitVec.ofNat 64 o) k = Repr.bsWord bs (o + 8 * k) 8 :=
    fun o k hk ↦ fieldOf_bytes hbs (by omega)
  have hf0 : ∀ k, 8 * k + 8 ≤ 216 → fieldOf d a k = Repr.bsWord bs (8 * k) 8 := fun k hk ↦ by
    have := hf 0 k (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.zero_add] at this
  have hle := hsh.1
  have hin := hsh.2.2
  refine ⟨⟨bs, hlenb, hbs, hpb.symm, hcaX, (hw 120 4 (by omega)).trans hmf, hst⟩, ⟨hHok, ?_, ?_, ?_⟩,
    hpbd.symm⟩
  · rw [hf0 5 (by omega), hf0 3 (by omega)]
    simp only [show 8 * 5 = 40 from rfl, show 8 * 3 = 24 from rfl, e40, e24, Nat.le_refl]
  · rw [hf 152 2 (by omega), hf 152 0 (by omega)]
    exact hle
  · intro j hj
    rw [hf 152 2 (by omega)] at hj
    have hp : fieldOf d (a + BitVec.ofNat 64 152) 1 = Repr.bsWord bs 160 8 := hf 152 1 (by omega)
    rw [hp]
    obtain ⟨hm, hl, -⟩ := hin j hj
    have hS : ∀ b ∈ cbl ++ nbl, ∀ i < b.2, d.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) :=
      fun _ _ _ _ ↦ rfl
    have e0 := Repr.u64_of_restrict hS (a := Repr.elemAddr (Repr.bsWord bs 160 8) 24 j + BitVec.ofNat 64 0)
      (fun i hi ↦ by rw [Repr.addr_add]; exact hm _ (by omega))
    have e16 := Repr.u64_of_restrict hS (a := Repr.elemAddr (Repr.bsWord bs 160 8) 24 j + BitVec.ofNat 64 16)
      (fun i hi ↦ by rw [Repr.addr_add]; exact hm _ (by omega))
    unfold fieldOf
    show wordOf d (Repr.elemAddr _ 24 j + BitVec.ofNat 64 16) 8 ≤ wordOf d (Repr.elemAddr _ 24 j + BitVec.ofNat 64 0) 8
    rw [e0, e16]
    exact hl

end

end

end ProverX64V3Clmul.Shim.StartK
