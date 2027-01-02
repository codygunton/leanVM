module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Push
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushCert
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Run
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), `row(5)`: the new chunk's `push_mut`

After `malloc` of a chunk (`mretCut`, 8211) the leaf stages the chunk's header (`2^14`, the block,
`0`) at `1536(%rsp)` and calls `Vec<Vec<Krow>>::push_mut` on the chunks' `Vec` (table `5`'s first
24 bytes, `1424(%rsp)`). Its contract (`KrowPushMutE`) gives the chunks' `Vec` one longer, the
old headers copied and the staged one after them, its block grown or not; `mret_pm` turns it into
the table before the row's push (`qPm`: `PreOk`), `pm_hdr` walks from the return (8219) to the
last chunk's header, `mid_run` composes the drain's end's ways.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.Execute.SegWalk.RowKit.DC
open ProverX64V3Clmul.Shim.Callees.PushGrow (PushPre PushPost krowPushMutSym)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : DC} {g : Nat → BitVec 64} {st : MachineState}

/-- **After `malloc`, `push_mut`**: the chunk's header staged and pushed onto the chunks' `Vec`;
at `push_mut`'s return (`pmCut`) table `5` before the row's push (`qPm`), or a stop entry. -/
theorem mret_pm (hU : Under ρ k r.ctx) (P : r.Loc) (hTr : r.T = keccakT) (hrl : r.nR < 2 ^ 32) (hPM : KrowPushMutE ρ r.c.rt r.c.S)
    {st1 : MachineState} (hA : r.At k (mretCut keccakT) r.qMret g st)
    (hm : Match ((mretCut keccakT).envAt k g st.data) wMret.S1 st1.data)
    (hc : CondsOk ((mretCut keccakT).envAt k g st.data) [(nullC, false)])
    (hpc : Stop.Ok ((mretCut keccakT).envAt k g st.data) k st1
      (.call krowPushMutSym keccakT.pushed)) :
    Eventually ρ.tr (fun st2 ↦
      r.At k pmCut (qPm r) (gC [] [] [] ((mretCut keccakT).envAt k g st.data) st2.data) st2 ∨
        ρ.Stp st2) st1 := by
  obtain ⟨hg, hdf, hmod, -, hnn⟩ := hA.p
  set E := (mretCut keccakT).envAt k g st.data with hE
  have hrs : (mretCut keccakT).rs = rs0 ++ [] := rfl
  obtain ⟨h0, -, -, -, -⟩ := RC.env_gh (k := k) hrs hg (d := st.data)
  have hchk := ok_new
  simp only [newKChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, ⟨⟨⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hborn⟩, hrdi⟩, hrsi⟩, hrsp1⟩, -⟩ := hchk
  have hp0 : g 48 ≠ 0 := nullC_eval hc.1
  obtain ⟨b, σc, hb, H, hTa, h48a⟩ := hnn hp0
  have hk1 := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf hwl
  obtain ⟨hnwA, eA, -, -, h8, htop⟩ := tA_nums P
  have ht5 := t5 hTr
  have eA' : r.tA.toNat = r.c.R.toNat + 1424 := by rw [eA, ht5]; rfl
  have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have eX : (r.c.R + BitVec.ofNat 64 1536).toNat = r.c.R.toNat + 1536 :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  -- the leaf's writes: the return slot, the staged header
  have hcls : ∀ a, InLim E limPm a →
      InRange (r.c.R - 8#64) 8 a ∨ InRange (r.c.R + BitVec.ofNat 64 1536) 24 a := by
    intro a ha
    obtain ⟨q, hq, hin⟩ := inLim_range ha
    simp only [limPm, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only at hin
    · rw [Env.base_eq h0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hin
      exact .inl hin
    · rw [Env.base_eq h0, FrameAddress.sub8_add _ _ (by decide)] at hin
      exact .inr hin
  have hXpw : ∀ a, InRange (r.c.R + BitVec.ofNat 64 1536) 24 a → r.PW a :=
    fun a h ↦ pw_hi P (o := 1536) (by decide) (by decide) (by decide) h
  have hXfr : ∀ a, InRange (r.c.R + BitVec.ofNat 64 1536) 24 a →
      InRange (frameReg r.c.R).1 (frameReg r.c.R).2 a := fun a h ↦ by
    have h1 := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [eX]; omega)).1 h
    rw [eX] at h1
    show InRange (r.c.R - 8#64) 2808 a
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]; omega
  have H1 := H.write P hb hk1 (X := InLim E limPm) hso1
    (fun a ha ↦ (hcls a ha).elim (fun h ↦ .inl (ret_pw P h)) fun h ↦ .inl (hXpw a h))
    (fun a ha ⟨y, hy, hin⟩ ↦ ((hcls a ha).elim
      (fun h ↦ not_ret P hb H (.inr ⟨y, H.chunks y hy, hin⟩) h)
      fun h ↦ H.not_frame P hb (H.chunks y hy) hin (hXfr a h)).elim)
    fun a ha _ ↦ (hcls a ha).elim .inl fun h ↦ .inr (.inr h)
  have e : r.ob ++ [(g 48, r.cb)] = r.xT.outer.block 24 ++ (r.cBk ++ [(g 48, r.cb)]) :=
    List.append_assoc _ _ _
  rw [e] at H1
  have hr1 : rspOf st1.data = r.c.R - 8#64 := by
    rw [leaf_rsp hrs hg hm hrsp1]; exact BitVec.add_zero _
  -- what the leaf kept: the table and its blocks
  have hkeepT : ∀ p, InRange r.tA 32 p ∨ InRegions (r.ob ++ [(g 48, r.cb)]) p →
      st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ hso1 p fun ha ↦ by
    rcases hcls p ha with h | h
    · exact not_ret P hb H hp h
    · rcases hp with hp | ⟨y, hy, hin⟩
      · have h1 := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [eX]; omega)).1 h
        have h2 := (ProverX64V3Clmul.Runtime.inRange_iff hnwA).1 hp
        rw [eX] at h1; rw [eA'] at h2; omega
      · exact H.not_frame P hb hy hin (hXfr p h)
  have hTa1 : RowTableAl st1.data.dmem r.tA r.xT := rowTableAt_agree (t := r.t) hTa fun p hp ↦
    hkeepT p (hp.imp id fun ⟨y, hy, hin⟩ ↦ ⟨y, List.mem_append_left _ hy, hin⟩)
  -- the registers
  have hrdi1 : reg st1.data .rdi = r.tA := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show E.base 0 + BitVec.ofInt 64 1432 = _
    rw [Env.base_eq h0, show BitVec.ofInt 64 1432 = BitVec.ofNat 64 1432 from rfl,
      FrameAddress.sub8_add _ _ (by decide)]
    show _ = r.c.R + BitVec.ofNat 64 (rowsOff r.t)
    rw [ht5]; rfl
  have hrsi1 : reg st1.data .rsi = r.c.R + BitVec.ofNat 64 1536 := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    show E.base 0 + BitVec.ofInt 64 1544 = _
    rw [Env.base_eq h0, show BitVec.ofInt 64 1544 = BitVec.ofNat 64 1544 from rfl,
      FrameAddress.sub8_add _ _ (by decide)]
  -- the staged header
  have hmapX : Mapped st1.data.dmem (r.c.R + BitVec.ofNat 64 1536) 24 := fun i hi ↦
    hk1 _ (H.kept _ (mapped_byte (hb.frameOk P).mapped (hXfr _ (inRange_off0 hi))))
  have wCap : WordAt st1.data.dmem (r.c.R + BitVec.ofNat 64 1536 + BitVec.ofNat 64 0) 8 16384 := by
    have := Pool.Fixups.wordAt_of_write hm h0 (r := 0) (off := 1544) (n := 8) (by decide)
      (v := .lit 16384) mem_pm.1 rfl (by decide) (by decide)
    rw [add_lit_ofNat]; rw [FrameAddress.sub8_add _ _ (by decide)] at this; exact this
  have wPtr : WordAt st1.data.dmem (r.c.R + BitVec.ofNat 64 1536 + BitVec.ofNat 64 8) 8
      (g 48).toNat := by
    have := Pool.Fixups.wordAt_of_write hm h0 (r := 0) (off := 1552) (n := 8) (by decide)
      (v := .var 48) mem_pm.2.1 (ofNat_toNat64 _).symm (g 48).isLt (by decide)
    rw [add_lit_ofNat]; rw [FrameAddress.sub8_add _ _ (by decide)] at this; exact this
  have wZ : WordAt st1.data.dmem (r.c.R + BitVec.ofNat 64 1536 + BitVec.ofNat 64 16) 8 0 := by
    have := Pool.Fixups.wordAt_of_write hm h0 (r := 0) (off := 1560) (n := 8) (by decide)
      (v := .lit 0) mem_pm.2.2 rfl (by decide) (by decide)
    rw [add_lit_ofNat]; rw [FrameAddress.sub8_add _ _ (by decide)] at this; exact this
  set X := r.c.R + BitVec.ofNat 64 1536 with hX
  -- `push_mut`'s precondition
  have hRP := H1.rtPre P hb hr1
  have hblk : ∀ y ∈ r.xT.outer.block 24, y ∈ r.xT.outer.block 24 ++ (r.cBk ++ [(g 48, r.cb)]) :=
    fun y hy ↦ List.mem_append_left _ hy
  have hPc : PushPre 24 r.c.rt r.c.S σc r.xT.outer r.L (bytesOf st1.data.dmem X 24) st1.data := by
    have hsk := stack_noWrap hRP.1
    have hS8 := hRP.1.1
    rw [hr1] at hS8 hsk
    have eS : (r.c.R - 8#64 - BitVec.ofNat 64 r.c.S).toNat = r.c.R.toNat - 8 - r.c.S := by
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
    have hyF : ∀ y ∈ r.xT.outer.block 24, Apart y.1 y.2 (frameReg r.c.R).1 (frameReg r.c.R).2 :=
      fun y hy ↦ P.rows.frame y (mem_ob (List.mem_append_left _ hy))
    have hyS : ∀ y ∈ r.xT.outer.block 24,
        Apart y.1 y.2 (r.c.R - 8#64 - BitVec.ofNat 64 r.c.S) (r.c.S + 16) :=
      fun y hy ↦ P.off.stack y (mem_ob (List.mem_append_left _ hy))
    refine ⟨.of_push P.align hr1 (hm.df.trans hdf), hRP, by rw [hrdi1]; exact hTa1.outer, hTa1.cap,
      fun y hy ↦ ⟨H1.mem_live (hblk y hy), (H1.blk (hblk y hy)).1, (H1.blk (hblk y hy)).2.1⟩,
      by simp [NativeRustcX64.bytesOf], by rw [hrsi1]; exact bytesAt_bytesOf hmapX, ⟨fun x hx ↦ ?_, ?_⟩,
      fun p ⟨q, hq, hin⟩ ho ↦ ?_, fun l hl i hi hin ↦ ?_, fun l hl i hi hin ↦ ?_⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · show NoWrap (reg st1.data .rdi) 24
        rw [hrdi1]; unfold NoWrap at hnwA ⊢; omega
      · show NoWrap (reg st1.data .rsi) 24
        rw [hrsi1]; unfold NoWrap; rw [eX]; omega
      · exact stack_noWrap hRP.1
      · exact (H1.blk (hblk x hx)).2.1
    · refine List.pairwise_cons.2 ⟨fun z hz ↦ ?_, List.pairwise_cons.2 ⟨fun z hz ↦ ?_,
        List.pairwise_cons.2 ⟨fun z hz ↦ ?_, ?_⟩⟩⟩
      · rw [hrdi1]
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · show Apart r.tA 24 (reg st1.data .rsi) 24
          rw [hrsi1]; unfold Apart; rw [eA', eX]; omega
        · unfold stackRegion Apart; rw [hr1, eS, eA']; omega
        · have := hyF z hz
          unfold frameReg frameRegBytes Apart at this; rw [e8] at this
          unfold Apart; rw [eA']; omega
      · rw [hrsi1]
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · unfold stackRegion Apart; rw [hr1, eS, eX]; omega
        · have := hyF z hz
          unfold frameReg frameRegBytes Apart at this; rw [e8] at this
          unfold Apart; rw [eX]; omega
      · have := hyS z hz
        unfold stackRegion Apart; rw [hr1, eS]; unfold Apart at this; rw [eS] at this; omega
      · unfold VecHdr.block; split <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [hrdi1] at hin
        exact H1.pw_not_own P hb (pw_tA P (inR_mono (show (24 : Nat) ≤ 32 by decide) hin)) ho
      · rw [hrsi1] at hin
        exact H1.pw_not_own P hb (hXpw p hin) ho
    · rw [hrdi1] at hin
      exact (hb.frameOk P).got l hl i hi (BaseOk.tA_frame P (inR_mono (by decide) hin))
    · rw [hrsi1] at hin
      exact (hb.frameOk P).got l hl i hi (hXfr _ hin)
  -- what `push_mut` takes of the run
  have hIn : PushIn ρ σc r.c.S 24 r.xT.outer r.L st1.data :=
    { stk := hU.hin.onStk hr1
      hdr := fun d q hq ↦ hU.ok.stk d q (hU.hin.frame q (BaseOk.tA_frame P (inR_mono (n := 24) (m := 32) (by decide) (by rwa [hrdi1] at hq))))
      elem := fun d q hq ↦ (hU.ok.stk d q (hU.hin.frame q (hXfr q (by rwa [hrsi1] at hq)))).1
      thaw := Push.thaw hU.hin P hb H1 hr1 fun q hq ↦
        hq.imp (fun hq ↦ BaseOk.tA_frame P (inR_mono (n := 24) (m := 32) (by decide) (by rwa [hrdi1] at hq))) fun ⟨y, hy, hin⟩ ↦ ⟨y, hblk y hy, hin⟩
      fit := .inr fun hfull ↦ by
        have hcnt : r.xT.count = r.nR := ((hb.rows P).1.counts r.t r.Tok.ht).trans (by rw [r.sZ_rows])
        have hL : r.L = (r.nR + chunkRows - 1) / chunkRows := hcnt ▸ hTa.nChunks
        refine .of_lt (by decide) ?_
        rw [← hfull, hL]
        unfold chunkRows
        omega }
  have hkg : ∀ {σ' : RtState} {G : BitVec 64 → Prop} {m2 : MachineData}, RtPostRel r.c.rt r.c.S σc σ' G (InRegions (r.xT.outer.block 24)) st1.data m2 →
      Kept st1.data.dmem m2.dmem := fun h ↦ hU.full.kept (hU.hin.rt ▸ hRP.2.1) (hU.hin.rt ▸ h.2.1) h.2.2.1 (G := InRegions (r.xT.outer.block 24))
    (fun _ ⟨y, hy, hin⟩ ↦ ⟨y, H1.mem_live (hblk y hy), hin⟩) h.1.2
  have hspec := hPM σc r.xT.outer r.L (bytesOf st1.data.dmem X 24)
  refine callRt P (by rw [hrs]; rfl) hA hm hpc rfl hcall hspec ⟨hPc, hIn⟩ (fun m2 hq ↦ ?_)
    hcov hborn (by decide) rfl fun st2 hq ↦ ?_
  · obtain ⟨hdf2, σ', h', hrt, -⟩ := hq
    refine ⟨hdf2, ⟨hrt.1.1, hkg hrt⟩, fun a ha ↦ ?_⟩
    rcases Push.chg hb H1 hr1 hrt (X := InRange (reg st1.data .rdi) 24)
      (fun q hq ↦ hq.imp id fun ⟨y, hy, hin⟩ ↦ ⟨y, List.mem_append_left _ hy, hin⟩) ha
      with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨(0, 1432, 1456), List.mem_singleton_self _, _, _, h0, ?_⟩)
      rw [hrdi1] at h
      have := (ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwA; omega)).1 h
      dsimp only; rw [e8]; rw [eA'] at this; omega
  · obtain ⟨hdf2, σ', h', hrt, hvh, hcap, -, hbytes, hcase, hno, -, hhk2⟩ := hq
    -- the push after the call
    have H2 : r.Push b σ' (h'.block 24 ++ (r.cBk ++ [(g 48, r.cb)])) st2.data := by
      rcases hcase with ⟨rfl, hlv⟩ | ⟨-, -, -, hl, hmv⟩
      · refine H1.call P hb hr1 hrt (fun _ h ↦ .inr h) (hkg hrt)
          (fun q hq ↦ hq.imp (fun h ↦ by rw [hrdi1] at h; exact inR_mono (by decide) h)
            fun ⟨y, hy, hin⟩ ↦ ⟨y, List.mem_append_left _ hy, hin⟩)
          (fun q ho hq htA ↦ ?_) (A := []) (B := []) (fun y ↦ by rw [hlv]; simp)
          (fun _ _ _ h ↦ by cases h) (fun y ↦ by simp) (fun y hy ↦ by cases hy) H1.disj H1.pos hhk2
          (Push.gift_cBk P fun q hq ↦ by rw [hrdi1] at hq; exact inR_mono (by decide) hq)
          (fun _ _ h ↦ by cases h)
        rcases hq with hq | ⟨y, hy, hin⟩
        · exact hno q ⟨_, List.mem_singleton_self _, hq⟩ ho
        · exact BaseOk.rb_not_frame P (mem_ob (List.mem_append_left _ hy)) hin
            (BaseOk.tA_frame P htA)
      · exact Push.grow P hb H1 hr1 (a := reg st1.data .rdi) (n := 24)
          (fun q hq ↦ by rw [hrdi1] at hq; exact inR_mono (by decide) hq) hrt (hkg hrt) hno hl hmv hhk2
    -- the table before the row's push
    obtain ⟨RA, -⟩ := hb.rows P
    have hcnt0 : r.xT.count = r.nR := (RA.counts r.t r.Tok.ht).trans (by rw [r.sZ_rows])
    have hkeep2 : ∀ j, 24 ≤ j → j < 32 →
        st2.data.dmem.get? (r.tA + BitVec.ofNat 64 j) = st1.data.dmem.get? (r.tA + BitVec.ofNat 64 j) :=
      fun j h1 h2 ↦ call_keep P hb H1 hr1 hrt (.inl (tA_byte P h2).1) fun hG ↦ hG.elim
        (fun h ↦ by
          rw [hrdi1] at h
          have e := toNat_off hnwA (o := j) h2
          have := (ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwA; omega)).1 h
          rw [e] at this; omega)
        fun ⟨y, hy, hin⟩ ↦ BaseOk.rb_not_frame P (mem_ob (List.mem_append_left _ hy)) hin
          (BaseOk.tA_frame P (tA_byte P h2).1)
    have hcnt : WordAt st2.data.dmem (r.tA + 24#64) 8 r.nR := by
      rw [← hcnt0]
      refine hTa1.count.of_agree fun i hi ↦ ?_
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add_lit_ofNat]
      exact hkeep2 _ (by omega) (by omega)
    have hlenB : (bytesOf st1.data.dmem r.xT.outer.ptr (24 * r.L)).length = 24 * r.L := by
      simp [NativeRustcX64.bytesOf]
    have hnew : VecHdrAt st2.data.dmem (h'.ptr + BitVec.ofNat 64 (24 * r.xT.chunks.length))
        ⟨BitVec.ofNat 64 chunkRows, g 48⟩ 0 := by
      have w := fun {o v : Nat} (ho : o + 8 ≤ 24) (hw : WordAt st1.data.dmem (X + BitVec.ofNat 64 o) 8 v) ↦
        wordAt_appended hbytes hmapX ho hw
      refine ⟨?_, ?_, ?_, Nat.zero_le _⟩
      · have := w (o := 0) (by decide) wCap
        rwa [hlenB, Nat.add_zero] at this
      · have := w (o := 8) (by decide) wPtr
        rwa [hlenB, ← add_lit_ofNat, show BitVec.ofNat 64 8 = 8#64 from rfl] at this
      · have := w (o := 16) (by decide) wZ
        rwa [hlenB, ← add_lit_ofNat, show BitVec.ofNat 64 16 = 16#64 from rfl] at this
    -- the chunks' `Vec` is aligned: the old one, or a live block of `grow_one`
    have ho : h'.ptr ≠ 0 ∧ h'.ptr.toNat % 8 = 0 := by
      rcases hcase with ⟨rfl, -⟩ | ⟨-, hc4, h8, hl, -⟩
      · exact hTa1.align.1
      · have h4 : 4 ≤ h'.cap.toNat := hc4 ▸ Nat.le_max_right _ _
        have hc0 : h'.cap ≠ 0 := fun h ↦ by rw [h] at h4; exact absurd h4 (by decide)
        have hmem : (h'.ptr, 24 * h'.cap.toNat) ∈ σ'.live := by
          rw [hl]; exact List.mem_append_left _ (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])
        exact ⟨(hrt.2.2.1.2.2 _ hmem).2.2.1, h8⟩
    have pre := preRow_new hTa1 hcnt0 hmod (by rw [← hrdi1]; exact hvh)
      (fun i hi ↦ vecHdr_moved (bytesAt_left hbytes) (by change i < r.L at hi; omega) (hTa1.chunks i hi))
      hnew hcnt hcap ho h48a
    refine ⟨fresh2_none (by simp [pmCut, mkCut, rs0]), fun q hq ↦ by simp [pmCut, mkCut] at hq,
      b, σ', _, hb, by rw [nb_new]; exact H2, pre,
      List.prefix_append _ _⟩


/-- **`push_mut`'s return to the last chunk's header.** -/
theorem pm_hdr (P : r.Loc) (hTr : r.T = keccakT) {st' : MachineState}
    (hA : r.At k pmCut (qPm r) g st) (hm : Match (pmCut.envAt k g st.data) wPm.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + (hdrCut keccakT).i)) :
    r.At k (hdrCut keccakT) r.qHdr (gOf (σHdr keccakT) (pmCut.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, b, σc, y, hb, H, pre, hpre⟩ := hA.p
  set E := pmCut.envAt k g st.data with hE
  have hrs : pmCut.rs = rs0 ++ [] := rfl
  have hchk := ok_new
  simp only [newKChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, -, ⟨hok, hcov⟩, hhb⟩ := hchk
  obtain ⟨hk', hso⟩ := RC.leaf_same hA hm hok
  have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ↦ hso a fun ⟨q, hq, _⟩ ↦ by cases hq
  have H' := H.write P hb hk' (X := fun _ ↦ False) (fun a _ ↦ hsame a) (fun _ h ↦ h.elim)
    (fun _ h _ ↦ h.elim) (fun _ h _ ↦ h.elim)
  -- the chunks' `Vec` as `σHdr` reads it
  obtain ⟨-, w8, w16, hle⟩ := pre.outer
  have hptr : (Sym.load 0 (keccakT.off + 16) 8).eval E = y.outer.ptr := by
    rw [tA_load hTr hrs hg (j := 8) (by rfl) w8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlen : (Sym.load 0 (keccakT.off + 24) 8).eval E = BitVec.ofNat 64 y.chunks.length :=
    tA_load hTr hrs hg (j := 16) (by rfl) w16
  have hL : y.chunks.length = r.nR / chunkRows + 1 := pre.nChunks
  have hcap : y.outer.cap ≠ 0 := fun h0 ↦ by
    have : y.outer.cap.toNat = 0 := by rw [h0]; rfl
    have h2 : r.nR / chunkRows + 1 ≤ y.outer.cap.toNat := hL ▸ hle
    rw [this] at h2
    exact Nat.not_succ_le_zero _ h2
  set g' := gOf (σHdr keccakT) E with hg'
  have hg2 : r.Gh g' := RC.gh_of (k := k) (A := pmCut) (d := st.data) (by rfl) hg
  have hLt : y.chunks.length < 2 ^ 64 := by have := y.outer.cap.isLt; omega
  have h29 : g' 29 = y.outer.ptr + BitVec.ofNat 64 (24 * (r.nR / chunkRows)) :=
    (gOf_of rfl).trans (lastHdr_eval hptr (by rw [hlen, hL]) (by omega))
  have h50 : g' 50 = g' 29 := (gOf_of rfl).trans (gOf_of rfl).symm
  have hreg := RC.regions_gh (k := k) (B := hdrCut keccakT) (more := [(29, 24)]) rfl hg2
    (d := st'.data)
  refine RC.next hA hm hpc hok hcov hhb (by rfl)
    (fresh2_nb (more := []) P hb H' (B := hdrCut keccakT) (j := 29) (len := 24) (by decide) rfl
      ro2_mkCut (mem_born (by decide)) hg2
      (fun q hq ↦ by cases hq) (y := (y.outer.ptr, 24 * y.outer.cap.toNat))
      (List.mem_append_left _ (by
        simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]))
      (o := 24 * (r.nR / chunkRows)) (by dsimp only; omega) h29) ?_ rfl
    ⟨b, σc, y, ⟨hb, H', pre.congr hsame, hpre⟩, h29⟩
  intro q hq
  simp only [hdrCut, mkCut, lastAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hb3 : ((hdrCut keccakT).envAt k g' st'.data).base 3 = g' 29 :=
    Env.base_eq (by rw [hreg]; rfl)
  rcases hq with rfl | rfl
  · show g' 50 = _ + BitVec.ofInt 64 0
    rw [hb3, h50, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show (mkAdd64 (.var 53) (mkBin .mul .W64 (.var 52) (.lit 8))).eval _ = _ + BitVec.ofInt 64 24
    rw [eval_mkAdd64, eval_mkBin, hb3, h29]
    show g' 53 + BinOp.apply .mul .W64 (g' 52) (BitVec.ofNat 64 8) = _
    have h53 : g' 53 = (Sym.load 0 (keccakT.off + 16) 8).eval E := gOf_of rfl
    have h52 : g' 52 = (n3Of (Sym.load 0 (keccakT.off + 24) 8)).eval E := gOf_of rfl
    rw [h53, h52, hptr]
    show y.outer.ptr + BinOp.apply .mul .W64 (BinOp.apply .add .W64
      ((Sym.load 0 (keccakT.off + 24) 8).eval E)
      (BinOp.apply .mul .W64 ((Sym.load 0 (keccakT.off + 24) 8).eval E) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8) = _
    rw [hlen, n3_8, BitVec.add_assoc, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add, hL]
    congr 2

/-- **The drain's end to the last chunk's header**, the row's index a multiple of `2^14` or not,
or a stop entry (`malloc` or `push_mut`). -/
theorem mid_run (hU : Under ρ k r.ctx) (P : r.Loc) (hTr : r.T = keccakT) (hrl : r.nR < 2 ^ 32)
    (hM : r.c.rt.budget ≤ r.c.S) (hPM : KrowPushMutE ρ r.c.rt r.c.S)
    (g : Nat → BitVec 64) (st : MachineState) (hA : r.At k (drainedCut keccakT) r.qDrained g st) :
    Eventually ρ.tr
      (fun st' ↦ (∃ g', r.At k (hdrCut keccakT) r.qHdr g' st') ∨ ρ.Stp st') st := by
  have pm : ∀ g st, r.At k pmCut (qPm r) g st → Eventually ρ.tr
      (fun st' ↦ (∃ g', r.At k (hdrCut keccakT) r.qHdr g' st') ∨ ρ.Stp st') st := by
    intro g st hS
    refine hU.walk hS (cut0 hU.ok hU.hin rfl ro2_mkCut hS.p.1 _) wPm ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact .done _ (.inl ⟨_, pm_hdr P hTr hS hm hpc⟩)
  have mret : ∀ g st, r.At k (mretCut keccakT) r.qMret g st → Eventually ρ.tr
      (fun st' ↦ (∃ g', r.At k (hdrCut keccakT) r.qHdr g' st') ∨ ρ.Stp st') st := by
    intro g st hS
    refine hU.walk hS (cut0 hU.ok hU.hin rfl ro2_mkCut hS.p.1 _) wMret ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
    · obtain ⟨hm, hc, hpc⟩ := hl
      exact (mret_stop hU hS hm hc hpc).monoR fun _ h ↦ .inr h
    · obtain ⟨hm, hc, hpc⟩ := hl
      refine (mret_pm hU P hTr hrl hPM hS hm hc hpc).bindR fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact pm _ _ h2
      · exact .done _ (.inr h2)
  refine hU.walk hA (cut0 hU.ok hU.hin rfl ro2_mkCut hA.p.1 _) wDrained ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact .done _ (.inl ⟨_, drained_hdr P hTr hA hm hc hpc⟩)
  · obtain ⟨hm, hc, hpc⟩ := hl
    refine (drained_mret hU P hTr hM hA hm hc hpc).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact mret _ _ h2
    · exact .done _ (.inr h2)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Row
