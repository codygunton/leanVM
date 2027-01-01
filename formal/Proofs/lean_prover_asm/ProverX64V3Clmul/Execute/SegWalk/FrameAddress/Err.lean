module

public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Runtime.LibcWitness.Pool
public import ProverX64V3Clmul.Execute.LoopEnv

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the error path

`k ≥ MAX_CELLS`: the entry walk stores `Fault::OutOfMemory`'s tag at `528(%rsp)` and calls
`ExecError::new` (`err_at`) with the error at `192(%rsp)`; its result's capacity (ghost 40) is below
`2 ^ 63` (`NewErrAt`), so the `Ok` niche test (`-1`) falls to the error exit (`err_exit`, directive
9716), where the handler ends with `ErrOut`: the machine unchanged and held under the runtime after
the call (`SegHeld.of_rt`), the error's blocks handed out, the error stored (`ErrStored`).

`ErrBody` is that exit's part beside `HandlerEnd`, carried from the call to the exit.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome)

@[expose] public section

/-- **The error exit's body** at `m`, the machine `c.s` unchanged: the runtime from `c.σ` to `σ'`,
memory changed only where a call on the segment, `TABLE` or the handler writes; the machine held
under `σ'`; the error's blocks `eb` live and handed out of the runtime's or unmapped memory
(`ExecError::new` mallocs them); the hole left alone (`HoleKept`); the error stored with its
fault's tag. -/
def ErrBody [Kraken.Labels] (c : HCtx) (tag : Nat) (m : MachineData) : Prop :=
  ∃ σ' eb, ProverX64V3Clmul.KeccakGkr.Frame c.rt c.σ σ'
      (fun p ↦ SegW c.sa c.h c.s.seg c.pg c.n p ∨ TableMem c.tb p ∨ c.W p)
      (InRegions c.h.blocks) c.m0 m ∧
    SegHeld σ' m.dmem c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb ∧
    LiveSwap c.σ σ' c.h.blocks (c.h.blocks ++ tableNew c.tb c.tb ++ eb) ∧
    (∀ b ∈ eb, Handed (c.S + 8) c.σ σ' (fun _ ↦ False) c.m0 m b.1 b.2) ∧ HoleKept c.m0 m ∧
    ErrStored c tag eb m

/-- The facts after `ExecError::new`: the ghosts, the direction flag, the error's capacity (ghost
40) below `2 ^ 63`, the exit's body. -/
def PE [Kraken.Labels] (c : HCtx) (o : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh c o g ∧ d.df = false ∧ (g 40).toNat < 2 ^ 63 ∧ ErrBody c outOfMemoryTag d

end

public section

/-- A word of memory holding `v`, as `gC`'s `word` reads it. -/
theorem word_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    word d a = BitVec.ofNat 64 v := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
    rw [hy]
    rfl
  unfold word
  rw [← h.2, loadInt_of_get? d a 8 _ hget, Option.getD_some, ofBytes_natCast,
    BitVec.ofInt_natCast, LibcWitness.wordOf_eq_ofBytes]

/-- **The error's `Ok` niche test fails**: a capacity below `2 ^ 63` is not `-1`. -/
theorem niche_ne [Kraken.Labels] {env : Env} (h : (env.vars 40).toNat < 2 ^ 63) :
    (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval env = true := by
  have hne : env.vars 40 ≠ BitVec.ofNat 64 18446744073709551615 := fun he ↦ by
    rw [he] at h
    exact absurd h (by decide)
  show (!(CmpOp.apply .eq .W64 (env.vars 40) (BitVec.ofNat 64 18446744073709551615))) = true
  simp [CmpOp.apply, low, Width.bits, hne]

variable [Host] {E : RunCfg} {k : Nat} {c : HCtx} {o : Nat}

/-- **The body where memory reads the same.** -/
theorem ErrBody.of_same {tag : Nat} {m1 m2 : MachineData} (h : ErrBody c tag m1)
    (he : ∀ p, m2.dmem.get? p = m1.dmem.get? p) : ErrBody c tag m2 := by
  obtain ⟨σ', eb, ⟨hk, hinv, hla, hso, hown, hgs⟩, hH, hls, hfr, hhk,
    ⟨cap, ptr, tg, cap', ptr', h1, h2, h3, h4, h5, h6⟩, hw⟩ := h
  have hk12 : Kept m1.dmem m2.dmem := fun p hp ↦ by rw [he]; exact hp
  have hag : ∀ {a : BitVec 64} {n : Nat}, ∀ i < n,
      m2.dmem.get? (a + BitVec.ofNat 64 i) = m1.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun _ _ ↦ he _
  exact ⟨σ', eb, ⟨fun p hp hm ↦ hk12 p (hk p hp hm), c.rt.inv_frame σ' _ _ hinv fun p _ ↦ he p,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk12, fun p hp ↦ (he p).trans (hso p hp), hown,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside (W := fun _ ↦ False) hgs.1 (fun p _ ↦ he p)
      (fun _ _ _ _ h ↦ h), hgs.2⟩,
    hH.agree hk12 fun p _ ↦ he p, hls,
    fun b hb ↦ ⟨fun i hi ↦ by rw [he]; exact (hfr b hb).1 i hi, (hfr b hb).2⟩,
    fun p hp hn ↦ by rw [he]; exact hhk p hp hn,
    ⟨⟨cap, ptr, tg, cap', ptr', h1.of_agree hag, h2, h3.of_agree hag, h4.of_agree hag,
      fun h ↦ (h5 h).imp (·.of_agree hag) (·.of_agree hag), h6⟩, hw.of_agree hag⟩⟩

omit [Host] in
/-- **Blocks handed with no gift**, beside the blocks `hs`, are in `hs` or handed out of `hs`'s
regions. -/
theorem handed_of_fresh {S : Nat} {σ σ' : RtState} {m m' : MachineData} {hs eb : List Region}
    (h : ∀ b ∈ eb, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) :
    ∀ b ∈ hs ++ eb, b ∈ hs ∨ Handed S σ σ' (InRegions hs) m m' b.1 b.2 := fun b hb ↦
  (List.mem_append.1 hb).imp_right fun he ↦ Handed.mono_gift (h b he) fun _ h ↦ h.elim

/-- **The error exit** from the handler's end and the body. -/
theorem errOut_of (H : HFrame c) {tag : Nat} {m : MachineData} (hE : HandlerEnd c (fw c) kept m)
    (hb : ErrBody c tag m) : ErrOut c (fw c) kept c.s (ErrStored c tag) m := by
  obtain ⟨σ', eb, hfr, hH, hls, hfresh, hhk, hres⟩ := hb
  have hnot : ∀ b ∈ eb, b ∉ c.h.blocks ++ tableNew c.tb c.tb :=
    fresh_not_mem H.on.rt.2.2.1 (fun z hz ↦ by
      rw [tableNew_self, List.append_nil] at hz
      exact (H.on.held.live z hz).1) (ErrAt.pos hres.1) fun b hb p hp ↦ (hfresh b hb).fresh hp
  exact { hE with err := ⟨σ', c.h, c.tb, eb, hfr, hH, ⟨rfl, rfl⟩, fun _ ↦ rfl, hls,
    handed_of_fresh hfresh, fun b hb ↦ (by rw [tableNew_self] at hb; cases hb), fun _ h ↦ h,
    hnot, hhk, hres⟩ }

/-- **From the cut after `ExecError::new` to the error exit**: the niche test's fall to 286 is
excluded (the capacity is below `2 ^ 63`), the other leaf is the exit. -/
theorem err_exit (hp : Placed code k) (hR : E.Ok) (hI : HIn E c) (hq : Reads E (InRange c.q hintBytes)) (H : HandlerPre c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterErr (PE c o) g st) :
    Eventually E.tr (fun st' ↦ st'.pc = Host.addrOf (k + 9716) ∧
      ErrOut c (fw c) kept c.s (ErrStored c outOfMemoryTag) st'.data ∧ ErrRegs c st'.data) st := by
  obtain ⟨hg, hdf, hcap, hbody⟩ := hA.p
  refine At2.walkE hR hp hA (cut_rs (B := afterErr) hR hI hq rfl rfl hA.p.1 _) wAfterErr ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hl
    have hsame : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦
      hm.sameOutside_within hA.wf (edgeOk2_lim ok_errExit.1) q fun ⟨_, hq, _⟩ ↦ by cases hq
    have hg' : Gh c o (gOf [] (afterErr.envAt k g st.data)) := hg
    have hB : At2 k c.m0 8 (Out c) NoH exitErr (fun g _ ↦ Gh c o g)
        (gOf [] (afterErr.envAt k g st.data)) st' :=
      hA.next (B := exitErr) (σ := []) (p := 5) (lim := []) hm hpc ok_errExit.1
        (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
        (fun q hq ↦ by
          rw [show exitErr.bounds = [alignFact 4 16] from rfl, List.mem_singleton] at hq
          subst hq
          exact lk_bound H (Env.base_eq (by rw [regions_rs (k := k) rfl, hg'.lk]; rfl)))
        (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_errExit.2
          (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
        hg'
    -- The registers the exit copies from: RCX the error's word (ghost 40), EAX its `u32` at `8`.
    obtain ⟨hrcx, hrax⟩ := ok_errExit_regs
    set env := afterErr.envAt k g st.data with henv
    have hb0 : env.base 0 = c.R - 8#64 := by
      rw [(base_rs (k := k) (B := afterErr) rfl).1, hg.base]
    have hk := hA.m.known ⟨0, 200, 8, .var 40⟩
      (by exact List.mem_append_right _ (List.mem_singleton_self _))
    have hw192 : WordAt st.data.dmem (c.R + 192#64) 8 ((Sym.var 40).eval env).toNat :=
      wordAt_of_digits (by have := ((Sym.var 40).eval env).isLt; simpa using this) fun i hi ↦ by
        have e : c.R + 192#64 + BitVec.ofNat 64 i = env.base 0 + BitVec.ofNat 64 (200 + i) := by
          rw [hb0, ← addr_add, sub8_add _ 200 (by decide)]
        rw [e]
        exact (hk i hi).trans (by rw [ProverAsm.Runtime.LibcWitness.byteOf_eq])
    have hf2 := frame_sub H.toHFrame (j := 208) (n := 4) (by decide) (by decide) (by decide)
    have hw200 : WordAt st.data.dmem (c.R + 200#64) 4 (env.load 0 208 4).toNat := by
      have h := ProverX64V3Clmul.Execute.LoopEnv.wordAt_load (env := env) (r := 0) (o := 208)
        (n := 4) hb0
        (by
          rw [sub8_add _ 208 (by decide)]
          exact fun i hi ↦ hA.kept _ (frame_byte H.toHFrame (hf2.2.2 _ (inRange_off0 hi))).1)
        (by decide)
      rwa [sub8_add _ 208 (by decide)] at h
    have hlt : (env.load 0 208 4).toNat < 2 ^ 32 := by
      rw [← hw200.2]
      exact ProverX64V3Clmul.Trace.wordOf_lt' _ _ _
    have hregs : ErrRegs c st'.data := by
      refine ⟨?_, ?_⟩
      · show WordAt _ _ 8 (st'.data.regs.get64 .rcx).toNat
        rw [hm.regs .rcx _ hrcx]
        exact hw192.of_agree fun i _ ↦ hsame _
      · show WordAt _ _ 4 ((st'.data.regs.get64 .rax).setWidth 32).toNat
        rw [hm.regs .rax _ hrax, BitVec.toNat_setWidth]
        show WordAt _ _ 4 ((env.load 0 208 4).toNat % 2 ^ 32)
        rw [Nat.mod_eq_of_lt hlt]
        exact hw200.of_agree fun i _ ↦ hsame _
    refine .done _ ⟨hpc, errOut_of H.toHFrame (exit_end H rfl rfl rfl (fun r hr ↦ ?_) hB hg'
      (hm.df.trans hdf)) (hbody.of_same hsame), hregs⟩
    simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
        (afterErr.envAt k g st.data) = false := hc.1
    rw [niche_ne (env := afterErr.envAt k g st.data) hcap] at h0
    exact absurd h0 (by decide)

/-- **The call of `ExecError::new`** (`k ≥ MAX_CELLS`), then the error exit, or a stop entry in
the call. -/
theorem err_at (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E c) (hq : Reads E (InRange c.q hintBytes)) (hE : ExecErrorNewE E c.rt c.S)
    (H : HandlerPre c)
    (hh : HintAt c.m0.dmem c.q o) {st1 : MachineState}
    (hm : Match (E0 k c o) wEntry.S2 st1.data)
    (hpc : Stop.Ok (E0 k c o) k st1 (.call execErrorNewLabel 281)) :
    Eventually E.tr (fun st ↦ (st.pc = Host.addrOf (k + 9716) ∧
      ErrOut c (fw c) kept c.s (ErrStored c outOfMemoryTag) st.data ∧ ErrRegs c st.data) ∨
      E.Stp st) st1 := by
  have hA := entry_at (k := k) H hh
  have hreg := E0_regions (k := k) (o := o) H
  have hwf : (E0 k c o).WFRo := hA.wf
  obtain ⟨-, hlim, -, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_entryErr
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hb0 : (E0 k c o).base 0 = c.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hr1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (E0 k c o).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hk01 : Kept c.m0.dmem st1.data.dmem := hm.kept_ro hwf
  -- The walk wrote the call's return slot and the fault's tag, in the frame.
  have hw01 : SameOutside c.m0.dmem st1.data.dmem
      (InRange (frameReg c.R).1 (frameReg c.R).2) := fun p hp ↦
    hm.sameOutside_within hwf hlim p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      simp only [limErr, List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hreg] at hb
      rcases hq with rfl | rfl <;>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;>
        obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2 <;>
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1 h2 <;>
        exact frame_of H.toHFrame (by omega) (by simp only [frameRegBytes]; omega) (by omega))
  have hPc : SegCallPre c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb st1.data :=
    SegOn.call H.on H.frame H.rsp H.align hr1 (hm.df.trans H.on.df.df) hk01 hw01
  have hrdi1 : reg st1.data .rdi = c.R + 192#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (E0 k c o).base 0 + BitVec.ofInt 64 200 = _
    rw [hb0, show BitVec.ofInt 64 200 = BitVec.ofNat 64 200 from rfl, sub8_add _ 200 (by decide)]
  have hrcx1 : reg st1.data .rcx = c.R + 528#64 := by
    show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ hrcx]
    show (E0 k c o).base 0 + BitVec.ofInt 64 536 = _
    rw [hb0, show BitVec.ofInt 64 536 = BitVec.ofNat 64 536 from rfl, sub8_add _ 536 (by decide)]
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 c.prog := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    exact (gE_gh (o := o) H).prog
  -- The error's and the fault's bytes: in the frame.
  have hfE := frame_sub H.toHFrame (j := 200) (n := errBytes) (by decide) (by decide) (by decide)
  have hfF := frame_sub H.toHFrame (j := 536) (n := faultBytes) (by decide) (by decide) (by decide)
  have nwE : NoWrap (c.R + 192#64) errBytes := hfE.1
  have eE : (c.R + 192#64).toNat = c.R.toNat - 8 + 200 := hfE.2.1
  have inE : ∀ p, InRange (c.R + 192#64) errBytes p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p := hfE.2.2
  have eF : (c.R + 528#64).toNat = c.R.toNat - 8 + 536 := hfF.2.1
  have inF : ∀ p, InRange (c.R + 528#64) faultBytes p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p := hfF.2.2
  have hmapE : ∀ {a : BitVec 64} {n : Nat}, (∀ p, InRange a n p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p) → Mapped st1.data.dmem a n :=
    fun hin i hi ↦ hk01 _ (frame_byte H.toHFrame (hin _ (inRange_off0 hi))).1
  have e2 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]; omega),
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
  have key : ErrNewPre c.rt c.S c.σ st1.data := by
    unfold ErrNewPre
    rw [hrdi1, hrcx1, hrsi1]
    refine ⟨hPc.rt, hPc.df.df, hPc.align, ⟨hmapE inE, nwE, fun p ⟨r, hr, hin⟩ ho ↦ ?_,
      fun l hl i hi hin ↦ H.frame.got l hl i hi (inE _ hin), ?_⟩, hmapE inF,
      ⟨hfF.1, ?_, fun i hi ho ↦ (frame_byte H.toHFrame (inF _ (inRange_off0 hi))).2.1 ho⟩, ?_,
      H.toHCore.sitesAt_off st1.data.dmem fun p hp ↦ hw01 p hp,
      H.toHCore.sitesOff hr1 fun p hp ↦ hw01 p hp, H.toHCore.errConstsAt hr1 fun p hp ↦ hw01 p hp⟩
    · rw [List.mem_singleton.1 hr] at hin
      exact (frame_byte H.toHFrame (inE p hin)).2.1 ho
    · rw [hr1]
      unfold Apart
      right
      rw [e2, eE]
      omega
    · rw [hr1]
      unfold Apart
      right
      rw [e2, eF]
      omega
    · unfold Apart
      right
      rw [eE, eF]
      simp only [errBytes]
      omega
  refine Eventually.bindR (At2.callSR hA (Stp := E.Stp) (B := afterErr) (σ := []) (res := [])
    (resM := resErr) (p := 5) (cp := []) (H' := NoH) (P' := PE c o)
    (Rc := RcIns (E0 k c o) c) hm hpc (hE c.σ)
    ⟨key, hI.errIn hR hr1 (fun p hp ↦ hw01 p hp) (by rw [hrdi1]; exact inE) (by rw [hrcx1]; exact inF) hrsi1 hPc.toSegOn rfl⟩ rfl ok_entryErr.1 ?_) ?_
  · intro st2 hq
    obtain ⟨hdf2, σ', eb, hrt, hno', hnew, hls, hha, hhk2⟩ := hq
    have hkr : Kept st1.data.dmem st2.data.dmem := hF.kept (hI.rt ▸ hPc.rt.2.1) (hI.rt ▸ hrt.2.1) hrt.2.2.1 (G := fun _ ↦ False)
      (fun _ h ↦ h.elim) hrt.1.2
    rw [hrdi1] at hrt hno' hnew
    -- What the call changes: the error, the callees' outer memory, unmapped bytes.
    have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
        InLim (E0 k c o) climErr a ∨ Out c a ∨ Unm c.m0 a := by
      intro a hne
      have hc : c.σ.own a ∨ scratch st1.data c.S a ∨ InRange (c.R + 192#64) errBytes a ∨
          (st1.data.dmem.get? a).isNone := by
        by_contra hn
        exact hne (hrt.2.2.2.1 a hn)
      rcases hc with h | h | h | h
      · exact .inr (.inl (.inl h))
      · unfold scratch at h
        rw [hr1] at h
        exact .inr (.inl (.inr (.inl h)))
      · rw [ProverX64V3Clmul.Runtime.inRange_iff nwE, eE] at h
        refine .inl (inLim_of (by rw [hreg]; rfl) ?_ ?_) <;>
          rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] <;> simp only [errBytes] at h <;> omega
      · exact .inr (.inr (isNone_of_kept hk01 h))
    have hg0 := gE_gh (o := o) H
    have hgh : Gh c o (gC [] [] resErr (E0 k c o) st2.data) :=
      ⟨hg0.base, hg0.sa, hg0.q, hg0.ga, hg0.lk, hg0.fp, hg0.prog, hg0.pc, hg0.o, hg0.ns, hg0.sp⟩
    -- The error's capacity, ghost 40.
    obtain ⟨cap, ptr, hcapW, hlt, hptr, heb, hf, -⟩ := hnew
    have ha192 : (E0 k c o).base 0 + BitVec.ofNat 64 200 = c.R + 192#64 := by
      rw [hb0, sub8_add _ 200 (by decide)]
    have hcap : (gC [] [] resErr (E0 k c o) st2.data 40).toNat < 2 ^ 63 := by
      show (word st2.data.dmem ((E0 k c o).base 0 + BitVec.ofNat 64 200)).toNat < 2 ^ 63
      rw [ha192, word_of_wordAt hcapW, toNat_ofNat_lt (by omega)]
      exact hlt
    -- The fault's tag, stored by the walk, copied into the error.
    have htag1 : ∀ i < 4, st1.data.dmem.get? (c.R + 528#64 + BitVec.ofNat 64 i) =
        some (UInt8.ofNat (6 / 256 ^ i)) := by
      have hbw := hm.bytesAt_write (r := 0) (o := 536) (n := 4) (v := .lit 6)
        (b := c.R - 8#64) (sz := frameBytes + 8) (by rw [hreg]; rfl) (by decide) ok_entryErr_tag
      intro i hi
      rw [show c.R + 528#64 = c.R - 8#64 + BitVec.ofNat 64 536 from
        (sub8_add _ 536 (by decide)).symm, hbw i (by simpa using hi)]
      interval_cases i <;> rfl
    have hf' : ∀ i < 4, st2.data.dmem.get? (c.R + 192#64 + BitVec.ofNat 64 (24 + i)) =
        some (UInt8.ofNat (6 / 256 ^ i)) := fun i hi ↦ by
      have := hf i (by simp only [faultBytes]; omega)
      rw [hrcx1] at this
      rw [this]
      exact htag1 i hi
    have htag : ∀ {a : BitVec 64}, (∀ i < 4, a + BitVec.ofNat 64 i =
        c.R + 192#64 + BitVec.ofNat 64 (24 + i)) → WordAt st2.data.dmem a 4 6 :=
      fun ha ↦ wordAt_of_digits (by decide) fun i hi ↦ by rw [ha i hi, hf' i hi]
    have H1 := hPc.held
    have hG : ∀ p, Foot c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb p →
        ¬ InRange (c.R + 192#64) errBytes p :=
      fun p hp hin ↦ foot_not_frame H1 H.frame hp (inE p hin)
    -- The error's blocks, handed out of the runtime's memory or unmapped memory.
    have hfresh : ∀ b ∈ eb, Handed (c.S + 8) c.σ σ' (fun _ ↦ False) c.m0 st2.data
        b.1 b.2 := by
      intro b hb
      obtain ⟨hmap, hnw, hall⟩ := hha b hb
      refine ⟨hmap, hnw, fun i hi ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hall i hi
      refine ⟨?_, h2, fun hs ↦ ?_⟩
      · rcases h1 with h | h | h
        · exact .inl h
        · exact .inr (.inl (isNone_of_kept hk01 h))
        · exact h.elim
      · obtain ⟨hm0, hno, -⟩ := out_window H.toHFrame hr1 hs h3
        rcases h1 with h | h | h
        · exact hno h
        · exact not_isNone_of_isSome (hk01 _ hm0) h
        · exact h
    refine ⟨⟨rc_frame hA rfl hA.wf.mapped chg, fun a h ↦ h.out,
      fun r b n hb i hi ↦ RcIns.apart hb hi, hkr, fun r hr ↦ hrt.1.1 r hr⟩,
      (fun _ h ↦ by cases h), fresh2_none (by decide), (fun q hq ↦ by cases hq), fun q hq ↦ ?_,
      fun a ha ↦ .inl (covered_all (gC_gok [] [] resErr _ _) ok_entryErr.2.2.1
        (ha.elim id False.elim)),
      hgh, hdf2, hcap, σ', eb, ⟨fun p _ ↦ (hk01.trans hkr) p, hrt.2.1, hrt.2.2.1, fun p hp ↦ ?_,
        fun p ho ↦ ?_, hrt.2.2.2.2.2⟩, ?_, fun b ↦ ?_, hfresh,
        (HoleKept.of_sameOutside hw01 fun p hp ↦ mapped_byte H.frame.mapped hp).trans hhk2, ?_,
        htag ?_⟩
    · -- the bound of the lookup's alignment
      rw [show afterErr.bounds = [alignFact 4 16] from rfl, List.mem_singleton] at hq
      subst hq
      exact lk_bound H (Env.base_eq (by rw [regions_rs (k := k) rfl, hgh.lk]; rfl))
    · -- memory: the call's writes, the walk's in the frame
      refine (hrt.2.2.2.1 p fun h ↦ hp ?_).trans (hw01 p fun hf ↦
        hp (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hf))))))
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inr (Or.inr (scratch_W H.toHFrame hr1 h))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (inE p h)))))
      · exact Or.inr (Or.inr (Or.inr (isNone_of_kept hk01 h)))
    · -- the runtime's new memory: none of the error
      rcases hrt.2.2.2.2.1 p ho with h | h | h
      · exact .inl h
      · exact .inr (.inl (isNone_of_kept hk01 h))
      · exact absurd ho (hno' p ⟨_, List.mem_singleton_self _, h⟩)
    · -- the machine, held under the runtime after the call
      refine (H1.agree hkr fun p hp ↦ hPc.toSegOn.foot_same hrt hp (hG p hp)).of_rt
        (fun b hb ↦ (hls b).2 (.inl ⟨hb, fun h ↦ by cases h⟩)) fun p hp ho ↦ ?_
      rcases hrt.2.2.2.2.1 p ho with h | h | h
      · exact h
      · exact absurd h (not_isNone_of_isSome (hPc.toSegOn.foot hp).2.2)
      · exact absurd h (hG p hp)
    · -- the live blocks: the segment's and the error's
      rw [tableNew_self, List.append_nil, hls b]
      constructor
      · rintro (⟨hσ, -⟩ | he)
        · by_cases hb : b ∈ c.h.blocks
          · exact .inr (List.mem_append_left _ hb)
          · exact .inl ⟨hσ, hb⟩
        · exact .inr (List.mem_append_right _ he)
      · rintro (⟨hσ, -⟩ | hb)
        · exact .inl ⟨hσ, fun h ↦ by cases h⟩
        · rcases List.mem_append.1 hb with hb | hb
          · exact .inl ⟨(H.on.held.live b hb).1, fun h ↦ by cases h⟩
          · exact .inr hb
    · -- the error at `192(%rsp)`
      refine ⟨cap, ptr, 6, 0, 0, hcapW, hlt, hptr, htag fun i _ ↦ addr_add _ 24 i,
        fun h ↦ absurd h (by decide), ?_⟩
      rcases heb with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> simp [hc]
    · -- the tag at `216(%rsp)`
      intro i _
      rw [addr_add c.R 216 i, addr_add c.R 192 (24 + i), show 216 + i = 192 + (24 + i) by omega]
  · intro st2 h2
    rcases h2 with h2 | h2
    · exact (err_exit hp hR hI hq H h2).monoR fun _ h ↦ .inl h
    · exact .done _ (.inr h2)

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
