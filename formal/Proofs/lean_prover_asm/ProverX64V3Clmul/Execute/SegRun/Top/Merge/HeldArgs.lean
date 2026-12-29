module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.StepsB
public import ProverX64V3Clmul.Execute.SegRun.Args.ContractAbort

/-!
# `Prediction::args(b)`'s call in `merge`'s check of the next segment's first frame (x86-64)

`held_wrong_or_missing` calls `Prediction::args` at `2542`, its result (the 32 bytes of a hash map's
header) at the frame's bytes `1024` to `1055`. The call's precondition from `HeadB`
(`HeadB.argsPre`), and `HeadB` after it with the map's block among the function's
(`HeadB.argsPost`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Cell)

open ProverAsm.Runtime.HashTable (RawTable)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg segmentCount predArgs)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverAsm.Commit.X64 (InRange.exists inRange_sub)

open ProverX64V3Clmul.Execute.SegRun.Args (ArgsPreAbort ArgsPost ArgsArea argsFrame argBytes
  cellTableBlock SeedTableAt emptyTableLabel emptyGroupLabel)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {σ : RtState}
  {tb : Option GPowHdr} {m : MachineData}

/-- A byte of a field of the frame is one of the frame's. -/
private theorem frame_sub {o k : Nat} (h : o + k ≤ 2440) {x : BitVec 64}
    (hx : InRange (c.R + BitVec.ofNat 64 o) k x) : ∃ i < k, x = c.R + BitVec.ofNat 64 (o + i) ∧
      InRange c.R 2440 x := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hx
  refine ⟨i, hi, by rw [BitVec.add_assoc, ← BitVec.ofNat_add], ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_off0 (by omega)

/-- The frame's bytes below the return address's are the call's scratch stack. -/
private theorem frame_scr {lv : List Region} {d : DataMem} (h : Sofar c σ lv tb d) {x : BitVec 64}
    (hx : InRange c.R 2440 x) : scratch c.m0 (c.S + segRunFrame) x := by
  obtain ⟨hsb, -, hR, h1, -⟩ := h.toNats
  have hn := segRunFrame_eq
  exact inRange_sub (b := c.sb) hx (by rw [hsb, hR]; omega) (by rw [hsb, hR]; omega)

/-- An environment's area as `Prediction::args` takes it. -/
private theorem argsArea_of {S' : Nat} (hS : S' + argsFrame = c.S + WalkMem.walkFrame)
    (hrsp : rspOf m = c.R - 8#64) {a : BitVec 64} {k : Nat} (h : Area c σ m.dmem a k) :
    ArgsArea S' σ m a k := by
  refine ⟨h.1, h.2.1, fun i hi hs ↦ h.2.2.1 i hi ?_, h.2.2.2⟩
  rw [hS] at hs
  exact scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet hrsp hs))

/-- **`Prediction::args(b)`'s precondition** at its call in `merge` (RSP `R - 8`, the result at the
frame's `1024`, the prediction at `328`, segment `j`'s end in RDX), from `HeadB`. -/
theorem HeadB.argsPre [ObPin] (hL : Layout c) (hH : HeadB c s t yp p n j es' bl own xb σ tb m.dmem)
    (hj : j < segmentCount n c.threads) {S' : Nat}
    (hS : S' + argsFrame = c.S + WalkMem.walkFrame) (hdf : m.df = false)
    (hrsp : rspOf m = c.R - 8#64) (hrdi : reg m .rdi = c.R + 1024#64)
    (hrsi : reg m .rsi = c.R + 328#64) (hrdx : (reg m .rdx).toNat = bnd n c.threads j) :
    ∃ hc hd ha, ArgsPreAbort c.rt S' σ p hc hd ha m := by
  have hso := hH.sofar
  obtain ⟨hc, hd, ha, hP, hA, -, -, hao, -⟩ := hH.pred
  obtain ⟨-, hR8, hR, h1, h2⟩ := hso.toNats
  have hn := segRunFrame_eq
  have hal := hL.align
  unfold NoWrap at h2
  have e1024 : (c.R + 1024#64).toNat = c.R.toNat + 1024 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have e328 : (c.R + 328#64).toNat = c.R.toNat + 328 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have hres : ∀ x, InRange (c.R + 1024#64) 32 x → InRange c.R 2440 x := fun x hx ↦
    let ⟨_, _, _, h⟩ := frame_sub (c := c) (o := 1024) (by decide) hx
    h
  have h2448 : ∀ x, InRange c.R 2440 x → InRange c.R 2448 x := fun x hx ↦ by
    unfold InRange at hx ⊢
    omega
  have hstk : ∀ x, InRange c.R 2440 x → scratchRet c.m0 (c.S + segRunFrame) x := fun x hx ↦
    hso.frame_stack (hso.frame_hi (h2448 x hx))
  -- the arguments' bytes are a live block's
  have harg : ∀ i < argBytes * p.args.length, Safe c σ m.dmem (ha.ptr + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      have hb : argBytes = 48 := rfl
      rw [hb] at hi
      obtain ⟨r, hr, hin⟩ := vec_elem_in (size := 48) (i := i / 48) (j := i % 48) hA.hdr
        (by omega) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at hin
      exact hso.live_safe (hH.ownLive r (List.mem_append_left _ (hao hr))).1 hin
  have hargW : NoWrap ha.ptr (argBytes * p.args.length) := by
    have hb : argBytes = 48 := rfl
    have hlen : p.args.length ≤ ha.cap.toNat := by have := hA.hdr.2.2.2; omega
    unfold NoWrap
    rw [hb]
    by_cases h0 : ha.cap = 0
    · rw [h0] at hlen
      have e0 : p.args.length = 0 := by simpa using hlen
      have := ha.ptr.isLt
      rw [e0]
      omega
    · have hm : (ha.ptr, 48 * ha.cap.toNat) ∈ ha.block 48 := by
        unfold VecHdr.block
        rw [ite_eq_right h0]
        exact List.mem_singleton_self _
      have hw : NoWrap ha.ptr (48 * ha.cap.toNat) :=
        (hso.apart.2.2 _ (hH.ownLive _ (List.mem_append_left _ (hao hm))).1).2.1
      unfold NoWrap at hw
      omega
  -- the result's bytes are apart from every constant
  have hout : ∀ (a : BitVec 64) (k : Nat), 0 < k → Area c σ m.dmem a k →
      Apart (c.R + 1024#64) 32 a k := fun a k hk h ↦
    apart_of_inRange (by decide) hk fun x hx hx' ↦ (h.safe hx').2 (hstk x (hres x hx))
  refine ⟨hc, hd, ha, ?_⟩
  exact {
    rt := by rw [hS]; exact hso.rtPre_callee hrsp
    df := hdf
    align := by rw [hrsp, hR8]; omega
    pred := by rw [hrsi]; exact hP
    args := by
      rw [hrsi, BitVec.add_assoc, show (328#64 + 56#64 : BitVec 64) = 384#64 from rfl]
      exact hA
    predArea := by
      rw [hrsi]
      refine ⟨fun i hi ↦ ?_, ?_, fun i hi hs ↦ ?_, fun i hi ho ↦ ?_⟩
      · obtain ⟨-, -, -, h⟩ := frame_sub (c := c) (o := 328) (k := predBytes) (by decide)
          (inRange_off0 hi)
        exact hso.stack_mapped (hstk _ h)
      · unfold NoWrap
        rw [e328, show predBytes = 96 from rfl]
        omega
      · obtain ⟨-, -, -, h⟩ := frame_sub (c := c) (o := 328) (k := predBytes) (by decide)
          (inRange_off0 hi)
        rw [hS] at hs
        exact hso.not_callStk (h2448 _ h) (c.callStk_of_scratchRet hrsp hs)
      · obtain ⟨-, -, -, h⟩ := frame_sub (c := c) (o := 328) (k := predBytes) (by decide)
          (inRange_off0 hi)
        exact (hso.stack_good (hstk _ h)).1 ho
    argsArea := ⟨fun i hi ↦ (harg i hi).1.2, hargW, fun i hi hs ↦ by
      rw [hS] at hs
      exact (harg i hi).2 (scratchRet_of_scratch
        (c.call_scratch (c.callStk_of_scratchRet hrsp hs))), fun i hi ↦ (harg i hi).1.1⟩
    out := by
      rw [hrdi]
      exact fun i hi ↦ hso.stack_mapped (hstk _ (hres _ (inRange_off0 hi)))
    outNoWrap := by
      rw [hrdi]
      unfold NoWrap
      rw [e1024]
      omega
    outStack := by
      rw [hrdi, hS]
      exact apart_of_inRange (by decide) (Nat.succ_pos _) fun x hx hx' ↦
        hso.not_callStk (h2448 x (hres x hx)) (c.callStk_of_scratchRet hrsp hx')
    outOwn := by
      rw [hrdi]
      rintro x ⟨r, hr, hx⟩ ho
      rw [List.mem_singleton] at hr
      subst hr
      exact (hso.stack_good (hstk x (hres x hx))).1 ho
    hole := fun x hx ↦ hso.hole x hx (hL.hole x hx)
    outGot := by
      rw [hrdi]
      exact fun l hl i hi hx ↦
        (hso.wOk _ (.inl (frame_scr hso (hres _ hx)))).2.2.2.1 l hl i hi rfl
    outPred := by
      rw [hrdi, hrsi]
      unfold Apart
      rw [e1024, e328, show predBytes = 96 from rfl]
      omega
    outArgs := by
      rw [hrdi]
      exact fun i hi hx ↦ (harg i hi).2 (hstk _ (hres _ hx))
    table := argsArea_of hS hrsp hH.env.2.table
    tableWords := hH.env.2.tableWords
    outTable := by rw [hrdi]; exact hout _ _ (by decide) hH.env.2.table
    consts := fun q hq ↦ by
      obtain ⟨h1, h2, h3⟩ := hH.env.2.consts q hq
      exact ⟨argsArea_of hS hrsp h1, h2, h3, by rw [hrdi]; exact hout _ _ (by decide) h1⟩
    groupPool := hH.env.2.groupPool
    cursors := hH.setup.1
    k2 := by rw [hrdx]; exact two_le_bnd hj
    nodup := hH.fit.2.1
    fits := by rw [hrdx]; exact hH.fit.2.2 _ (bnd_mem hj) }

/-- **`HeadB` after `Prediction::args(b)`** (memory `m'`): the frame kept but the result's bytes, the
map of segment `j`'s end there (`SeedTableAt`), its block `mb` the function's, live and off
everything the function reads; no block for hashbrown's static empty table. -/
theorem HeadB.argsPost [ObPin] (hL : Layout c) (hH : HeadB c s t yp p n j es' bl own xb σ tb m.dmem)
    {S' : Nat} (hS : S' + argsFrame = c.S + WalkMem.walkFrame) {m' : MachineData}
    (hrsp : rspOf m = c.R - 8#64) (hrdi : reg m .rdi = c.R + 1024#64)
    (hrdx : (reg m .rdx).toNat = bnd n c.threads j) (hpost : ArgsPost c.rt S' σ p m m') :
    ∃ (σ' : RtState) (mb : List Region) (ctrl : BitVec 64) (T : RawTable Nat Cell),
      HeadB c s t yp p n j es' bl own (xb ++ mb) σ' tb m'.dmem ∧ m'.df = false ∧
      Step c σ m.dmem σ' m'.dmem ∧ RtPost c.rt (c.S + WalkMem.walkFrame) σ σ'
        (InRange (c.R + 1024#64) 32) m m' ∧
      (∀ u, u < 2448 → (u < 1024 ∨ 1056 ≤ u) →
        m'.dmem.get? (c.R + BitVec.ofNat 64 u) = m.dmem.get? (c.R + BitVec.ofNat 64 u)) ∧
      SeedTableAt m'.dmem (c.R + 1024#64) ctrl T (seedMap (predArgs p (bnd n c.threads j))) ∧
      ((T.mask = 0 ∧ T.items = 0 ∧ ctrl = addrOf emptyGroupLabel ∧ mb = []) ∨
        (3 ≤ T.mask ∧ mb = [cellTableBlock ctrl T.mask])) ∧
      ∀ b ∈ mb, b ∈ σ'.live ∧ b ∉ σ.live ∧ ∀ x, InRange b.1 b.2 x → XbOff c tb x := by
  have hso := hH.sofar
  obtain ⟨σ', ctrl, T, hpost, hdf', hhole, hgift, hseed, hblk⟩ := hpost
  rw [hS, hrdi] at hpost
  rw [hrdi, hrdx] at hseed
  rw [hS] at hblk
  have hres : ∀ x, InRange (c.R + 1024#64) 32 x → InRange c.R 2440 x := fun x hx ↦
    let ⟨_, _, _, h⟩ := frame_sub (c := c) (o := 1024) (by decide) hx
    h
  have h2448 : ∀ x, InRange c.R 2440 x → InRange c.R 2448 x := fun x hx ↦ by
    unfold InRange at hx ⊢
    omega
  -- the result's block, new and live
  obtain ⟨mb, hmb, hlive, hnb⟩ : ∃ mb : List Region,
      ((T.mask = 0 ∧ T.items = 0 ∧ ctrl = addrOf emptyGroupLabel ∧ mb = []) ∨
        (3 ≤ T.mask ∧ mb = [cellTableBlock ctrl T.mask])) ∧ σ'.live.Perm (mb ++ σ.live) ∧
      ∀ b ∈ mb, Handed (c.S + WalkMem.walkFrame) σ σ' (fun _ ↦ False) m m' b.1 b.2 := by
    rcases hblk with ⟨h1, h2, h3, hl⟩ | ⟨h3, hl, hh⟩
    · exact ⟨[], .inl ⟨h1, h2, h3, rfl⟩, hl, fun b hb ↦ absurd hb List.not_mem_nil⟩
    · refine ⟨[cellTableBlock ctrl T.mask], .inr ⟨h3, rfl⟩, hl, fun b hb ↦ ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      exact hh
  have hnew : ∀ b ∈ mb, ∀ x, InRange b.1 b.2 x → σ.own x ∨ (m.dmem.get? x).isNone :=
    fun b hb x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := InRange.exists hx
      exact ((hnb b hb).2.2 i hi).1.elim .inl fun h ↦ h.elim .inr False.elim
  have hstep : Step c σ m.dmem σ' m'.dmem := by
    refine ⟨fun x hx ↦ hpost.1.2 x fun h ↦ h.elim hx id, fun x hx ↦ hpost.2.2.2.1 x fun h ↦ ?_, hgift, fun x hx ↦ ?_,
      fun x hx hnx ↦ ?_, hpost.2.2.2.2.2.2⟩
    · rcases h with h | h | h | h
      · exact hx.1.1 h
      · exact hx.2 (scratchRet_of_scratch (scratch_callee hrsp h))
      · exact hx.2 (hso.frame_stack (hso.frame_hi (h2448 x (hres x h))))
      · exact isSome_isNone hx.1.2 h
    · exact hlive.mem_iff.2 (List.mem_append_right _ hx)
    · have hpos := (hpost.2.2.1.2.2 x hx).2.2.2.2.1
      rcases List.mem_append.mp (hlive.mem_iff.1 hx) with hx | hx
      · exact ⟨hpos, hnew x hx⟩
      · exact absurd hx hnx
  have hfr : ∀ u, u < 2448 → (u < 1024 ∨ 1056 ≤ u) →
      m'.dmem.get? (c.R + BitVec.ofNat 64 u) = m.dmem.get? (c.R + BitVec.ofNat 64 u) :=
    fun u hu hu' ↦ hpost.2.2.2.1 _ fun h ↦ by
      have hR : InRange c.R 2448 (c.R + BitVec.ofNat 64 u) := inRange_off0 hu
      have hg := hso.stack_good (hso.frame_stack (hso.frame_hi hR))
      rcases h with h | h | h | h
      · exact hg.1 h
      · exact hso.not_callStk hR (c.callStk_of_scratchRet hrsp (scratchRet_of_scratch h))
      · obtain ⟨i, hi, e, -⟩ := frame_sub (c := c) (o := 1024) (by decide) h
        have e' := congrArg BitVec.toNat (add_left_cancel e)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at e'
        omega
      · exact isSome_isNone hg.2 h
  have hsoX : Sofar c σ' (mb ++ (xb ++ (bl ++ own))) tb m'.dmem :=
    hso.call rfl (fun x hx ↦ scratch_callee hrsp hx)
      (fun x hx ↦ .inl (frame_scr hso (hres x hx))) hH.env.1.table.1 hpost hgift hhole hnb
      fun x ↦ by rw [hlive.mem_iff, List.mem_append]
  have hml : ∀ b ∈ mb, b ∈ σ'.live := fun b hb ↦
    hlive.mem_iff.2 (List.mem_append_left _ hb)
  have hpos : ∀ b ∈ mb, 0 < b.2 := fun b hb ↦ (hpost.2.2.1.2.2 b (hml b hb)).2.2.2.2.1
  refine ⟨σ', mb, ctrl, T, hH.of_step hL hstep hfr hsoX (fun b hb ↦ ⟨hml b hb, hpos b hb⟩)
    ⟨fun b hb ↦ (hnb b hb).2.1, ?_⟩ (fun b hb ↦ ⟨hpos b hb, hnew b hb⟩), hdf', hstep, hpost, hfr,
    hseed, hmb, fun b hb ↦ ⟨hml b hb, fun hl ↦ ?_, fun x hx ↦ ?_⟩⟩
  · rcases hmb with ⟨-, -, -, rfl⟩ | ⟨-, rfl⟩
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
  · -- a block live before holds data memory, none of it the runtime's
    have h0 : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_off0 (hpos b hb)
    have hs := hso.live_safe hl h0
    exact (hnew b hb _ h0).elim hs.1.1 fun hn ↦ isSome_isNone hs.1.2 hn
  · have bad : Safe c σ m.dmem x → False := fun hs ↦
      (hnew b hb x hx).elim hs.1.1 fun hn ↦ isSome_isNone hs.1.2 hn
    exact ⟨fun h ↦ bad (RunFoot.safe hL hso hH.env.1 h), fun h ↦ bad (ArgsFoot.safe hH.env.2 h),
      fun h ↦ bad (hH.env.1.kit_safe (.inl h)), fun h ↦ bad (hH.env.1.kit_safe (.inr h))⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
