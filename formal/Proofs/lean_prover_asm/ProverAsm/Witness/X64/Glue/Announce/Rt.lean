module

public import ProverAsm.Witness.X64.Glue.Announce.Pre

/-!
# The runtime along the announce fragment

The fragment's memory falls in three parts: the stack and the frame (`Near`), the bytes the runtime owned at the
entry or that were not data memory then (`Old`: the proof's block is one of these), and the rest, which the
fragment never writes.

- `RtB x σ' h d`: the runtime at `σ'` in `d`, the pool set up, memory changed from the entry only in `Chg`, the
  runtime owning only `Old` bytes, and the proof's `Vec` (capacity and pointer `h`) its block, if any, the only live
  block new since the entry, of `Old` bytes;
- `RtB.keep`: across a change of memory in `Near` bytes or the proof's block;
- `RtB.reserve_pre`, `RtB.reserve_post`: across `do_reserve_and_handle` on the proof's `Vec`, called with RSP the
  frame's base.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverAsm.Transcript.X64Tier (not_inRange_of_apart apart_of_bytes inRange_add InRange.exists none_of_kept
  VecHdr.pos_of_mem)

@[expose] public section

section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.near_not_old (hx : Ok x) {a : BitVec 64} (h : Near x a) : ¬ Old x a := fun ho ↦
  ho.elim (hx.near_not_own h) (hx.near_not_unm h)

theorem Ok.frag_near (hx : Ok x) {a : BitVec 64} (h : InFrag x.m0 2888 a) : Near x a := by
  rw [hx.ff.inFrag_iff] at h
  rw [Near, hx.big_iff]
  have := hx.S8
  simp only [Ctx.r0] at *
  omega

omit [Kraken.Labels] in
theorem far_not_old {a : BitVec 64} (h : Far x a) : ¬ Old x a := fun ho ↦ by
  rcases ho with ho | ho
  · exact h.2.1 ho
  · exact unm_far ho h

omit [Kraken.Labels] in
theorem far_not_near {a : BitVec 64} (h : Far x a) : ¬ Near x a := h.1

omit [Kraken.Labels] in
theorem Ok.old_chg {a : BitVec 64} (h : Old x a) : Chg x a := .inr h

theorem Ok.old_not_pool (hx : Ok x) {a : BitVec 64} (h : PoolAll x.T x.pool x.wp x.cell x.sc x.m0.dmem a) :
    ¬ Old x a := fun ho ↦ hx.pool_not_chg h (.inr ho)

/-- A byte of the callee's stack, entered at the frame's base with `x.Sr` or `duplexStack` bytes, is near and
on the stack below the frame. -/
theorem Ok.callee_near (hx : Ok x) {Sc : Nat} (hSc : Sc + 8 ≤ x.S) {d : MachineData}
    (hd : rspOf d = fragBase x.m0) {a : BitVec 64} (h : scratchRet d Sc a) :
    scratchRet x.m0 x.S a := callee_scratchRet hx.stk hSc hd h

theorem Ok.scratchRet_near (hx : Ok x) {a : BitVec 64} (h : scratchRet x.m0 x.S a) : Near x a := by
  have h0 := hx.r0
  have hs := hx.stk.2.1
  unfold scratchRet at h
  rw [inRange_iff (by rw [hx.big_toNat]; simp only [Ctx.r0] at *; omega), hx.big_toNat] at h
  rw [Near, hx.big_iff]
  simp only [Ctx.r0] at *
  omega

/-- A byte of the callee's stack is the fragment's outer memory. -/
theorem Ok.callee_out (hx : Ok x) {Sc : Nat} (hSc : Sc + 8 ≤ x.S) {d : MachineData}
    (hd : rspOf d = fragBase x.m0) {a : BitVec 64} (h : scratch d Sc a) : x.Out a :=
  .inr (callee_scratch hx.stk hSc hd h).1

/-! ## `RtB` -/

/-- At the entry: the runtime at `x.σ`, the proof's `Vec` empty. -/
theorem Ok.rtB0 (hx : Ok x) : RtB x x.σ ⟨0, 1⟩ x.m0 := by
  have hrt := hx.rtPre
  refine ⟨⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩, hx.poolReady, fun _ _ ↦ rfl, fun _ h ↦ .inl h,
    fun b ↦ ?_, fun b hb ↦ by simp [VecHdr.block] at hb⟩
  simp [VecHdr.block]

/-- A byte of the proof's block is not near. -/
theorem RtB.blk_not_near (hx : Ok x) {σ' : RtState} {h : VecHdr} {d : MachineData} (hr : RtB x σ' h d)
    {b : BitVec 64 × Nat} (hb : b ∈ h.block 1) {i : Nat} (hi : i < b.2) :
    ¬ Near x (b.1 + BitVec.ofNat 64 i) := fun hn ↦ hx.near_not_old hn ((hr.2.2.2.2.2 b hb).2 i hi)

/-- The proof's block is live at `σ'`. -/
theorem RtB.blk_live {σ' : RtState} {h : VecHdr} {d : MachineData} (hr : RtB x σ' h d)
    {b : BitVec 64 × Nat} (hb : b ∈ h.block 1) : b ∈ σ'.live :=
  (hr.2.2.2.2.1 b).mpr (.inr hb)

/-- **The runtime stays** across a change of memory in near bytes or the proof's block. -/
theorem RtB.keep (hx : Ok x) {σ' : RtState} {h : VecHdr} {d d' : MachineData} (hr : RtB x σ' h d)
    (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → Near x a ∨ ProverAsm.Statement.TranscriptTier.InRegions (h.block 1) a) : RtB x σ' h d' := by
  obtain ⟨hrt, hpool, hchg, hown, hsw, hblk⟩ := hr
  have hbo : ∀ a, ProverAsm.Statement.TranscriptTier.InRegions (h.block 1) a → Old x a := fun a ⟨b, hb, ha⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := InRange.exists ha
    exact (hblk b hb).2 i hi
  have hbl : ∀ b ∈ h.block 1, b ∈ σ'.live := fun b hb ↦ (hsw b).mpr (.inr hb)
  refine ⟨rtAt_keep hrt hk hs (fun p ho hp ↦ ?_) (fun l hl i hi hp ↦ ?_),
    poolReady_keep hpool hk hs (fun p hp hp' ↦ ?_) (fun i hi h0 ↦ (hpool.2.2.2 i hi).2.1 h0)
      (fun _ _ _ _ h ↦ h),
    fun p hp ↦ (hs p fun hr ↦ hp ?_).trans (hchg p hp), hown, hsw, hblk⟩
  · rcases hR p hp with hn | hb
    · exact hx.near_not_old hn (hown p ho)
    · obtain ⟨b, hb, hin⟩ := hb
      obtain ⟨j, hj, rfl⟩ := InRange.exists hin
      exact hrt.2.1.1 b (hbl b hb) j hj ho
  · rcases hR _ hp with hn | hb
    · exact hx.near_not_got hl hi hn
    · obtain ⟨b, hb, hin⟩ := hb
      exact hrt.2.2.2.1 b (hbl b hb) l hl i hi hin
  · have hp0 := hx.poolAll_of hchg hp
    rcases hR p hp' with hn | hb
    · exact hx.near_not_pool hp0 hn
    · exact hx.old_not_pool hp0 (hbo p hb)
  · rcases hR p hr with hn | hb
    · exact .inl hn
    · exact .inr (hbo p hb)


/-- A byte of the frame's `n` bytes from offset `o` is near. -/
theorem Ok.frame_near (hx : Ok x) {o n : Nat} (hon : o + n ≤ 2888) {p : BitVec 64}
    (h : InRange (frameAt x.m0 o) n p) : Near x p := by
  have h0 := hx.r0
  have hS := hx.S8
  simp only [Ctx.r0] at h0
  have hf : (frameAt x.m0 o).toNat = (rspOf x.m0).toNat + o := by
    unfold frameAt ProverAsm.Statement.Commit.off
    exact toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [hf]; omega), hf] at h
  rw [Near, hx.big_iff]
  simp only [Ctx.r0]
  omega

/-- A byte of the stack of a callee entered at the frame's base is near. -/
theorem Ok.calleeRet_near (hx : Ok x) {Sc : Nat} (hSc : Sc + 8 ≤ x.S) {d : MachineData}
    (hd : rspOf d = fragBase x.m0) {p : BitVec 64} (h : scratchRet d Sc p) : Near x p :=
  hx.scratchRet_near (hx.callee_near hSc hd h)

theorem Ok.callee_near' (hx : Ok x) {Sc : Nat} (hSc : Sc + 8 ≤ x.S) {d : MachineData}
    (hd : rspOf d = fragBase x.m0) {p : BitVec 64} (h : scratch d Sc p) : Near x p := by
  refine hx.calleeRet_near hSc hd ?_
  unfold scratch at h
  unfold scratchRet
  exact ProverAsm.Transcript.X64Tier.InRange.mono h (by omega)

omit [Kraken.Labels] in
/-- A `Vec`'s blocks: none or one. -/
theorem vec_block (h : VecHdr) : h.block 1 = [] ∨ ∃ b, h.block 1 = [b] := by
  unfold VecHdr.block
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

omit [Kraken.Labels] in
/-- Two regions apart and a `Vec`'s blocks apart from both are disjoint. -/
theorem disj_vec {a s : Region} {bl : List Region} (hbl : bl = [] ∨ ∃ b, bl = [b]) (ha : NoWrap a.1 a.2)
    (hs : NoWrap s.1 s.2) (has : Apart a.1 a.2 s.1 s.2)
    (hb : ∀ b ∈ bl, NoWrap b.1 b.2 ∧ Apart a.1 a.2 b.1 b.2 ∧ Apart s.1 s.2 b.1 b.2) :
    ProverAsm.Statement.TranscriptTier.Disjoint (a :: s :: bl) := by
  rcases hbl with rfl | ⟨b, rfl⟩
  · exact ⟨by simp [ha, hs], by simp [has]⟩
  · obtain ⟨h1, h2, h3⟩ := hb b (List.mem_singleton_self _)
    exact ⟨by simp [ha, hs, h1], by simp [has, h2, h3]⟩

omit [Kraken.Labels] in
/-- Two distinct blocks of pairwise apart ones are apart. -/
theorem pairwise_apart : ∀ {l : List (BitVec 64 × Nat)}, l.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Apart a.1 a.2 b.1 b.2
  | [], _, a, ha, _, _, _ => absurd ha List.not_mem_nil
  | c :: l, h, a, ha, b, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hne
    · rw [ha']; exact h.1 b hb'
    · rw [hb']; exact ProverAsm.Transcript.X64Tier.Apart.symm (h.1 a ha')
    · exact pairwise_apart h.2 a ha' b hb' hne

/-- **`do_reserve_and_handle`'s precondition** on the proof's `Vec` at `1200(%rsp)`, called with RSP the frame's
base. -/
theorem RtB.reserve_pre (hx : Ok x) {σ' : RtState} {h : VecHdr} {bs : List UInt8} {d : MachineData}
    (hr : RtB x σ' h d) (hk : Kept x.m0.dmem d.dmem) (hdf : d.df = false) (hrsp : rspOf d = fragBase x.m0)
    (hrdi : reg d .rdi = frameAt x.m0 1200) (hrsi : (reg d .rsi).toNat = bs.length)
    (hv : BytesVecAt σ' d.dmem (frameAt x.m0 1200) h bs) : ReservePre x.rt x.Sr σ' h bs d := by
  have hlv : ∀ b ∈ h.block 1, b ∈ σ'.live := fun b hb ↦ hr.blk_live hb
  obtain ⟨hrt, -, -, hown, -, hblk⟩ := hr
  have hr0 := hx.r0
  have hsr := hx.sr
  have hS := hx.S8
  have hfb : (fragBase x.m0).toNat = x.r0.toNat - 8 := fragBase_toNat (by simp only [Ctx.r0] at *; omega)
  have hfa : (frameAt x.m0 1200).toNat = x.r0.toNat + 1200 := by
    unfold frameAt ProverAsm.Statement.Commit.off; exact toNat_add_ofNat _ _ (by simp only [Ctx.r0] at *; omega)
  have hst : (rspOf d - BitVec.ofNat 64 x.Sr).toNat = x.r0.toNat - 8 - x.Sr := by
    rw [sub_toNat (by rw [hrsp, hfb]; simp only [Ctx.r0] at *; omega), hrsp, hfb]
  -- a block byte is not near, so in neither the `Vec` nor the stack
  have hbn : ∀ b ∈ h.block 1, NoWrap b.1 b.2 ∧ 0 < b.2 ∧ ∀ i < b.2, ¬ Near x (b.1 + BitVec.ofNat 64 i) :=
    fun b hb ↦ ⟨(hrt.2.1.2.2 b (hlv b hb)).2.1, VecHdr.pos_of_mem hb (by decide),
      fun i hi hn ↦ hx.near_not_old hn ((hblk b hb).2 i hi)⟩
  dsimp only [ReservePre]
  rw [hrdi]
  refine ⟨hdf, callee_rtPre hx.rtPre hsr hrsp hk hrt.1 hrt.2.1 hrt.2.2 hown, hv, hrsi, ?_, fun p ⟨q, hq, hp⟩ ho ↦ ?_⟩
  · refine disj_vec (vec_block h) (by simp only [NoWrap, hfa, vecSize]; omega)
      (by unfold stackRegion NoWrap; rw [hst]; omega)
      (by unfold stackRegion Apart; rw [hfa, hst]; omega) fun b hb ↦ ?_
    have hb := hbn b hb
    refine ⟨hb.1, (apart_of_bytes hb.2.1 (by decide) hb.1 fun i hi hin ↦
      hb.2.2 i hi (hx.frame_near (o := 1200) (n := 24) (by decide) hin)).symm,
      (apart_of_bytes hb.2.1 (by unfold stackRegion; omega) hb.1 fun i hi hin ↦ hb.2.2 i hi ?_).symm⟩
    exact hx.calleeRet_near hsr hrsp hin
  · simp only [List.mem_singleton] at hq
    subst hq
    exact hx.near_not_old (hx.frame_near (o := 1200) (n := 24) (by decide) hp) (hown p ho)

/-- **After `do_reserve_and_handle`** on the proof's `Vec`: the runtime at some `σ'`, the `Vec` at `h'` holding
the same bytes with room for `RDX` more, memory changed only in the `Vec`'s header, the callee's stack and `Old`
bytes. -/
theorem RtB.reserve_post (hx : Ok x) {σc : RtState} {h : VecHdr} {bs : List UInt8} {d d' : MachineData}
    (hr : RtB x σc h d) (hk : Kept x.m0.dmem d.dmem) (hrsp : rspOf d = fragBase x.m0)
    (hrdi : reg d .rdi = frameAt x.m0 1200) (hpost : ReservePost x.rt x.Sr σc h bs d d') :
    ∃ σ' h', RtB x σ' h' d' ∧ BytesVecAt σ' d'.dmem (frameAt x.m0 1200) h' bs ∧
      bs.length + (reg d .rdx).toNat ≤ h'.cap.toNat ∧ Saved d d' ∧ d'.df = false ∧
      SameOutside d.dmem d'.dmem (fun p ↦ InRange (frameAt x.m0 1200) 16 p ∨ scratch d x.Sr p ∨ Old x p) := by
  obtain ⟨σ', h', hrp, hv, hcap, hsw, hmv, hno, -, hdf⟩ := hpost
  rw [hrdi] at hrp hv hno
  obtain ⟨hsv, hinv, hla, hso, hown', hgot⟩ := hrp
  obtain ⟨hrt, hpool, hchg, hown, hsw0, hblk⟩ := hr
  have hbo : ∀ p, ProverAsm.Statement.TranscriptTier.InRegions (h.block 1) p → Old x p := fun p ⟨b, hb, hp⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    exact (hblk b hb).2 i hi
  have hnone : ∀ p, (d.dmem.get? p).isNone → Old x p := fun p hp ↦ .inr (none_of_kept hk hp)
  -- the footprint
  have hF : ∀ p, (σc.own p ∨ scratch d x.Sr p ∨ (InRange (frameAt x.m0 1200) 16 p ∨
      ProverAsm.Statement.TranscriptTier.InRegions (h.block 1) p) ∨ (d.dmem.get? p).isNone) →
      InRange (frameAt x.m0 1200) 16 p ∨ scratch d x.Sr p ∨ Old x p := by
    rintro p (h1 | h1 | (h1 | h1) | h1)
    · exact .inr (.inr (hown p h1))
    · exact .inr (.inl h1)
    · exact .inl h1
    · exact .inr (.inr (hbo p h1))
    · exact .inr (.inr (hnone p h1))
  have hso' := hso.mono fun p hp ↦ hF p hp
  have hnear : ∀ p, (InRange (frameAt x.m0 1200) 16 p ∨ scratch d x.Sr p ∨ Old x p) → Near x p ∨ Old x p := by
    rintro p (h1 | h1 | h1)
    · exact .inl (hx.frame_near (o := 1200) (n := 16) (by decide) h1)
    · exact .inl (hx.callee_near' hx.sr hrsp h1)
    · exact .inr h1
  -- the old block is not live at the entry, the scratches' lines are
  have hold : ∀ b ∈ h.block 1, b ∉ x.σ.live := fun b hb ↦ (hblk b hb).1
  refine ⟨σ', h', ⟨⟨hinv, hla, hgot⟩, ?_, fun p hp ↦ (hso' p fun hr ↦ hp ?_).trans (hchg p hp), ?_, ?_, ?_⟩,
    hv, hcap, hsv, hdf, hso'⟩
  · refine poolReady_keep hpool hsv.2 hso (fun p hp hF' ↦ ?_) (fun i hi h0 ↦ ?_) (fun i hi p hp ho ↦ ?_)
    · have hp0 := hx.poolAll_of hchg hp
      rcases hnear p (hF p hF') with hn | ho
      · exact hx.near_not_pool hp0 hn
      · exact hx.old_not_pool hp0 ho
    · have hl0 := (hx.poolReady.2.2.2 i hi).2.1 h0
      refine (hsw _).mpr (.inl ⟨(hpool.2.2.2 i hi).2.1 h0, fun hin ↦ hold _ hin hl0⟩)
    · have hcell : PoolAll x.T x.pool x.wp x.cell x.sc d.dmem p :=
        .inr (.inr (.inr (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_cons_self⟩, hp⟩))))
      have hp0 := hx.poolAll_of hchg hcell
      rcases hown' p ho with h1 | h1 | h1
      · exact h1
      · have := PoolReady.mapped hpool hcell
        rw [Option.isNone_iff_eq_none.mp h1] at this
        cases this
      · rcases h1 with h1 | h1
        · exact absurd (hx.frame_near (o := 1200) (n := 16) (by decide) h1) (hx.near_not_pool hp0)
        · exact absurd (hbo p h1) (hx.old_not_pool hp0)
  · rcases hnear p hr with h1 | h1
    · exact .inl h1
    · exact .inr h1
  · intro p ho
    rcases hown' p ho with h1 | h1 | h1
    · exact hown p h1
    · exact hnone p h1
    · rcases h1 with h1 | h1
      · exact absurd ho (hno p ⟨_, List.mem_singleton_self _,
          ProverAsm.Transcript.X64Tier.InRange.mono h1 (by show (16 : Nat) ≤ 24; omega)⟩)
      · exact hbo p h1
  · intro b
    rw [hsw b, hsw0 b]
    constructor
    · rintro (⟨⟨h1, -⟩ | h1, h2⟩ | h1)
      · exact .inl ⟨h1, List.not_mem_nil⟩
      · exact absurd h1 h2
      · exact .inr h1
    · rintro (⟨h1, -⟩ | h1)
      · exact .inl ⟨.inl ⟨h1, List.not_mem_nil⟩, fun hb ↦ hold b hb h1⟩
      · exact .inr h1
  · intro b hb
    rcases hmv with heq | hhd
    · rw [heq] at hb
      exact hblk b hb
    · obtain ⟨hmap, hnw, hby⟩ := hhd b hb
      have hpos : 0 < b.2 := VecHdr.pos_of_mem hb (by decide)
      refine ⟨fun hl ↦ ?_, fun i hi ↦ ?_⟩
      · have hlc : b ∈ σc.live := (hsw0 b).mpr (.inl ⟨hl, List.not_mem_nil⟩)
        rcases (hby 0 hpos).1 with h1 | h1 | h1
        · exact hrt.2.1.1 b hlc 0 hpos h1
        · have := (hrt.2.1.2.2 b hlc).1 0 hpos
          rw [Option.isNone_iff_eq_none.mp h1] at this
          cases this
        · obtain ⟨o, ho, hin⟩ := h1
          have hoc : o ∈ σc.live := (hsw0 o).mpr (.inr ho)
          by_cases hbo' : b = o
          · subst hbo'
            exact hold b ho hl
          · have hap := pairwise_apart hrt.2.1.2.1 _ hlc _ hoc hbo'
            have hbnw := (hrt.2.1.2.2 b hlc).2.1
            exact not_inRange_of_apart hap hbnw (hrt.2.1.2.2 o hoc).2.1 hpos hin
      · rcases (hby i hi).1 with h1 | h1 | h1
        · exact hown _ h1
        · exact hnone _ h1
        · exact hbo _ h1

end

end

end ProverAsm.Witness.X64.Glue.Announce
