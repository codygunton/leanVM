module

public import ProverAsm.Commit.X64.Ood.Entry.FromStart
public import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# The commitment's entry facts while the runtime already has some blocks

`drop_glue::<Trace>` frees the trace's blocks in `prove_execution` before the commitment. `Quiet` has no place for a
call that frees a live block. But the call is quiet for the state in which the runtime already has these blocks:
`lend σ bs`, `σ` that also owns the bytes of `bs` and does not show them as live.

- `lendRt`: the runtime whose invariant is `rt`'s, or `rt`'s for the state before the loan. It exists only to state the
  facts at `lend σ bs`; `CommitPre.swapRt` gives `rt` back after the call.
- `LendOff`: the blocks are live, and none of their bytes is one that the commitment's facts speak of.
- `commitPre_lend`, `oodStart_lend`: both facts at `lend σ bs`, from those at `σ`.
- `oodStart_quiet`: `OodStart` after a quiet piece, as `commitPre_quiet`.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement (TablesAt RodataSafe TlsIndexAt)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Transcript.X64Tier (inRange_add)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- **`σ` with the blocks `bs` already the runtime's.** -/
def lend (σ : RtState) (bs : List (BitVec 64 × Nat)) : RtState :=
  { σ with own := fun q ↦ σ.own q ∨ InRegions bs q, live := σ.live.filter fun b ↦ decide (b ∉ bs) }

/-- The runtime `rt` that also takes the states that lend `bs`. -/
def lendRt (rt : Runtime) (bs : List (BitVec 64 × Nat)) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := rt.Inv σ d ∨ ∃ r, σ = lend r bs ∧ rt.Inv r d
  inv_frame := by
    rintro σ d d' (h | ⟨r, rfl, h⟩) hd
    · exact .inl (rt.inv_frame σ d d' h hd)
    · exact .inr ⟨r, rfl, rt.inv_frame r d d' h fun p hp ↦ hd p (.inl hp)⟩
  inv_rec := by
    rintro σ d (h | ⟨r, rfl, h⟩) i hi ht
    · exact rt.inv_rec σ d h i hi ht
    · obtain ⟨h1, v, h2, h3, h4⟩ := rt.inv_rec r d h i hi ht
      exact ⟨fun q hq ↦ .inl (h1 q hq), v, h2, h3, fun hv ↦ ⟨fun q hq ↦ .inl ((h4 hv).1 q hq), (h4 hv).2⟩⟩
  inv_tls := by
    rintro σ σ' d (h | ⟨r, rfl, h⟩) (h' | ⟨r', rfl, h'⟩)
    · exact rt.inv_tls σ σ' d h h'
    · exact rt.inv_tls σ r' d h h'
    · exact rt.inv_tls r σ' d h h'
    · exact rt.inv_tls r r' d h h'

theorem mem_lend {σ : RtState} {bs : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} :
    b ∈ (lend σ bs).live ↔ b ∈ σ.live ∧ b ∉ bs := by simp [lend]

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {bs rs ro : List (BitVec 64 × Nat)}

/-- The GOT slot of `__errno_location`, the last clause of `CommitPre`. -/
theorem _root_.ProverAsm.Statement.Commit.X64.CommitPre.onceErrno {loc : CommitLoc} (h : CommitPre rt S σ T pool wp cell sc loc msg m) : OnceErrnoSlot S m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  exact h

/-- The runtime's part of `CommitPre` at another runtime, whose invariant holds. -/
theorem CommitPre.swapRt {rt' : Runtime} {loc : CommitLoc} (h : CommitPre rt' S σ T pool wp cell sc loc msg m)
    (hi : rt.Inv σ m.dmem) : CommitPre rt S σ T pool wp cell sc loc msg m := by
  obtain ⟨h1, h2, h3, ⟨h4, -, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, ⟨h4, hi, h5⟩, h6⟩

end

section
variable [Kraken.Labels]

/-- **The blocks `bs` can be lent at `m`**: they are live; and none of their bytes is in a worker's
scratch, one that the pool reads or its threads use, or one of what the commitment and `ood_sample` read, the GOT slot of `__errno_location` among them (`errno`). -/
structure LendOff (σ : RtState) (S T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K)
    (bs : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  live : ∀ b ∈ bs, b ∈ σ.live
  scratch : ∀ q, InRegions bs q → ¬ InRegions (sc.regions T) q
  shared : ∀ q, InRegions bs q → ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q)
  thread : 2 ≤ T → ∀ q, InRegions bs q → ¬ ThreadRo q
  reads : ∀ q, InRegions bs q → ¬ InRegions ((proveCommitLoc.msg m, 8 * msg.length) :: itR sc :: claimOnceSlot ::
    (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8) :: (commitConsts ++ oodRo)) q
  errno : ∀ q, InRegions bs q → ¬ InRange (gotAddr "__errno_location") 8 q

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {bs rs ro : List (BitVec 64 × Nat)}

/-- A lent block is off the frame. -/
theorem LendOff.frame (hb : LendOff σ S T pool wp cell sc msg bs m) (hla : LiveApart σ m.dmem)
    (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) {q : BitVec 64} (hq : InRegions bs q) :
    ¬ Fragment.InFrag m 2888 q := fun hf => by
  obtain ⟨b, hbs, hin⟩ := hq
  exact Fragment.not_apart (hla.2.2 b (hb.live b hbs)).2.1 hF.noWrap hin hf (hF.stackOffLive b (hb.live b hbs))

omit [Host] in
theorem liveApart_lend (hla : LiveApart σ m.dmem) (hl : ∀ b ∈ bs, b ∈ σ.live) : LiveApart (lend σ bs) m.dmem := by
  refine ⟨fun b hb i hi ho => ?_, hla.2.1.sublist List.filter_sublist, fun b hb => hla.2.2 b (mem_lend.mp hb).1⟩
  obtain ⟨hb, hnb⟩ := mem_lend.mp hb
  rcases ho with ho | ⟨c, hc, hin⟩
  · exact hla.1 b hb i hi ho
  · have hap := @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hla.2.1 _ hb _ (hl c hc) fun he => hnb (he ▸ hc)
    exact Fragment.not_apart (hla.2.2 b hb).2.1 (hla.2.2 c (hl c hc)).2.1 (inRange_add _ hi) hin hap

theorem gotSlots_lend (h : GotSlots σ m.dmem) (hl : ∀ b ∈ bs, b ∈ σ.live) : GotSlots (lend σ bs) m.dmem := by
  refine ⟨fun l hl' => ⟨(h.1 l hl').1, (h.1 l hl').2.1, fun i hi ho => ?_⟩, fun b hb => h.2.1 b (mem_lend.mp hb).1,
    h.2.2⟩
  rcases ho with ho | ⟨c, hc, hin⟩
  · exact (h.1 l hl').2.2 i hi ho
  · exact h.2.1 c (hl c hc) l hl' i hi hin

/-- **The runtime's precondition** while the blocks are lent; they are off the call's stack (`hs`). -/
theorem rtPre_lend (h : RtPre rt S σ m) (hb : LendOff σ S T pool wp cell sc msg bs m)
    (hs : ∀ q, InRegions bs q → ¬ scratchRet m S q) :
    RtPre (lendRt rt bs) S (lend σ bs) m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, .inr ⟨σ, rfl, h2⟩, liveApart_lend h3 hb.live,
    fun p hp ho => ho.elim (h4 p hp) fun hq => hs p hq hp, gotSlots_lend h5 hb.live, h6⟩

/-- **The pool is ready** while the blocks are lent. -/
theorem poolReady_lend (hP : PoolReady σ T pool wp cell sc m.dmem) (hla : LiveApart σ m.dmem)
    (hb : LendOff σ S T pool wp cell sc msg bs m) : PoolReady (lend σ bs) T pool wp cell sc m.dmem := by
  have htls := fun i hi => hP.1.2.2.2.1 i hi
  refine PoolReady.of_agree_lines hP ⟨rfl, rfl⟩ (liveApart_lend hla hb.live)
    (fun i hi q hq => ((htls i hi).2.2.2.2.2.1 q hq).1) (fun _ _ _ => rfl) (fun i hi h0 hl => ?_) (fun b hl hp => ?_)
    (fun q hq ho => ?_) (fun b hl => .inl (mem_lend.mp hl).1) fun _ _ => rfl
  · refine mem_lend.mpr ⟨hl, fun hbs => ?_⟩
    have hs := ProverAsm.Runtime.inRange_self (a := (sc.lines i).1) (Nat.mul_pos (by decide : 0 < lineBytes) h0)
    exact hb.scratch _ ⟨_, hbs, hs⟩ (inScratch_regions hi (.inr hs))
  · refine mem_lend.mpr ⟨hl, fun hbs => ?_⟩
    rcases hp with ⟨q, hin, hp⟩ | ⟨i, h0, hi, rfl⟩
    · exact hb.shared q ⟨b, hbs, hin⟩ (.inl (.inl hp))
    · have hs := ProverAsm.Runtime.inRange_self (a := σ.thr i) (by decide : 0 < threadBytes)
      exact hb.shared _ ⟨_, hbs, hs⟩ (.inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl hs⟩⟩))
  · rcases ho with ho | ho
    · exact .inl ho
    · exfalso
      rcases hq with hq | ⟨i, hi, hq⟩
      · exact hb.shared q ho (.inl (.inl hq))
      · obtain ⟨b, hbs, hin⟩ := ho
        exact (htls i hi).2.2.2.2.2.2 q hq b (hb.live b hbs) hin

/-- **The enclosing frame** while the blocks are lent. -/
theorem frame_lend (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) (hla : LiveApart σ m.dmem)
    (hb : LendOff σ S T pool wp cell sc msg bs m) : FragmentFrame (lend σ bs) pool wp cell T sc S 2888 rs m ro := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hF.sharedApart
  refine ⟨hF.1, hF.2.1, hF.2.2.1, fun i hi => ⟨fun ho => ?_, (hF.2.2.2.1 i hi).2⟩, ⟨s1, s2, s3, fun q hq => ?_,
    fun hT q hq => ?_, s6⟩, hF.gotApart, fun q hq => hF.stackScratch hq,
    fun b hl => hF.stackOffLive b (mem_lend.mp hl).1⟩
  · exact ho.elim (hF.2.2.2.1 i hi).1 fun hq => hb.frame hla hF hq (inRange_add _ hi)
  · obtain ⟨h1, h2, h3⟩ := s4 q hq
    exact ⟨h1, fun ho => ho.elim h2 fun hx => hb.shared q hx hq, h3⟩
  · obtain ⟨h1, h2, h3⟩ := s5 hT q hq
    exact ⟨h1, fun ho => ho.elim h2 fun hx => hb.thread hT q hx hq, h3⟩

theorem regions_lend (h : Regions σ m S rs) (hoff : ∀ q, InRegions bs q → ¬ InRegions rs q) :
    Regions (lend σ bs) m S rs :=
  ⟨fun r hr => ⟨(h.1 r hr).1, fun i hi ho => ho.elim ((h.1 r hr).2.1 i hi) fun hq =>
    hoff _ hq ⟨r, hr, inRange_add _ hi⟩, (h.1 r hr).2.2⟩, h.2⟩

theorem regionsRo_lend {ts : List (BitVec 64 × Nat)} (h : RegionsRo σ m S rs ts)
    (hoff : ∀ q, InRegions bs q → ¬ InRegions (rs ++ ts) q) : RegionsRo (lend σ bs) m S rs ts :=
  h.of_entry fun r hr => ⟨(h.entry hr).1, fun i hi ho => ho.elim ((h.entry hr).2.1 i hi) fun hq =>
    hoff _ hq ⟨r, hr, inRange_add _ hi⟩, (h.entry hr).2.2⟩

omit [Host] in
theorem rodata_lend (h : RodataSafe σ pool wp T m.dmem rs) (hoff : ∀ q, InRegions bs q → ¬ InRegions rs q) :
    RodataSafe (lend σ bs) pool wp T m.dmem rs := fun r hr =>
  ⟨(h r hr).1, fun i hi => ⟨fun ho => ho.elim ((h r hr).2 i hi).1 fun hq => hoff _ hq ⟨r, hr, inRange_add _ hi⟩,
    ((h r hr).2 i hi).2⟩⟩

/-- The round constants are among what `ood_sample` reads. -/
theorem rc_oodRo : rcR ∈ (oodRo : List (BitVec 64 × Nat)) :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- **`CommitPre`** while the blocks are lent. -/
theorem commitPre_lend {L : MachineData → Prop} (h : CommitPre rt S σ T pool wp cell sc (locWith L) msg m)
    (hb : LendOff σ S T pool wp cell sc msg bs m) (hs : ∀ q, InRegions bs q → ¬ scratchRet m S q) :
    CommitPre (lendRt rt bs) S (lend σ bs) T pool wp cell sc (locWith L) msg m := by
  obtain ⟨hdf, hal, hF, hRt, hP, hL, htab, hvt, hcl, hrc, hks, hlen, hN6, hρ, hNρ, hnL, hreg, hres, hfrm, hfa, hscr,
    hpan, hrod, hhole⟩ := h
  have hla := hRt.2.2.1
  have hrd : ∀ {r : BitVec 64 × Nat} {q : BitVec 64}, r ∈ (proveCommitLoc.msg m, 8 * msg.length) :: itR sc ::
      claimOnceSlot :: (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8) :: (commitConsts ++ oodRo) →
      InRange r.1 r.2 q → InRegions bs q → False := fun hr hq hbq => hb.reads _ hbq ⟨_, hr, hq⟩
  have hresF : ∀ r ∈ (locWith L).results m, ∀ q, InRange r.1 r.2 q → Fragment.InFrag m 2888 q := by
    intro r hr q hq
    have hr : r ∈ [(2688, 32), (2792, nttBytes), (2720, codewordBytes), (2880, 8), (2840, cutTreeBytes)].map
      fun s : Nat × Nat => (frameAt m s.1, s.2) := hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have hsz : ∀ s ∈ [(2688, 32), (2792, nttBytes), (2720, codewordBytes), (2880, 8), (2840, cutTreeBytes)],
      s.1 + s.2 ≤ 2888 := by decide
    exact hF.inFrag_slot (hsz s hs) hq
  have hC : ∀ {r : BitVec 64 × Nat}, r ∈ commitConsts → r ∈ (proveCommitLoc.msg m, 8 * msg.length) :: itR sc ::
      claimOnceSlot :: (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8) :: (commitConsts ++ oodRo) := fun hr =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ hr))))
  have hRc : rcR ∈ (proveCommitLoc.msg m, 8 * msg.length) :: itR sc :: claimOnceSlot ::
      (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8) :: (commitConsts ++ oodRo) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ rc_oodRo))))
  refine ⟨hdf, hal, frame_lend hF hla hb, rtPre_lend hRt hb hs, poolReady_lend hP hla hb, hL, htab, hvt, hcl, hrc, hks,
    hlen, hN6, hρ, hNρ, hnL, regionsRo_lend hreg fun q hq ⟨r, hr, hin⟩ => ?_, hres, hfrm, hfa, hscr, hpan,
    rodata_lend hrod fun q hq ⟨r, hr, hin⟩ => ?_, hhole⟩
  · rcases List.mem_append.mp (mem_tables_mid hr) with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hrd List.mem_cons_self hin hq
          · exact hb.frame hla hF hq (hresF r hr q hin)
        · exact hrd (hC (List.mem_append_left _ hr)) hin hq
      · exact hrd (hC (List.mem_append_right _ hr)) hin hq
    · obtain rfl := List.mem_singleton.mp hr
      exact hrd hRc hin hq
  · rcases List.mem_append.mp hr with hr | hr
    · exact hrd (hC hr) hin hq
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hrd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hin hq
      · obtain rfl := List.mem_singleton.mp hr
        exact hrd hRc hin hq

/-- **`OodStart`** while the blocks are lent. -/
theorem oodStart_lend (e : OodStart S σ T pool wp cell sc msg m) (hla : LiveApart σ m.dmem)
    (hb : LendOff σ S T pool wp cell sc msg bs m) : OodStart S (lend σ bs) T pool wp cell sc msg m := by
  have hO : ∀ {q : BitVec 64}, InRegions bs q → ¬ InRegions oodRo q := fun hq ⟨r, hr, hin⟩ =>
    hb.reads _ hq ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ hr)))), hin⟩
  refine { e with
    safe := rodata_lend e.safe fun q hq => hO hq
    frame := frame_lend e.frame hla hb
    regs := ⟨regions_lend e.regs.1 fun q hq ⟨r, hr, hin⟩ => ?_, fun t ht => ⟨(e.regs.2.1 t ht).1,
      fun i hi ho => ho.elim ((e.regs.2.1 t ht).2.1 i hi) fun hq => hO hq ⟨t, ht, inRange_add _ hi⟩,
      (e.regs.2.1 t ht).2.2⟩, e.regs.2.2⟩
    claim := fun q hq => ⟨fun ho => ho.elim (e.claim q hq).1 fun hx => hb.reads q hx ⟨_, List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩, (e.claim q hq).2⟩
    errno := fun q hq ho => ho.elim (e.errno q hq) fun hx => hb.errno q hx hq }
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hb.frame hla e.frame hq (e.frame.inFrag_slot (o := 8) (n := 2880) (by decide) hin)
  · exact hb.reads q hq ⟨_, List.mem_cons_self, hin⟩
  · exact hb.reads q hq ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hin⟩

/-! ## `OodStart` after a quiet piece -/

variable {slots : List (Nat × Nat)} {pv : VecHdr}

/-- **`OodStart` after a quiet piece.** -/
theorem oodStart_quiet (a : Quiet rt S σ slots pv m σ' m') (hsl : SlotsOk slots) (hS : 8 ≤ S) {L : MachineData → Prop}
    (h : CommitPre rt S σ T pool wp cell sc (locWith L) msg m) (e : OodStart S σ T pool wp cell sc msg m) :
    OodStart S σ' T pool wp cell sc msg m' := by
  have hRt := h.2.2.2.1
  have hP := h.2.2.2.2.1
  have hstk := hRt.1
  have hw := a.words hsl hstk hS e.frame
  have hfaE : ∀ o, frameAt m' o = frameAt m o := fun o => by unfold frameAt; rw [a.rsp]
  have hmsg : proveCommitLoc.msg m' = proveCommitLoc.msg m := by
    show BitVec.ofNat 64 (frameWord m' 1832) = BitVec.ofNat 64 (frameWord m 1832)
    rw [hw 1832 (by decide)]
  have hmsgR : msgR m' msg = msgR m msg := by show (proveCommitLoc.msg m', _) = _; rw [hmsg]
  have hfrR : frameR m' = frameR m := by show (frameAt m' 8, 2880) = _; rw [hfaE]
  have hheld : heldR sc m' msg = heldR sc m msg := by show msgR m' msg :: _ = _; rw [hmsgR]
  have hO : ∀ {x : BitVec 64} {n : Nat}, OffStack m S x n → OffStack m' S x n := fun h => by
    unfold OffStack at h ⊢
    rwa [a.rsp]
  have hkeep : ∀ r ∈ heldR sc m msg, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q := fun r hr q hq => by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact start_keep a hsl hS hRt h e hr hi
  have hin : ∀ {r : BitVec 64 × Nat}, r ∈ oodRo → r ∈ heldR sc m msg := fun hr =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
  have hro : ∀ r ∈ oodRo, ∀ i < r.2, m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi => hkeep r (hin hr) _ (inRange_add _ hi)
  have hsafe : ∀ r ∈ [frameR m, msgR m msg, itR sc] ++ oodRo, ∀ i < r.2, Safe σ m (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi => start_safe hS hRt h e hr hi
  have hown : ∀ r ∈ [frameR m, msgR m msg, itR sc] ++ oodRo, ∀ i < r.2, ¬ σ'.own (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi => (a.byte (hsafe r hr i hi)).1.2
  refine ⟨fun t ht => ?_, fun v hv => ⟨?_, (e.vtables v hv).2⟩, ⟨fun i hi => ?_, e.worker.2.1, ?_⟩, fun r hr => ?_,
    ?_, ?_, ?_, inTask_keep hkeep e.inTask, fun r hr => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · have hr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ (oodRo : List (BitVec 64 × Nat)) :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
    refine ⟨⟨fun i hi => (hro _ hr i hi).trans ((e.tables t ht).1.1 i hi), (e.tables t ht).1.2⟩, fun i hi => ?_,
      (e.tables t ht).2.2.1, ?_⟩
    · rw [hro _ hr i hi]
      exact (e.tables t ht).2.1 i hi
    · have := (e.tables t ht).2.2.2
      unfold ProverAsm.Statement.stackOf at this ⊢
      rwa [a.rsp]
  · have hr : (addrOf v.1, vtableCall + 8) ∈ (oodRo : List (BitVec 64 × Nat)) :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩)))
    refine (e.vtables v hv).1.of_agree fun i hi => ?_
    rw [addr_add]
    exact hro _ hr _ (Nat.add_lt_add_left hi _)
  · have hr : (addrOf workerIdTlsIndexLabel, 16) ∈ (oodRo : List (BitVec 64 × Nat)) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
    rw [hro _ hr i hi]
    exact e.worker.1 i hi
  · have hr : (addrOf workerIdTlsIndexLabel, 16) ∈ (oodRo : List (BitVec 64 × Nat)) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
    refine e.worker.2.2.of_agree fun i hi => ?_
    rw [show addrOf workerIdTlsIndexLabel + 8#64 + BitVec.ofNat 64 i = addrOf workerIdTlsIndexLabel +
      BitVec.ofNat 64 (8 + i) from addr_add _ 8 i]
    exact hro _ hr _ (show 8 + i < 16 by omega)
  · have hs := hsafe r (List.mem_append_right _ hr)
    exact ⟨fun i hi => (a.byte (hs i hi)).1.1, fun i hi => ⟨(a.byte (hs i hi)).1.2,
      fun hp => ((e.safe r hr).2 i hi).2 ((a.poolMem hsl.1 hP e.frame).mp hp)⟩⟩
  · rw [hheld]
    exact a.frame hRt hS hsl.1 hP e.frame (bs := []) (fun _ h => by cases h) fun h => argRo_size h rfl
  · rw [hfrR, hmsgR]
    exact ⟨⟨fun r hr => ⟨hO (e.regs.1.1 r hr).1, hown r (List.mem_append_left _ hr), (e.regs.1.1 r hr).2.2⟩,
      e.regs.1.2⟩,
      fun t ht => ⟨hO (e.regs.2.1 t ht).1, hown t (List.mem_append_right _ ht), (e.regs.2.1 t ht).2.2⟩, e.regs.2.2⟩
  · rw [hheld]
    exact e.scratch
  · rw [hfaE]
    exact e.consts r hr
  · obtain ⟨h1, h2, h3⟩ := e.claim q hq
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    refine ⟨(a.byte ⟨h.2.2.2.2.2.2.2.2.1.1.1 i hi, h1⟩).1.2, fun hs => h2 ?_, fun hf => h3 ?_⟩
    · unfold scratchRet at hs ⊢
      rwa [a.rsp] at hs
    · unfold Fragment.InFrag Fragment.fragBase at hf ⊢
      rwa [a.rsp] at hf
  · have h1 := e.errno q hq
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact (a.byte ⟨h.onceErrno.1 i hi, h1⟩).1.2

end

end

#guard_axioms commitPre_lend
#guard_axioms oodStart_lend
#guard_axioms oodStart_quiet

end ProverAsm.Commit.X64.Ood.Entry
