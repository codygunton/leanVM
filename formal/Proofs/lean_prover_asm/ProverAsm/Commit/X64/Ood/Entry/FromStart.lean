module

public import ProverAsm.Commit.X64.Ood.Entry.Quiet
public import ProverAsm.Transcript.X64Tier.Announce.Start
import ProverAsm.Heavy

/-!
# From `ProverState::new` to `commit_keeping`'s start: `CommitPre` and `OodEntry` at 3267

`commit_keeping`'s proof asks `CommitPre` and `OodEntry` at 3267. The transcript's code just before it (2950 to 3267:
`ProverState::new`, the announced sizes) changes none of what they say of the message, the pool, the image and the
frame. So both follow from the same facts at 2950:

- `CommitPre` there, with `startLoc`: `proveCommitLoc` without the clause on RBP, which this code sets;
- `OodStart`: `OodEntry` without the `ProverState` and its block, and two facts on the image that `CommitPre` does not
  give (`consts`, `claim`): its constants and the slot of the `Once` closure's vtable are off the frame.

`commitPre_quiet` and `oodEntry_quiet` carry them over a quiet piece (`Quiet`); `quiet_of_start`: the
transcript's code is one. **`start_commit`**: the run from 2950 to 3267 with both at its end.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood ProverAsm.Contract.Transcript
open ProverAsm.Statement (TablesAt RodataSafe TlsIndexAt tableRegions vtableRegions dispatchVtables)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Transcript.X64Tier (inRange_add)
open ProverAsm.Commit.X64 (Apart.symm)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- `commit_keeping`'s places with the live-ins `L`. -/
def locWith (L : MachineData → Prop) : CommitLoc := { proveCommitLoc with liveIn := L }

/-- The two live-ins in the frame: the bound of an allocation's bytes and the number of lane blocks. RBP is set by the
transcript's code. -/
def frameLive (m : MachineData) : Prop :=
  frameWord m 920 = 2 ^ 63 - 8 ∧ frameWord m 1840 = frameWord m 2000 * 2 ^ (frameWord m 1992 - 6)

/-- `commit_keeping`'s places before the transcript's code. -/
abbrev startLoc : CommitLoc := locWith frameLive

section
variable [Kraken.Labels]

/-- The commitment's tables and vtables. -/
abbrev commitConsts : List (BitVec 64 × Nat) :=
  tableRegions commitTables ++ vtableRegions (dispatchVtables (commitVtables ++ transformVtables))

end

section
variable [Host]

/-- The commitment's read-only regions: its constants and the round constants. -/
abbrev commitRo : List (BitVec 64 × Nat) :=
  commitConsts ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]

end

section
variable [Kraken.Labels]

/-- **What `prove_execution` knows before the transcript's code for `ood_sample`**, beside `CommitPre`: the clauses of
`OodEntry` but the `ProverState`'s, for the regions but the proof's block, which does not exist yet; and

- `consts`: the commitment's tables and vtables are off the frame. Source: the image's sections and the stack;
- `claim`: the slot that `ClaimOnceVtableAt` reads is none of the runtime's, off the stack and the frame. Source: the
  same;
- `errno`: so is the GOT slot of `__errno_location`, which a claim's `Once::call` loads (`OnceErrnoSlot`). Source: the same. -/
structure OodStart (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K)
    (m : MachineData) : Prop where
  tables : TablesAt m S oodTables
  vtables : VtablesAt m.dmem (mleEvalVtables ++ fillEqVtables)
  worker : TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel)
  safe : RodataSafe σ pool wp T m.dmem oodRo
  frame : FragmentFrame σ pool wp cell T sc S 2888 (heldR sc m msg) m oodRo
  regs : RegionsRo σ m S [frameR m, msgR m msg, itR sc] oodRo
  scratch : ScratchPre T sc (heldR sc m msg)
  inTask : WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0
  consts : ∀ r ∈ commitConsts, Apart r.1 r.2 (frameAt m 8) 2880
  claim : ∀ q, InRange claimOnceSlot.1 claimOnceSlot.2 q →
    ¬ σ.own q ∧ ¬ scratchRet m S q ∧ ¬ Fragment.InFrag m 2888 q
  errno : ∀ q, InRange (gotAddr "__errno_location") 8 q → ¬ σ.own q

end

section
variable [Host]

variable {rt : Runtime} {S : Nat} {σ σ' : RtState} {slots : List (Nat × Nat)} {pv : VecHdr} {m m' : MachineData}
  {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K}

/-- The frame words that `CommitPre` reads. -/
def commitWords : List Nat := [1832, 1840, 1992, 136, 920, 2000]

/-- The slots are in the frame and off the words that `CommitPre` reads. -/
def SlotsOk (slots : List (Nat × Nat)) : Prop :=
  (∀ s ∈ slots, s.1 + s.2 ≤ 2888) ∧ ∀ o ∈ commitWords, ∀ s ∈ slots, o + 8 ≤ s.1 ∨ s.1 + s.2 ≤ o

omit [Host] in
/-- A region off the stack and the frame above the return address is off the frame with its return slot. -/
theorem off_frag (hstk : StackOk m S) (hS : 8 ≤ S) (hnw : NoWrap (rspOf m) 2888) {r : BitVec 64 × Nat}
    (ho : OffStack m S r.1 r.2) (hap : Apart r.1 r.2 (frameAt m 8) 2880) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ scratchRet m S q ∧ ¬ Fragment.InFrag m 2888 q := by
  have hs := Fragment.not_scratchRet_of_offStack hstk ho hq
  refine ⟨hs, fun hf => ?_⟩
  have h1 := hstk.1
  have h2 : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hnw
  have hsub := Fragment.sub_toNat h1
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hfa : (frameAt m 8).toNat = (rspOf m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  unfold Fragment.InFrag at hf
  rw [inRange_iff (by rw [hfb]; omega), hfb] at hf
  refine Fragment.not_apart ho.1 (by unfold NoWrap; rw [hfa]; omega) hq ?_ hap
  rw [inRange_iff (by rw [hfa]; omega), hfa]
  unfold scratchRet at hs
  rw [inRange_iff (by rw [hsub]; have := hstk.2.1; omega), hsub] at hs
  omega

/-- **A region off the stack and the frame** that is data memory and none of the runtime's keeps its bytes. -/
theorem Quiet.reg (a : Quiet rt S σ slots pv m σ' m') (hstk : StackOk m S) (hS : 8 ≤ S)
    (hnw : NoWrap (rspOf m) 2888) (hs : ∀ s ∈ slots, s.1 + s.2 ≤ 2888) {r : BitVec 64 × Nat}
    (ho : OffStack m S r.1 r.2) (hap : Apart r.1 r.2 (frameAt m 8) 2880) (hno : ∀ i < r.2, ¬ σ.own (off r.1 i))
    (hmap : Mapped m.dmem r.1 r.2) {i : Nat} (hi : i < r.2) :
    m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2⟩ := off_frag hstk hS hnw ho hap (inRange_add r.1 hi)
  exact a.get hnw (by have := hstk.1; omega) hs ⟨hmap i hi, hno i hi⟩ h1 h2

/-- The frame's words that `CommitPre` reads are as before. -/
theorem Quiet.words (a : Quiet rt S σ slots pv m σ' m') (hsl : SlotsOk slots) (hstk : StackOk m S) (hS : 8 ≤ S)
    {rs ro : List (BitVec 64 × Nat)} (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) :
    ∀ o ∈ commitWords, frameWord m' o = frameWord m o := fun o ho => by
  have hb : ∀ o ∈ commitWords, 8 ≤ o ∧ o + 8 ≤ 2888 := by decide
  refine a.word hstk hF.2.1 hF.1 hsl.1 (fun i hi => ?_) (hb o ho) (hsl.2 o ho)
  have h1 : Fragment.InFrag m 2888 (frameAt m i) := by
    have := inRange_add (Fragment.fragBase m) (show i + 8 < 2888 + 8 by omega)
    rwa [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel] at this
  exact ⟨hF.isSome hstk hS h1, (hF.byte h1).1⟩

theorem frameLive_quiet (a : Quiet rt S σ slots pv m σ' m') (hsl : SlotsOk slots) (hstk : StackOk m S) (hS : 8 ≤ S)
    {rs ro : List (BitVec 64 × Nat)} (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) (h : frameLive m) :
    frameLive m' := by
  have hw := a.words hsl hstk hS hF
  unfold frameLive at h ⊢
  rw [hw 920 (by decide), hw 1840 (by decide), hw 2000 (by decide), hw 1992 (by decide)]
  exact h

/-- **`CommitPre` after a quiet piece**, with the live-ins `L'` that hold then. -/
theorem commitPre_quiet (a : Quiet rt S σ slots pv m σ' m') (hsl : SlotsOk slots) (hS : 8 ≤ S)
    {L L' : MachineData → Prop} (h : CommitPre rt S σ T pool wp cell sc (locWith L) msg m)
    (e : OodStart S σ T pool wp cell sc msg m) (hdf : m'.df = false) (hL : L' m') :
    CommitPre rt S σ' T pool wp cell sc (locWith L') msg m' := by
  have hent := fun r hr => h.regionEntry (r := r) hr
  obtain ⟨-, hal, hF, hRt, hP, -, htab, hvt, hcl, hrc, hks, hlen, hN6, hρ, hNρ, hnL, hreg, hres, hfrm, hfa, hscr, hpan,
    hrod, hhole, herr⟩ := h
  have hstk := hRt.1
  have hnw : NoWrap (rspOf m) 2888 := hF.2.1
  have hw := a.words hsl hstk hS hF
  have hfaE : ∀ o, frameAt m' o = frameAt m o := fun o => by unfold frameAt; rw [a.rsp]
  have hO : ∀ {x : BitVec 64} {n : Nat}, OffStack m S x n → OffStack m' S x n := fun h => by
    unfold OffStack at h ⊢
    rwa [a.rsp]
  have hmsg : (locWith L').msg m' = (locWith L).msg m := by
    show BitVec.ofNat 64 (frameWord m' 1832) = BitVec.ofNat 64 (frameWord m 1832)
    rw [hw 1832 (by decide)]
  have hresE : (locWith L').results m' = (locWith L).results m := by
    show [(frameAt m' 2688, 32), (frameAt m' 2792, nttBytes), (frameAt m' 2720, codewordBytes), (frameAt m' 2880, 8),
      (frameAt m' 2840, cutTreeBytes)] = _
    rw [hfaE, hfaE, hfaE, hfaE, hfaE]
    rfl
  have hfrE : (locWith L').frame m' = (locWith L).frame m := by
    simp only [locWith, proveCommitLoc, hfaE]
  have hlogN : (locWith L').logN m' = (locWith L).logN m := hw 1992 (by decide)
  have hrate : (locWith L').rate m' = (locWith L).rate m := hw 136 (by decide)
  have hlenE : (locWith L').msgLen m' = (locWith L).msgLen m := hw 1840 (by decide)
  -- the read-only regions, safe and off the frame
  have hrcM : rcR ∈ (oodRo : List (BitVec 64 × Nat)) :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hrcF : Apart rcR.1 rcR.2 (frameAt m 8) 2880 := e.regs.cross hrcM List.mem_cons_self
  have hrodR : ∀ r ∈ commitRo, Mapped m.dmem r.1 r.2 ∧ Apart r.1 r.2 (frameAt m 8) 2880 := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨(hrod r (List.mem_append_left _ hr)).1, e.consts r hr⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨(hrod _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))).1, hrcF⟩
  have hinR : ∀ r ∈ commitRo, r ∈ ((locWith L).msg m, 8 * msg.length) ::
        (locWith L).results m ++ tableRegions commitTables ++
        vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
        [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · refine List.mem_append_left _ ?_
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_append_right _ hr)
      · exact List.mem_append_right _ hr
    · exact List.mem_append_right _ hr
  have hro : ∀ r ∈ commitRo, ∀ i < r.2,
      m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi => by
    obtain ⟨h1, h2, -⟩ := hent r (hinR r hr)
    exact a.reg hstk hS hnw hsl.1 h1 (hrodR r hr).2 h2 (hrodR r hr).1 hi
  -- the message
  have hmsgM : Mapped m.dmem ((locWith L).msg m) (8 * msg.length) := by
    have := ProverAsm.Transcript.X64Tier.BytesAt.mapped hks.2
    rwa [ks_length] at this
  have hmsgR : msgR m msg ∈ [frameR m, msgR m msg, itR sc] := List.mem_cons_of_mem _ List.mem_cons_self
  have hmsgK : ∀ i < 8 * msg.length, m'.dmem.get? ((locWith L).msg m + BitVec.ofNat 64 i) =
      m.dmem.get? ((locWith L).msg m + BitVec.ofNat 64 i) := fun i hi => by
    obtain ⟨h1, h2, -⟩ := e.regs.1.1 _ hmsgR
    exact a.reg hstk hS hnw hsl.1 (r := msgR m msg) h1
      (Apart.symm ((List.pairwise_cons.mp e.regs.pw).1 _ List.mem_cons_self)) h2 hmsgM hi
  -- each region is data memory
  have hmapR : ∀ r ∈ ((locWith L).msg m, 8 * msg.length) :: (locWith L).results m ++ tableRegions commitTables ++
      vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)],
      Mapped m.dmem r.1 r.2 := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hmsgM
          · exact hres r hr
        · exact (hrodR r (List.mem_append_left _ (List.mem_append_left _ hr))).1
      · exact (hrodR r (List.mem_append_left _ (List.mem_append_right _ hr))).1
    · exact (hrodR r (List.mem_append_right _ hr)).1
  have hfin : ∀ r ∈ (locWith L).frame m, ∀ i < r.2, Safe σ m (r.1 + BitVec.ofNat 64 i) := fun r hr i hi => by
    have hsz : ∀ s ∈ [(0, 8), (80, 8), (96, 8), (104, 8), (112, 8), (120, 8), (144, 8), (160, 8), (192, 8), (240, 40),
      (296, 8), (320, 72), (480, 328), (1264, 40), (1344, 328), (1712, 48)], s.1 + s.2 ≤ 2888 := by decide
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact ⟨hfrm _ hr i hi, (hF.byte (hF.inFrag_slot (hsz s hs) (inRange_add _ hi))).1⟩
  refine ⟨hdf, by rw [a.rsp]; exact hal, ?_, a.rtPre hRt, (a.dispatchRt hsl.1 hP hF).2.2.1, hL,
    fun t ht => ?_, fun v hv => ⟨?_, (hvt v hv).2⟩, ⟨?_, hcl.2⟩, fun i hi => ?_, ?_, hlenE.trans hlen, ?_, ?_, ?_, ?_,
    ?_,
    ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun q hq => a.hole q hq (hhole q hq),
    ⟨fun i hi => a.kept _ (e.errno _ (inRange_add _ hi)) (herr.1 i hi), herr.2.1, fun i hi hs => herr.2.2 i hi (by unfold scratchRet at hs ⊢; rwa [a.rsp] at hs)⟩⟩
  · rw [hmsg, hresE, hfrE]
    have := a.frame hRt hS hsl.1 hP hF (bs := []) (fun _ h => by cases h) commitRo_not_frame
    rwa [List.nil_append] at this
  · have hr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ commitConsts :=
      List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    refine ⟨⟨fun i hi => (hro _ (List.mem_append_left _ hr) i hi).trans ((htab t ht).1.1 i hi), (htab t ht).1.2⟩,
      fun i hi => ?_, (htab t ht).2.2.1, ?_⟩
    · rw [hro _ (List.mem_append_left _ hr) i hi]
      exact (htab t ht).2.1 i hi
    · have := (htab t ht).2.2.2
      unfold ProverAsm.Statement.stackOf at this ⊢
      rwa [a.rsp]
  · have hr : (addrOf v.1, vtableCall + 8) ∈ commitConsts :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩)
    refine (hvt v hv).1.of_agree fun i hi => ?_
    rw [addr_add]
    exact hro _ (List.mem_append_left _ hr) _ (Nat.add_lt_add_left hi _)
  · refine hcl.1.of_agree fun i hi => ?_
    obtain ⟨h1, h2, h3⟩ := e.claim _ (inRange_add claimOnceSlot.1 (show i < 8 from hi))
    exact a.get hnw hF.1 hsl.1 ⟨hcl.1.1 i hi, h1⟩ h2 h3
  · have hi' : i < ProverAsm.Statement.TranscriptTier.rcSize := ProverAsm.Transcript.X64Tier.Init.length_rc ▸ hi
    exact (hro _ (List.mem_append_right _ (List.mem_singleton_self _)) i hi').trans (hrc i hi)
  · rw [hmsg]
    refine ⟨hks.1, fun i hi => (hmsgK i ?_).trans (hks.2 i hi)⟩
    rwa [ks_length] at hi
  · rw [hlogN]; exact hN6
  · rw [hrate]; exact hρ
  · rw [hlogN, hrate]; exact hNρ
  · rw [hlogN]; exact hnL
  · rw [hmsg, hresE]
    refine hreg.of_entry fun r hr => ?_
    obtain ⟨h1, h2, h3⟩ := hreg.entry hr
    exact ⟨hO h1, fun i hi => (a.byte ⟨hmapR r (mem_tables_mid hr) i hi, h2 i hi⟩).1.2, h3⟩
  · rw [hresE]
    refine fun r hr i hi => (a.byte ⟨hres r hr i hi, ?_⟩).1.1
    exact (hent r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ hr))))).2.1 i hi
  · rw [hfrE]
    exact fun r hr i hi => (a.byte (hfin r hr i hi)).1.1
  · rw [hmsg, hresE, hfrE]
    exact hfa
  · rw [hmsg, hresE, hfrE]
    exact hscr
  · rw [hmsg, hresE, hfrE]
    exact ⟨hO hpan.1, hpan.2⟩
  · obtain ⟨h1, h2⟩ := hrod r hr
    exact ⟨fun i hi => (a.byte ⟨h1 i hi, (h2 i hi).1⟩).1.1, fun i hi => ⟨(a.byte ⟨h1 i hi, (h2 i hi).1⟩).1.2,
      fun hp => (h2 i hi).2 ((a.poolMem hsl.1 hP hF).mp hp)⟩⟩

/-- The frame above the return address, the message and `IN_TASK` are safe at the start. -/
theorem start_safe (hS : 8 ≤ S) (hRt : RtPre rt S σ m) {L : MachineData → Prop}
    (h : CommitPre rt S σ T pool wp cell sc (locWith L) msg m) (e : OodStart S σ T pool wp cell sc msg m)
    {r : BitVec 64 × Nat} (hr : r ∈ [frameR m, msgR m msg, itR sc] ++ oodRo) {i : Nat} (hi : i < r.2) :
    Safe σ m (r.1 + BitVec.ofNat 64 i) := by
  refine ⟨?_, (e.regs.entry hr).2.1 i hi⟩
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact e.frame.isSome hRt.1 hS (e.frame.inFrag_slot (o := 8) (n := 2880) (by decide) (inRange_add _ hi))
    · have hks := h.2.2.2.2.2.2.2.2.2.2.1
      have := ProverAsm.Transcript.X64Tier.BytesAt.mapped hks.2
      rw [ks_length] at this
      exact this i hi
    · exact e.inTask.2.1 i hi
  · exact (e.safe r hr).1 i hi

/-- Each region of the start but the frame is off the frame, and its bytes stay. -/
theorem start_keep (a : Quiet rt S σ slots pv m σ' m') (hsl : SlotsOk slots) (hS : 8 ≤ S) (hRt : RtPre rt S σ m)
    {L : MachineData → Prop} (h : CommitPre rt S σ T pool wp cell sc (locWith L) msg m)
    (e : OodStart S σ T pool wp cell sc msg m) {r : BitVec 64 × Nat} (hr : r ∈ heldR sc m msg) {i : Nat}
    (hi : i < r.2) : m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) := by
  have hr' : r ∈ [frameR m, msgR m msg, itR sc] ++ oodRo := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact List.mem_append_right _ hr
  have hap : Apart r.1 r.2 (frameAt m 8) 2880 := by
    have h1 := (List.pairwise_cons.mp e.regs.pw).1
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Apart.symm (h1 _ List.mem_cons_self)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Apart.symm (h1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact e.regs.cross hr List.mem_cons_self
  obtain ⟨h1, h2, -⟩ := e.regs.entry hr'
  exact a.reg hRt.1 hS e.frame.2.1 hsl.1 h1 hap h2 (fun j hj => (start_safe hS hRt h e hr' hj).1) hi

/-- **`OodEntry` after a quiet piece** that makes the `ProverState`, its proof in the new block. -/
theorem oodEntry_quiet (a : Quiet rt S σ slots pv m σ' m') (hsl : SlotsOk slots) (hS : 8 ≤ S)
    {L : MachineData → Prop} (h : CommitPre rt S σ T pool wp cell sc (locWith L) msg m)
    (e : OodStart S σ T pool wp cell sc msg m) {sponge : Sponge} {proof : List UInt8} {p : BitVec 64}
    (hps : ProverAsm.Statement.TranscriptTier.ProverStateAt σ' m'.dmem (frameAt m 960) sponge proof [] ⟨pv, ⟨0, p⟩, []⟩)
    (hg : sponge.ground = none) : OodEntry S σ' T pool wp cell sc msg sponge proof pv p m' := by
  have hRt := h.2.2.2.1
  have hP := h.2.2.2.2.1
  have hstk := hRt.1
  have hw := a.words hsl hstk hS e.frame
  have hfaE : ∀ o, frameAt m' o = frameAt m o := fun o => by unfold frameAt; rw [a.rsp]
  have hmsg : proveCommitLoc.msg m' = proveCommitLoc.msg m := by
    show BitVec.ofNat 64 (frameWord m' 1832) = BitVec.ofNat 64 (frameWord m 1832)
    rw [hw 1832 (by decide)]
  have hmsgR : msgR m' msg = msgR m msg := by show (proveCommitLoc.msg m', _) = _; rw [hmsg]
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
  have hsafe : ∀ r ∈ [frameR m, msgR m msg, itR sc] ++ oodRo, ∀ q, InRange r.1 r.2 q → Safe σ m q := fun r hr q hq => by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact start_safe hS hRt h e hr hi
  have hstkS : ∀ q, scratchRet m S q → Safe σ m q := fun q hq => by
    have := hRt.2.2.2.1 q hq
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact ⟨hstk.2.2 i hi, this⟩
  -- a new block's facts
  have hblk : ∀ b ∈ pv.block 1, 0 < b.2 ∧ NoWrap b.1 b.2 := fun b hb =>
    have := a.liveApart.2.2 b (a.blkLive b hb)
    ⟨this.2.2.2.2.1, this.2.1⟩
  have hap : ∀ b ∈ pv.block 1, ∀ x n, 0 < n → NoWrap x n → (∀ q, InRange x n q → Safe σ m q) → Apart x n b.1 b.2 :=
    fun b hb x n hn hnw hx => Fragment.apart_of_disjoint hn (hblk b hb).1 hnw (hblk b hb).2 fun q h1 h2 =>
      (a.byte (hx q h1)).2 ⟨b, hb, h2⟩
  have hsub := Fragment.sub_toNat hstk.1
  have hnwS : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap; rw [hsub]; have := hstk.1; have := hstk.2.1; omega
  have hpos : ∀ r ∈ [frameR m, msgR m msg, itR sc] ++ oodRo, 0 < r.2 := fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact show 0 < 2880 by decide
      · have := msg_pos h
        show 0 < 8 * msg.length
        omega
      · exact Nat.one_pos
    · exact oodRo_pos hr
  have hcr : ∀ b ∈ pv.block 1, ∀ r ∈ [frameR m, msgR m msg, itR sc] ++ oodRo, Apart r.1 r.2 b.1 b.2 := fun b hb r hr =>
    hap b hb r.1 r.2 (hpos r hr) (e.regs.entry hr).1.1 (hsafe r hr)
  have hent : ∀ r ∈ [frameR m, msgR m msg, itR sc] ++ oodRo, OffStack m' S r.1 r.2 ∧
      (∀ i < r.2, ¬ σ'.own (off r.1 i)) ∧ GotApart r.1 r.2 := fun r hr =>
    ⟨hO (e.regs.entry hr).1, fun i hi => (a.byte (hsafe r hr _ (inRange_add _ hi))).1.2, (e.regs.entry hr).2.2⟩
  have hfrR : frameR m' = frameR m := by show (frameAt m' 8, 2880) = _; rw [hfaE]
  have hpwB : (pv.block 1).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    unfold VecHdr.block
    split
    · exact .nil
    · exact List.pairwise_singleton _ _
  have hpw := List.pairwise_cons.mp e.regs.pw
  have hpw2 := List.pairwise_cons.mp hpw.2
  have hstart : startR sc m' msg pv = pv.block 1 ++ heldR sc m msg := by
    show pv.block 1 ++ msgR m' msg :: _ = _
    rw [hmsgR]
  have mL : ∀ {r : BitVec 64 × Nat}, r ∈ [frameR m, msgR m msg, itR sc] → r ∈ [frameR m, msgR m msg, itR sc] ++ oodRo :=
    fun hr => List.mem_append_left _ hr
  have m0' : frameR m ∈ [frameR m, msgR m msg, itR sc] := List.mem_cons_self
  have m1' : msgR m msg ∈ [frameR m, msgR m msg, itR sc] := List.mem_cons_of_mem _ List.mem_cons_self
  have m2' : itR sc ∈ [frameR m, msgR m msg, itR sc] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨by rw [hfaE]; exact hps, hg, fun t ht => ?_, fun v hv => ⟨?_, (e.vtables v hv).2⟩, ⟨fun i hi => ?_,
    e.worker.2.1, ?_⟩, fun r hr => ?_, ?_, ?_, ?_, inTask_keep hkeep e.inTask⟩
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
    exact ⟨fun i hi => (a.byte (hs _ (inRange_add _ hi))).1.1, fun i hi => ⟨(a.byte (hs _ (inRange_add _ hi))).1.2,
      fun hp => ((e.safe r hr).2 i hi).2 ((a.poolMem hsl.1 hP e.frame).mp hp)⟩⟩
  · rw [hstart]
    exact a.frame hRt hS hsl.1 hP e.frame (fun _ h => h) fun h => argRo_size h rfl
  · rw [hfrR, hmsgR]
    refine ⟨⟨fun r hr => ?_, ?_⟩, fun t ht => hent t (List.mem_append_right _ ht), fun t ht r hr => ?_⟩
    · have hB : ∀ r ∈ pv.block 1, OffStack m' S r.1 r.2 ∧ (∀ i < r.2, ¬ σ'.own (off r.1 i)) ∧ GotApart r.1 r.2 :=
        fun r hr => ⟨hO ⟨(hblk r hr).2, Apart.symm (hap r hr _ _ (Nat.succ_pos _) hnwS hstkS)⟩,
          fun i hi => a.liveApart.1 r (a.blkLive r hr) i hi, a.got.2.1 r (a.blkLive r hr)⟩
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | rfl | hr
      · exact hent _ (mL m0')
      · exact hent _ (mL m1')
      · exact hent _ (mL m2')
      · exact hB r hr
    · refine .cons (fun r hr => ?_) (.cons (fun r hr => ?_) (.cons (fun r hr => hcr r hr _ (mL m2')) hpwB))
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        · exact hpw.1 _ List.mem_cons_self
        · exact hpw.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact hcr r hr _ (mL m0')
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hpw2.1 _ List.mem_cons_self
        · exact hcr r hr _ (mL m1')
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | rfl | hr
      · exact e.regs.cross ht m0'
      · exact e.regs.cross ht m1'
      · exact e.regs.cross ht m2'
      · exact hcr r hr t (List.mem_append_right _ ht)
  · rw [hstart]
    rintro q hq ⟨r, hr, hin⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact (a.byte (scratch_safe hRt.2.2.1 hP hq)).2 ⟨r, hr, hin⟩
    · exact e.scratch q hq ⟨r, hr, hin⟩

/-! ## The transcript's code -/

omit [Host] in
theorem start_slots : SlotsOk (initSlots ++ announceSlots) := by
  constructor
  · decide
  · decide

/-- **The transcript's code from 2950 to 3267 is a quiet piece.** -/
theorem quiet_of_start {iv pi : Digest256} (hp : StartPost rt S σ iv pi m m' σ' pv) :
    Quiet rt S σ (initSlots ++ announceSlots) pv m σ' m' := by
  have h := hp.post
  refine ⟨h.rsp, h.inv, h.liveApart, h.got, h.threads, h.live, h.newLive, fun b hb => (h.ps.2.1.2.1 b hb).1, h.own,
    fun b hb q hq => ?_, h.kept, h.hole, h.same.mono fun q hq => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact h.block b hb i hi
  · rcases hq with hq | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl (ProverAsm.Transcript.X64Tier.InRange.mono hq (Nat.le_add_right _ _))))
    · exact .inr (.inr (.inr hq))

/-- The frame, the round constants and the runtime that the transcript's code asks (`ProveFrame`). -/
theorem proveFrame_of {L : MachineData → Prop} (h : CommitPre rt S σ T pool wp cell sc (locWith L) msg m)
    (e : OodStart S σ T pool wp cell sc msg m) : ProveFrame rt S σ m := by
  have hF := e.frame
  have hRt := h.2.2.2.1
  have hS0 := hRt.1.1
  have hsub := Fragment.sub_toNat hS0
  have hnwF : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hrcM : rcR ∈ (oodRo : List (BitVec 64 × Nat)) :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨h1, h2, -⟩ := e.regs.2.1 _ hrcM
  have h3 : Apart rcR.1 rcR.2 (frameAt m 8) 2880 := e.regs.cross hrcM List.mem_cons_self
  have hin : ∀ i < 2888, Fragment.InFrag m 2888 (frameAt m i) := fun i hi => by
    have := inRange_add (Fragment.fragBase m) (show i + 8 < 2888 + 8 by omega)
    rwa [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel] at this
  refine ⟨h.2.1, hRt, hF.2.1, hF.2.2.1, fun i hi => (hF.byte (hin i hi)).1, ?_, h.2.2.2.2.2.2.2.2.2.1, h1.1, h2, ?_⟩
  · refine Fragment.GotApart.sub hF.gotApart fun q hq => ?_
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact hin i hi
  · have h4 := h1.2
    have hfa : (frameAt m 8).toNat = (rspOf m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
    have hpos : 0 < rcR.2 := by show 0 < ProverAsm.Statement.TranscriptTier.rcSize; decide
    unfold Apart at h3 h4 ⊢
    rw [hfa] at h3
    rw [hsub] at h4 ⊢
    change rcR.1.toNat + rcR.2 ≤ _ ∨ _ ≤ rcR.1.toNat
    omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ : RtState} {iv pi : Digest256} {m : MachineData}
  {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K}

/-- **From `ProverState::new` to `commit_keeping`'s start** (2950 to 3267): both premises of the commitment there, for
the sponge that observed the sizes and the proof that holds them, or a stop of the growth of the proof
(`Stp`, from `do_reserve_and_handle`'s contract on a full `Vec`). What must hold at 2950:
the IV and the public input (`InitPre`), `CommitPre` with `startLoc`, and `OodStart`. `StartPost` gives the rest of what
the transcript's code leaves. -/
theorem start_commit {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {kd : Nat}
    (hd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hRS : ProverAsm.Runtime.X64.ReserveFs.ReserveFull Stp rt Sr) (hSd : ProverAsm.Statement.TranscriptTier.duplexStack + 16 ≤ S) (hSr : Sr + 16 ≤ S)
    (hi : InitPre S iv pi m) (h : CommitPre rt S σ T pool wp cell sc startLoc msg m)
    (e : OodStart S σ T pool wp cell sc msg m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3267) ∧ ∃ σ' pv,
      StartPost rt S σ iv pi m st.data σ' pv ∧
      CommitPre rt S σ' T pool wp cell sc proveCommitLoc msg st.data ∧
      OodEntry S σ' T pool wp cell sc msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m))
        (announcedBytes (sizesOf m)) pv 8 st.data) ∨ Stp st) ⟨m, Host.addrOf (k + 2950)⟩ := by
  have hS : 8 ≤ S := by omega
  refine (ProverAsm.Transcript.X64Tier.Announce.start_spec hp hd hRS hSd hSr
    ⟨hi, proveFrame_of h e⟩).mono fun st hs => hs.imp_left fun ⟨hpc, σ', pv, hq⟩ => ⟨hpc, σ', pv, hq, ?_, ?_⟩
  · have a := quiet_of_start hq
    have hl := frameLive_quiet a start_slots h.2.2.2.1.1 hS e.frame h.2.2.2.2.2.1
    exact commitPre_quiet a start_slots hS (L' := proveCommitLoc.liveIn) h e hq.post.df ⟨hq.post.rbp, hl⟩
  · exact oodEntry_quiet (quiet_of_start hq) start_slots hS h e hq.post.ps hq.post.ground

#guard_axioms start_commit

end

end

end ProverAsm.Commit.X64.Ood.Entry
