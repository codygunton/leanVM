module

public import ProverAsm.Commit.X64.Ood.Entry.DropStep
public import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Heavy

/-!
# From the end of `layout::build` to the commitment

`drop_commit`: from 2656, where `layout::build` ends, to 3267, where the commitment starts, or the machine stops. The
code between is `drop_glue::<Trace>`, `Witness::committed_size` and the start of the transcript. `PoolReady`,
`PanicFree`, `RodataSafe`, the frame, the regions, the scratches and `IN_TASK = 0` go through: they are fields of
`CommitPre` and `OodStart` at 2656, and of `CommitPre` and `OodEntry` at 3267.

The premises at 2656, which the code before it owes: `CommitPre … startLoc` and `OodStart`; the trace at `536(%rsp)`,
its blocks live and apart; `LendOff`, that no block of the trace holds a byte that the commitment's facts speak of;
`LateIn`, what the code reads until 3267.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout (TraceAt traceBlocks DropTraceSpecNoStop)
open ProverAsm.Contract.Transcript
open ProverAsm.Layout.X64.Committed (SizePre sizeConsts size_spec)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.Transcript (digestSize)
open ProverAsm.Transcript.X64Tier (inRange_add)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {rs ro bs : List (BitVec 64 × Nat)}
  {slots : List (Nat × Nat)} {pv : VecHdr} {iv pi : Digest256} {p w : BitVec 64} {len : Nat}

/-- What the code from 2656 to 3267 reads off its frame, besides the round constants: the layout's placements, the
constants of `committed_size`, the IV in the program, the public input at `w`. -/
def lateReads (p : BitVec 64) (len : Nat) (w : BitVec 64) (m : MachineData) : List (BitVec 64 × Nat) :=
  (p, 24 * len) :: (ivAddr m, digestSize) :: (w, 48) ::
    sizeConsts.map fun c ↦ ((Kraken.label! c.1).toBitVec, c.2.length)

/-- **What the code from 2656 to 3267 reads**: as `committed_size`'s precondition; the IV at `184(%rbp)` and the public
input at `w`, off the stack and the frame; and no byte of these is the runtime's, on the stack or in a block of `bs`. -/
structure LateIn (S : Nat) (σ : RtState) (bs : List (BitVec 64 × Nat)) (iv pi : Digest256) (p : BitVec 64) (len : Nat)
    (w : BitVec 64) (m : MachineData) : Prop where
  size : SizePre p len w m
  iv : BytesAt m.dmem (ivAddr m) (digestBytes iv)
  pi : BytesAt m.dmem w (piBytes pi)
  noWrap : ∀ r ∈ [(ivAddr m, digestSize), (w, 48)], NoWrap r.1 r.2
  apart : ∀ r ∈ [(ivAddr m, digestSize), (w, 48)], Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 2888)
  off : ∀ q, InRegions (lateReads p len w m) q → ¬ σ.own q ∧ ¬ InRegions bs q ∧ ¬ scratchRet m S q

omit [Kraken.Labels] in
theorem piBytes_len (pi : Digest256) : (piBytes pi).length = 48 := by
  simp [piBytes, piWords, wordBytes]

/-- A word of the frame after a quiet piece that does not write it. -/
theorem quiet_word (a : Quiet rt S σ slots pv m σ' m') (hs : ∀ s ∈ slots, s.1 + s.2 ≤ 2888) (hstk : StackOk m S)
    (hS : 8 ≤ S) (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) {o : Nat} (ho : 8 ≤ o ∧ o + 8 ≤ 2888)
    (hoff : ∀ s ∈ slots, o + 8 ≤ s.1 ∨ s.1 + s.2 ≤ o) : frameWord m' o = frameWord m o := by
  refine a.word hstk hF.2.1 hF.1 hs (fun i hi => ?_) ho hoff
  have h1 : Fragment.InFrag m 2888 (frameAt m i) := by
    have := inRange_add (Fragment.fragBase m) (show i + 8 < 2888 + 8 by omega)
    rwa [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel] at this
  exact ⟨hF.isSome hstk hS h1, (hF.byte h1).1⟩

/-- **A byte of the frame after a quiet piece** that does not write it. -/
theorem quiet_byte (a : Quiet rt S σ slots pv m σ' m') (hs : ∀ s ∈ slots, s.1 + s.2 ≤ 2888) (hstk : StackOk m S)
    (hS : 8 ≤ S) (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) {o : Nat} (ho : 8 ≤ o ∧ o < 2888)
    (hoff : ∀ s ∈ slots, o < s.1 ∨ s.1 + s.2 ≤ o) : m'.dmem.get? (frameAt m o) = m.dmem.get? (frameAt m o) := by
  have hnw : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hN : (frameAt m o).toNat = (rspOf m).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hf : Fragment.InFrag m 2888 (frameAt m o) := by
    have := inRange_add (Fragment.fragBase m) (show o + 8 < 2888 + 8 by omega)
    rwa [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel] at this
  refine a.same _ ?_
  rintro (hx | hx | hx | hx)
  · exact (hF.byte hf).1 hx
  · exact not_none_of_some (hF.isSome hstk hS hf) hx
  · have e1 := Fragment.sub_toNat hstk.1
    have h1 := hstk.1
    unfold scratchRet at hx
    rw [inRange_iff (by rw [e1]; omega), e1, hN] at hx
    omega
  · obtain ⟨s, hs', h2, h3⟩ := slots_frag hF.2.1 hF.1 hs hx
    have := hoff s hs'
    rw [hN] at h2 h3
    omega

/-- The announced sizes after a quiet piece that does not write their slots. -/
theorem sizesOf_quiet (a : Quiet rt S σ slots pv m σ' m') (hs : ∀ s ∈ slots, s.1 + s.2 ≤ 2888) (hstk : StackOk m S)
    (hS : 8 ≤ S) (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro)
    (hoff : ∀ o ∈ sizeSlots, ∀ s ∈ slots, o + 8 ≤ s.1 ∨ s.1 + s.2 ≤ o) : sizesOf m' = sizesOf m := by
  have hb : ∀ o ∈ sizeSlots, 8 ≤ o ∧ o + 8 ≤ 2888 := by decide
  exact List.map_congr_left fun o ho => by rw [quiet_word a hs hstk hS hF (hb o ho) (hoff o ho)]

/-- **What the late code reads is there after the drop.** -/
theorem LateIn.drop (h : LateIn S σ bs iv pi p len w m) (a : Quiet rt S (lend σ bs) [] noVec m σ' m')
    (hstk : StackOk m S) (hS : 8 ≤ S) (hF : FragmentFrame (lend σ bs) pool wp cell T sc S 2888 rs m ro)
    (hbp : reg m' .rbp = reg m .rbp) :
    SizePre p len w m' ∧ BytesAt m'.dmem (ivAddr m') (digestBytes iv) ∧ BytesAt m'.dmem w (piBytes pi) := by
  have hget : ∀ q, InRegions (lateReads p len w m) q → (m.dmem.get? q).isSome →
      m'.dmem.get? q = m.dmem.get? q := fun q hq hm => a.same q (by
    obtain ⟨h1, h2, h3⟩ := h.off q hq
    rintro ((h4 | h4) | h4 | h4 | ⟨_, hr, _⟩)
    · exact h1 h4
    · exact h2 h4
    · exact not_none_of_some hm h4
    · exact h3 h4
    · cases hr)
  have hbytes : ∀ {x : BitVec 64} {b : List UInt8}, (x, b.length) ∈ lateReads p len w m → BytesAt m.dmem x b →
      BytesAt m'.dmem x b := fun hr hb i hi =>
    (hget _ ⟨_, hr, inRange_add _ hi⟩ (by rw [hb i hi]; rfl)).trans (hb i hi)
  have hz := h.size
  have hiv : ivAddr m' = ivAddr m := by show reg m' .rbp + _ = reg m .rbp + _; rw [hbp]
  have hfr : Mapped m'.dmem (rspOf m) 2888 := fun i hi => by
    have h1 : Fragment.InFrag m 2888 (rspOf m + BitVec.ofNat 64 i) := by
      have := inRange_add (Fragment.fragBase m) (show i + 8 < 2888 + 8 by omega)
      rwa [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel] at this
    exact a.kept _ (hF.byte h1).1 (hz.frame i hi)
  have hword : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 2888 → WordAt m.dmem (frameAt m o) 8 v →
      WordAt m'.dmem (frameAt m' o) 8 v := fun {o v} ho hv => by
    refine ⟨fun i hi => ?_, (quiet_word a no_slots.1 hstk hS hF ho fun _ h => (by cases h)).trans hv.2⟩
    have he : frameAt m' o + BitVec.ofNat 64 i = rspOf m + BitVec.ofNat 64 (o + i) := by
      show rspOf m' + BitVec.ofNat 64 o + BitVec.ofNat 64 i = _
      rw [a.rsp, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [he]
    exact hfr _ (by omega)
  refine ⟨⟨by rw [a.rsp]; exact hz.noWrap, by rw [a.rsp]; exact hfr, hword (by decide) hz.ptrW,
    hword (by decide) hz.lenW, hword (by decide) hz.inputW, hz.itemsNoWrap, fun i hi => ?_,
    by rw [a.rsp]; exact hz.itemsApart, fun c hc => ?_,
    hz.align⟩, ?_, ?_⟩
  · rw [hget _ ⟨_, List.mem_cons_self, inRange_add _ hi⟩ (hz.items i hi)]
    exact hz.items i hi
  · obtain ⟨h1, h2, h3⟩ := hz.consts c hc
    rw [a.rsp]
    exact ⟨hbytes (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨c, hc, rfl⟩)))) h1, h2, h3⟩
  · rw [hiv]
    refine hbytes ?_ h.iv
    rw [show (digestBytes iv).length = digestSize from ProverAsm.Commit.X64.Finish.length_digestBytes iv]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · refine hbytes ?_ h.pi
    rw [show (piBytes pi).length = 48 from piBytes_len pi]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

end

/-! ## The bytes that no piece writes -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ1 σ' : RtState} {m m1 m' : MachineData}
  {bs : List (BitVec 64 × Nat)} {slots : List (Nat × Nat)} {pv : VecHdr}

/-- **A byte that a piece from `m` leaves alone**: data memory that is none of the runtime's, in no block of `bs`, not
on the stack and not in the frame. -/
def Quieted (S : Nat) (σ : RtState) (m : MachineData) (bs : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  Safe σ m q ∧ ¬ InRegions bs q ∧ ¬ scratchRet m S q ∧ ¬ Fragment.InFrag m 2888 q

/-- The byte `q` is the runtime's, unmapped, or in a block of `bs`. -/
def Lent (σ : RtState) (m : MachineData) (bs : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bs q

/-- **What a piece says of the bytes that it leaves alone**: they are as before and still data memory, none of the
runtime's; and a live block at the end that has one of them was live before.

And what it says of all bytes: `own`, `newLive`, `gone`: the runtime's memory, the new live blocks and the unmapped
bytes at the end were the runtime's, unmapped or in `bs`; `same`: where memory may change; `keep`: each live block that
is not in `bs` stays live; `hole`: the hole stays unmapped. -/
structure Still (S : Nat) (σ : RtState) (m : MachineData) (bs : List (BitVec 64 × Nat)) (σ' : RtState)
    (m' : MachineData) : Prop where
  get : ∀ q, Quieted S σ m bs q → m'.dmem.get? q = m.dmem.get? q
  safe : ∀ q, Quieted S σ m bs q → Safe σ' m' q
  live : ∀ q, Quieted S σ m bs q → ∀ b ∈ σ'.live, InRange b.1 b.2 q → b ∈ σ.live
  threads : SameThreads σ σ'
  own : ∀ q, σ'.own q → Lent σ m bs q
  newLive : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → Lent σ m bs q
  gone : ∀ q, (m'.dmem.get? q).isNone → Lent σ m bs q
  same : SameOutside m.dmem m'.dmem fun q ↦ Lent σ m bs q ∨ scratchRet m S q ∨ Fragment.InFrag m 2888 q
  keep : ∀ b ∈ σ.live, b ∉ bs → b ∈ σ'.live
  hole : HoleKept m m'

theorem Quiet.still (a : Quiet rt S σ slots pv m σ' m') (hs : ∀ s ∈ slots, s.1 + s.2 ≤ 2888)
    (hnw : NoWrap (rspOf m) 2888) (h8 : 8 ≤ (rspOf m).toNat) : Still S σ m [] σ' m' where
  get _ h := a.get hnw h8 hs h.1 h.2.2.1 h.2.2.2
  safe _ h := (a.byte h.1).1
  live _ h b hb hq := (a.newLive b hb).resolve_right fun hx => (a.byte h.1).2 ⟨b, hx, hq⟩
  threads := a.threads
  own q h := (a.own q h).imp_right .inl
  newLive b hb := (a.newLive b hb).imp_right fun hx q hq => (a.block b hx q hq).imp_right .inl
  gone q hn := by
    by_cases ho : σ.own q
    · exact .inl ho
    · refine .inr (.inl ?_)
      by_contra hx
      exact not_none_of_some (a.kept q ho (by simpa using hx)) hn
  same := a.same.mono fun q hq => by
    rcases hq with hq | hq | hq | hq
    · exact .inl (.inl hq)
    · exact .inl (.inr (.inl hq))
    · exact .inr (.inl hq)
    · refine .inr (.inr ?_)
      obtain ⟨s, hs', h2, h3⟩ := slots_frag hnw h8 hs hq
      have h4 := hs s hs'
      unfold NoWrap at hnw
      unfold Fragment.InFrag
      rw [inRange_iff (by rw [Fragment.fragBase_toNat h8]; omega), Fragment.fragBase_toNat h8]
      omega
  keep b hb _ := a.live b hb
  hole := a.hole

omit [Kraken.Labels] in
/-- A piece from the state in which the runtime already has the blocks `bs`. -/
theorem Still.lent (h : Still S (lend σ bs) m [] σ' m') : Still S σ m bs σ' m' := by
  have hq : ∀ q, Quieted S σ m bs q → Quieted S (lend σ bs) m [] q := fun q h =>
    ⟨⟨h.1.1, fun ho => ho.elim h.1.2 h.2.1⟩, fun ⟨_, hr, _⟩ => (by cases hr), h.2.2⟩
  have hl : ∀ q, Lent (lend σ bs) m [] q → Lent σ m bs q := by
    rintro q ((hx | hx) | hx | ⟨_, hr, _⟩)
    · exact .inl hx
    · exact .inr (.inr hx)
    · exact .inr (.inl hx)
    · cases hr
  exact ⟨fun q hx => h.get q (hq q hx), fun q hx => h.safe q (hq q hx),
    fun q hx b hb hin => (mem_lend.mp (h.live q (hq q hx) b hb hin)).1, h.threads, fun q hx => hl q (h.own q hx),
    fun b hb => (h.newLive b hb).imp (fun hx => (mem_lend.mp hx).1) fun hx q hin => hl q (hx q hin),
    fun q hx => hl q (h.gone q hx), h.same.mono fun q => Or.imp_left (hl q),
    fun b hb hn => h.keep b (mem_lend.mpr ⟨hb, hn⟩) List.not_mem_nil, h.hole⟩

omit [Kraken.Labels] in
theorem Still.trans (h1 : Still S σ m bs σ1 m1) (hr : rspOf m1 = rspOf m) (h2 : Still S σ1 m1 [] σ' m') :
    Still S σ m bs σ' m' := by
  have hq : ∀ q, Quieted S σ m bs q → Quieted S σ1 m1 [] q := fun q h => by
    refine ⟨h1.safe q h, fun ⟨_, hr, _⟩ => (by cases hr), ?_, ?_⟩
    · unfold scratchRet
      rw [hr]
      exact h.2.2.1
    · unfold Fragment.InFrag Fragment.fragBase
      rw [hr]
      exact h.2.2.2
  have hl : ∀ q, Lent σ1 m1 [] q → Lent σ m bs q := by
    rintro q (hx | hx | ⟨_, hr, _⟩)
    · exact h1.own q hx
    · exact h1.gone q hx
    · cases hr
  refine ⟨fun q hx => (h2.get q (hq q hx)).trans (h1.get q hx), fun q hx => h2.safe q (hq q hx),
    fun q hx b hb hin => h1.live q hx b (h2.live q (hq q hx) b hb hin) hin, h1.threads.trans h2.threads,
    fun q hx => hl q (h2.own q hx), fun b hb => (h2.newLive b hb).elim (h1.newLive b) fun hx => .inr fun q hin =>
      hl q (hx q hin), fun q hx => hl q (h2.gone q hx),
    fun q hx => (h2.same q fun hy => hx (hy.imp (hl q) fun hy => ?_)).trans (h1.same q hx),
    fun b hb hn => h2.keep b (h1.keep b hb hn) List.not_mem_nil, fun q hx hn => h2.hole q hx (h1.hole q hx hn)⟩
  unfold scratchRet Fragment.InFrag Fragment.fragBase at hy ⊢
  rwa [hr] at hy

end

section
variable [Host] {rt : Runtime} {S Sd Sr : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m : MachineData} {k : Nat} {iv pi : Digest256} {p w : BitVec 64} {len : Nat}

/-- The slots of the frame that the code from 2658 to 3267 writes: those of `committed_size` and of the transcript's
start. -/
def lateSlots : List (Nat × Nat) := (192, 32) :: (initSlots ++ announceSlots)

/-- **From 2656 to the commitment, with the frame and the stops `Stp` of the proof's growth**: `drop_commit`, and each byte of the frame off `lateSlots` is as at
2656. -/
theorem drop_commit_to {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {kd : Nat}
    (hd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hRS : ProverAsm.Runtime.X64.ReserveFs.ReserveFull Stp rt Sr) (hdrop : DropTraceSpecNoStop rt Sd) (hSd : Sd + 8 ≤ S)
    (hSx : ProverAsm.Statement.TranscriptTier.duplexStack + 16 ≤ S) (hSr : Sr + 16 ≤ S)
    (h : CommitPre rt S σ T pool wp cell sc startLoc msg m) (e : OodStart S σ T pool wp cell sc msg m)
    (htr : ∃ tr bc n, TraceAt m.dmem (frameAt m 536) tr bc n)
    (hreg : Regions σ m S ((frameAt m 536, 224) :: traceBlocks m.dmem (frameAt m 536)))
    (hb : LendOff σ S T pool wp cell sc msg (traceBlocks m.dmem (frameAt m 536)) m)
    (hl : LateIn S σ (traceBlocks m.dmem (frameAt m 536)) iv pi p len w m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3267) ∧ ∃ σ1 m1 σ' pv,
      rspOf m1 = rspOf m ∧ (∀ r, calleeSaved r = true → reg m1 r = reg m r) ∧
      proveCommitLoc.msg st.data = proveCommitLoc.msg m ∧
      (Still S σ m (traceBlocks m.dmem (frameAt m 536)) σ' st.data ∧
        ∀ q, InRegions (pv.block 1) q → Lent σ m (traceBlocks m.dmem (frameAt m 536)) q) ∧
      StartPost rt S σ1 iv pi m1 st.data σ' pv ∧
      CommitPre rt S σ' T pool wp cell sc proveCommitLoc msg st.data ∧
      OodEntry S σ' T pool wp cell sc msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m))
        (announcedBytes (sizesOf m)) pv 8 st.data ∧
      ∀ o, 8 ≤ o ∧ o < 2888 → (∀ s ∈ lateSlots, o < s.1 ∨ s.1 + s.2 ≤ o) →
        st.data.dmem.get? (frameAt m o) = m.dmem.get? (frameAt m o)) ∨ Stp st) ⟨m, Host.addrOf (k + 2656)⟩ := by
  have hS : 8 ≤ S := by omega
  have hRt := h.2.2.2.1
  have hstk := hRt.1
  have hla := hRt.2.2.1
  have hpl := commitPre_lend h hb fun q ⟨b, hbs, hq⟩ =>
    Fragment.not_scratchRet_of_offStack hstk (hreg.1 b (List.mem_cons_of_mem _ hbs)).1 hq
  have hel := oodStart_lend e hla hb
  refine Eventually.bind (drop_quiet hp hdrop hSd hRt h.2.1 e.frame h.1 htr hreg hb.live) ?_
  rintro ⟨m1, pc1⟩ ⟨hpc1, σ1, a1, hinv1, hdf1, hsav1⟩
  obtain rfl : pc1 = _ := hpc1
  dsimp only at a1 hinv1 hdf1 hsav1
  have h1 : CommitPre rt S σ1 T pool wp cell sc startLoc msg m1 :=
    CommitPre.swapRt (commitPre_quiet a1 no_slots hS (L' := frameLive) hpl hel hdf1
      (frameLive_quiet a1 no_slots hstk hS hel.frame hpl.2.2.2.2.2.1)) hinv1
  have e1 := oodStart_quiet a1 no_slots hS hpl hel
  obtain ⟨z1, iv1, pi1⟩ := hl.drop a1 hstk hS hel.frame (hsav1 .rbp rfl)
  have hsz1 := sizesOf_quiet a1 no_slots.1 hstk hS hel.frame fun _ _ _ h => (by cases h)
  refine Eventually.bind (size_spec hp z1) ?_
  rintro ⟨m2, pc2⟩ ⟨hpc2, hK, h9⟩
  obtain rfl : pc2 = _ := hpc2
  dsimp only at hK h9
  have hRt1 := h1.2.2.2.1
  have a2 := quiet_of_size hRt1 hS e1.frame hK
  have hso : SlotsOk [(192, 32)] := by constructor <;> decide
  have h2 : CommitPre rt S σ1 T pool wp cell sc startLoc msg m2 :=
    commitPre_quiet a2 hso hS (L' := frameLive) h1 e1 (hK.df.trans hdf1)
      (frameLive_quiet a2 hso hRt1.1 hS e1.frame h1.2.2.2.2.2.1)
  have e2 := oodStart_quiet a2 hso hS h1 e1
  have hsz2 := sizesOf_quiet a2 hso.1 hRt1.1 hS e1.frame (by decide)
  have hsav2 : ∀ r, calleeSaved r = true → reg m2 r = reg m r := fun r hr => (hK.saved.1 r hr).trans (hsav1 r hr)
  have hrsp : rspOf m2 = rspOf m := hK.rsp.trans a1.rsp
  have hiv2 : ivAddr m2 = ivAddr m := by show reg m2 .rbp + _ = reg m .rbp + _; rw [hsav2 .rbp rfl]
  have hiv1 : ivAddr m1 = ivAddr m := by show reg m1 .rbp + _ = reg m .rbp + _; rw [hsav1 .rbp rfl]
  have hfar : ∀ {x : BitVec 64} {b : List UInt8}, NoWrap x b.length →
      Apart x b.length (rspOf m - BitVec.ofNat 64 S) (S + 2888) → BytesAt m1.dmem x b → BytesAt m2.dmem x b :=
    fun hn ha hb i hi => by
      refine (hK.far z1 hn ?_ hi).trans (hb i hi)
      rw [a1.rsp]
      have h3 := Fragment.sub_toNat hstk.1
      have h4 := hstk.1
      unfold Apart at ha ⊢
      omega
  have hPF := proveFrame_of h2 e2
  have hi : InitPre S iv pi m2 := by
    refine ⟨h2.1, h2.2.1, h2.2.2.2.1.1, hPF.noWrap, hPF.frame, hPF.rc, ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩
    · rw [hiv2]
      refine hfar ?_ ?_ (hiv1 ▸ iv1)
      · rw [ProverAsm.Commit.X64.Finish.length_digestBytes]
        exact hl.noWrap _ List.mem_cons_self
      · rw [ProverAsm.Commit.X64.Finish.length_digestBytes]
        exact hl.apart _ List.mem_cons_self
    · rw [h9]
      refine hfar ?_ ?_ pi1
      · rw [piBytes_len]
        exact hl.noWrap _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [piBytes_len]
        exact hl.apart _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hPF.rcNoWrap
      · rw [hiv2, h9] at hr
        exact hl.noWrap r hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hPF.rcApart
      · rw [hiv2, h9] at hr
        rw [hrsp]
        exact hl.apart r hr
  refine (start_commit hp hd hRS hSx hSr hi h2 e2).mono fun st hs => hs.imp_left ?_
  rintro ⟨hpc, σ', pv, hq, hc, ho⟩
  rw [hsz2, hsz1] at ho
  have hw : frameWord st.data 1832 = frameWord m 1832 :=
    ((quiet_of_start hq).words start_slots h2.2.2.2.1.1 hS e2.frame 1832 (by decide)).trans
      ((a2.words hso hRt1.1 hS e1.frame 1832 (by decide)).trans (a1.words no_slots hstk hS hel.frame 1832 (by decide)))
  have hnw1 : NoWrap (rspOf m1) 2888 := e1.frame.2.1
  have hnw2 : NoWrap (rspOf m2) 2888 := e2.frame.2.1
  have hst1 := (a1.still no_slots.1 hel.frame.2.1 hel.frame.1).lent.trans a1.rsp (a2.still hso.1 hnw1 e1.frame.1)
  have hst := hst1.trans hrsp ((quiet_of_start hq).still start_slots.1 hnw2 e2.frame.1)
  refine ⟨hpc, σ1, m2, σ', pv, hrsp, hsav2, congrArg (BitVec.ofNat 64) hw, ⟨hst, fun q ⟨b, hb, hin⟩ =>
    ((quiet_of_start hq).block b hb q hin).elim (hst1.own q) (hst1.gone q)⟩, hq, hc, ho, fun o ho' hoff => ?_⟩
  have r1 := quiet_byte (quiet_of_start hq) start_slots.1 h2.2.2.2.1.1 hS e2.frame ho' fun s hs =>
    hoff s (List.mem_cons_of_mem _ hs)
  have r2 := quiet_byte a2 hso.1 hRt1.1 hS e1.frame ho' fun s hs => hoff s (List.mem_singleton.mp hs ▸ List.mem_cons_self)
  have r3 := quiet_byte a1 no_slots.1 hstk hS hel.frame ho' fun _ hs => (by cases hs)
  rw [show frameAt m2 o = frameAt m o by unfold frameAt; rw [hrsp]] at r1
  rw [show frameAt m1 o = frameAt m o by unfold frameAt; rw [a1.rsp]] at r2
  exact r1.trans (r2.trans r3)

/-- **From 2656 to the commitment, with the frame**: `drop_commit`, and each byte of the frame off `lateSlots` is as at
2656. -/
theorem drop_commit_frame (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {kd kr kf : Nat}
    (hd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hdrop : DropTraceSpecNoStop rt Sd) (hSd : Sd + 8 ≤ S)
    (hSx : ProverAsm.Statement.TranscriptTier.duplexStack + 16 ≤ S) (hSr : Sr + 96 ≤ S)
    (h : CommitPre rt S σ T pool wp cell sc startLoc msg m) (e : OodStart S σ T pool wp cell sc msg m)
    (htr : ∃ tr bc n, TraceAt m.dmem (frameAt m 536) tr bc n)
    (hreg : Regions σ m S ((frameAt m 536, 224) :: traceBlocks m.dmem (frameAt m 536)))
    (hb : LendOff σ S T pool wp cell sc msg (traceBlocks m.dmem (frameAt m 536)) m)
    (hl : LateIn S σ (traceBlocks m.dmem (frameAt m 536)) iv pi p len w m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3267) ∧ ∃ σ1 m1 σ' pv,
      rspOf m1 = rspOf m ∧ (∀ r, calleeSaved r = true → reg m1 r = reg m r) ∧
      proveCommitLoc.msg st.data = proveCommitLoc.msg m ∧
      (Still S σ m (traceBlocks m.dmem (frameAt m 536)) σ' st.data ∧
        ∀ q, InRegions (pv.block 1) q → Lent σ m (traceBlocks m.dmem (frameAt m 536)) q) ∧
      StartPost rt S σ1 iv pi m1 st.data σ' pv ∧
      CommitPre rt S σ' T pool wp cell sc proveCommitLoc msg st.data ∧
      OodEntry S σ' T pool wp cell sc msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m))
        (announcedBytes (sizesOf m)) pv 8 st.data ∧
      ∀ o, 8 ≤ o ∧ o < 2888 → (∀ s ∈ lateSlots, o < s.1 ∨ s.1 + s.2 ≤ o) →
        st.data.dmem.get? (frameAt m o) = m.dmem.get? (frameAt m o)) ∨ AllocStop st) ⟨m, Host.addrOf (k + 2656)⟩ :=
  drop_commit_to hp hd (ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec hr hf hmal hre (Nat.le_refl _)).full hdrop hSd hSx (by omega) h e htr hreg hb hl

/-- **From 2656 to the commitment.** `m1` is the state at 2950: the transcript's part of the result speaks of it. The
announced sizes are the frame's words at 2656, and the message's address is as there: `witness_msgNe` says at 2656 that
it is not 0. `Still`: what the code between the two states leaves alone. The last clause with it: where the proof's
block comes from. -/
theorem drop_commit (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {kd kr kf : Nat}
    (hd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hdrop : DropTraceSpecNoStop rt Sd) (hSd : Sd + 8 ≤ S)
    (hSx : ProverAsm.Statement.TranscriptTier.duplexStack + 16 ≤ S) (hSr : Sr + 96 ≤ S)
    (h : CommitPre rt S σ T pool wp cell sc startLoc msg m) (e : OodStart S σ T pool wp cell sc msg m)
    (htr : ∃ tr bc n, TraceAt m.dmem (frameAt m 536) tr bc n)
    (hreg : Regions σ m S ((frameAt m 536, 224) :: traceBlocks m.dmem (frameAt m 536)))
    (hb : LendOff σ S T pool wp cell sc msg (traceBlocks m.dmem (frameAt m 536)) m)
    (hl : LateIn S σ (traceBlocks m.dmem (frameAt m 536)) iv pi p len w m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3267) ∧ ∃ σ1 m1 σ' pv,
      rspOf m1 = rspOf m ∧ (∀ r, calleeSaved r = true → reg m1 r = reg m r) ∧
      proveCommitLoc.msg st.data = proveCommitLoc.msg m ∧
      (Still S σ m (traceBlocks m.dmem (frameAt m 536)) σ' st.data ∧
        ∀ q, InRegions (pv.block 1) q → Lent σ m (traceBlocks m.dmem (frameAt m 536)) q) ∧
      StartPost rt S σ1 iv pi m1 st.data σ' pv ∧
      CommitPre rt S σ' T pool wp cell sc proveCommitLoc msg st.data ∧
      OodEntry S σ' T pool wp cell sc msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m))
        (announcedBytes (sizesOf m)) pv 8 st.data) ∨ AllocStop st) ⟨m, Host.addrOf (k + 2656)⟩ :=
  (drop_commit_frame hp hd hr hf hmal hre hdrop hSd hSx hSr h e htr hreg hb hl).mono fun _ hs => hs.imp_left
    fun ⟨hpc, σ1, m1, σ', pv, h1, h2, h3, h4, h5, h6, h7, _⟩ => ⟨hpc, σ1, m1, σ', pv, h1, h2, h3, h4, h5, h6, h7⟩

end

end

#guard_axioms drop_commit_to
#guard_axioms drop_commit_frame
#guard_axioms drop_commit

end ProverAsm.Commit.X64.Ood.Entry
