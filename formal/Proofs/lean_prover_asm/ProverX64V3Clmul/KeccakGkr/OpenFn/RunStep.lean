module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Facts
public import ProverX64V3Clmul.KeccakGkr.Prove.Run
public import ProverAsm.Commit.X64.Keep.RunInit
public import ProverAsm.Transcript.X64Tier.Common

/-!
# The steps of `open`'s run (x86-64)

How `ORun` goes from one state to the next:

- `ORun.entry`: at the entry;
- `ORun.writePs`, `ORun.write`: the function's own writes, or a callee's that writes only there: on the stack, in the result, in the blocks that the run holds;
- `ORun.call`: a call into the runtime or into the transcript, as a `Frame` from the call. It may take blocks and hand out new ones;
- `ORun.rd_get`: the bytes of the witness and of the constants keep their values.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.KeccakGkr.Prove (psAt_keep eq_add_of_inRange not_unm_of_isSome psBlocks_pos vecBlock_pos inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (Frame.drop_born Frame.drop_gift since_give inRange_first line_pos live_disj)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- A byte of the transcript's `288` bytes or of one of its blocks, the proof's block `pv`. -/
def PsB (c : OCall) (pv : VecHdr) (p : BitVec 64) : Prop := InRange c.ps psSize p ∨ InRegions (hT c pv).blocks p

/-- A byte that the runtime owns, or that is not data memory. -/
def Born (σ : RtState) (d : DataMem) (p : BitVec 64) : Prop := σ.own p ∨ (d.get? p).isNone

/-- The bytes that a callee may write are on the call's stack. -/
theorem scratch_ret {m : MachineData} {n : Nat} {a : BitVec 64} (h : scratch m n a) : scratchRet m n a := Nat.lt_add_right 8 h

end

public section

variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d d' : MachineData}

omit [Kraken.Labels] in
/-- A byte of the proof's block is one of the transcript's blocks. -/
theorem block_blocks {h : PsHeap} {p : BitVec 64} (hp : InRegions (h.proof.block 1) p) : InRegions h.blocks p := by
  obtain ⟨r, hr, hin⟩ := hp
  exact ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hin⟩

omit [Kraken.Labels] in
/-- A block of the transcript is the proof's or one of the openings', which the call does not change. -/
theorem hT_blocks {b : Region} (hb : b ∈ (hT c pv).blocks) : b ∈ pv.block 1 ∨ (b ∈ c.h.blocks ∧ ∀ pv', b ∈ (hT c pv').blocks) := by
  simp only [hT, PsHeap.blocks, List.mem_append] at hb ⊢
  rcases hb with (hb | hb) | hb
  · exact .inl hb
  · exact .inr ⟨.inl (.inr hb), fun _ ↦ .inl (.inr hb)⟩
  · exact .inr ⟨.inr hb, fun _ ↦ .inr hb⟩

omit [Kraken.Labels] in
/-- A byte of the proof's old block is one that the call gives back. -/
theorem takes_proof {p : BitVec 64} (hp : InRegions (c.h.proof.block 1) p) : InRegions c.takes p := hp.imp fun _ h ↦ ⟨List.mem_append_left _ h.1, h.2⟩

omit [Kraken.Labels] in
theorem takes_cases {p : BitVec 64} (hp : InRegions c.takes p) : InRegions (c.h.proof.block 1) p ∨ InRegions c.mv.taken p := by
  obtain ⟨b, hb, h⟩ := hp
  exact (List.mem_append.mp hb).imp (fun hb ↦ ⟨b, hb, h⟩) fun hb ↦ ⟨b, hb, h⟩

omit [Kraken.Labels] in
/-- A byte of the blocks that the call takes is none of a range that is off the proof's block and the precondition's regions. -/
theorem takes_off {p : BitVec 64} (h4 : ¬InRegions c.h.blocks p) (hr : ¬InRegions c.rs p) : ¬InRegions c.takes p := fun h ↦
  (takes_cases h).elim (fun h ↦ h4 (block_blocks h)) fun h ↦ hr (h.imp fun _ h ↦ ⟨taken_rs h.1, h.2⟩)

/-- A byte of one of the entry's lines is one of the dispatch's shared bytes. -/
theorem oldLine_shared {p : BitVec 64} (hp : oldLine c p) : c.X.Shared c.lines c.m0.dmem p := .inl (.inr (.inr hp))

namespace OEntry

variable (he : OEntry c)
include he

/-- The transcript's blocks were live at the entry. -/
theorem psBlocks_live : ∀ b ∈ c.h.blocks, b ∈ c.σ.live := by
  intro b hb
  obtain ⟨-, hpv, -, hobl, hsl, hslots, -⟩ := he.psAt
  simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap] at hb
  rcases hb with (hb | hb) | ⟨s, hs, hb⟩
  · exact (hpv.2.1 b hb).1
  · exact (hobl b hb).1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact ((hslots i (by rw [← hsl]; exact hi) hi).2.1 b hb).1

/-- The return address is on the call's stack, above the bytes that a callee may write. -/
theorem ret_byte {i : Nat} (hi : i < 8) : scratchRet c.m0 c.N (rspOf c.m0 + BitVec.ofNat 64 i) ∧ ¬scratch c.m0 c.N (rspOf c.m0 + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, -, -⟩ := he.rsp_toNat
  unfold scratchRet scratch InRange
  have : rspOf c.m0 + BitVec.ofNat 64 i - (rspOf c.m0 - BitVec.ofNat 64 c.N) = BitVec.ofNat 64 (c.N + i) := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A byte of a live block of the entry was none the runtime's and data memory. -/
theorem live_off {b : Region} (hb : b ∈ c.σ.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬c.σ.own p ∧ ¬Unm c.m0 p := by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
  exact ⟨he.rt.2.2.1.1 b hb i hi, not_unm_of_isSome ((he.rt.2.2.1.2.2 b hb).1 i hi)⟩

/-- The transcript's `288` bytes are data memory. -/
theorem ps_mapped {p : BitVec 64} (hp : InRange c.ps psSize p) : (c.m0.dmem.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
  exact ProverAsm.Transcript.X64Tier.ProverStateAt.mapped he.psAt (c.ps, psSize) List.mem_cons_self i hi

/-- What the run may hand out is off the stack, the transcript's `288` bytes, and the objects that the call was given. -/
theorem prov_off {p : BitVec 64} (hp : Prov c p) : ¬scratchRet c.m0 c.N p ∧ ¬InRange c.ps psSize p ∧ ¬InRegions c.objs p := by
  rcases hp with hp | hp | hp | hp
  · exact ⟨fun h ↦ he.rt.2.2.2.1 p h hp, fun h ↦ (he.rcPsOff p (.inr h)).2 hp, fun h ↦ (he.rsOff p h).2.2.2.2.1 hp⟩
  · refine ⟨fun h ↦ not_unm_of_isSome (he.stack_mapped h) hp, fun h ↦ not_unm_of_isSome (he.ps_mapped h) hp, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
    exact not_unm_of_isSome ((he.rsOk r hr).2 i hi) hp
  · have hs := oldLine_shared hp
    exact ⟨fun h ↦ he.shared p (.inl h) hs, fun h ↦ he.shared p (.inr (.inr (.inl h))) hs, fun h ↦ he.shared p (.inr (.inr (.inr (.inl h)))) hs⟩
  · rcases takes_cases hp with hp | hp
    · have hb := block_blocks hp
      refine ⟨(he.psOff p (.inr hb)).1, fun h ↦ ?_, fun h ↦ (he.rsOff p h).2.2.2.1 hb⟩
      obtain ⟨b, hb', hin⟩ := hp
      obtain ⟨-, -, -, -, -, -, hdis⟩ := he.psAt
      have hm : b ∈ c.h.blocks := by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb')
      have := (List.pairwise_cons.mp hdis.2).1 b hm
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart this he.psNoWrap (he.rt.2.2.1.2.2 b (he.psBlocks_live b hm)).2.1 hin h
    · have h1 := he.rsOffAll p (hp.imp fun _ h ↦ ⟨taken_rs h.1, h.2⟩)
      refine ⟨h1.1, h1.2.2.1, fun ⟨r, hr, h⟩ ↦ ?_⟩
      obtain ⟨b, hb, hin⟩ := hp
      have hpw := he.rsPair
      rw [rs_perm] at hpw
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_append.mp hpw).2.2 r hr b hb) (he.rsOk r hr).1 (he.rsAll b (taken_rs hb)).1 hin h

/-- A block of the entry that was live, of positive size, neither the proof's nor a line, has none of its bytes from what the run may hand out. -/
theorem live_notProv {b : Region} (hb : b ∈ c.σ.live) (h1 : b ∉ c.takes) (h2 : ∀ i < c.X.T, b ≠ lineBlock (c.lines i)) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬Prov c p := by
  rintro (h | h | ⟨i, hi, h⟩ | ⟨b', hb', h⟩)
  · exact (he.live_off hb hp).1 h
  · exact (he.live_off hb hp).2 h
  · exact live_disj he.rt.2.2.1 hb ((he.disp.tls i hi).2.1 (line_pos h)) (h2 i hi) hp h
  · refine live_disj he.rt.2.2.1 hb ((List.mem_append.mp hb').elim (fun hb' ↦ he.psBlocks_live b' (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb'))) fun hb' ↦
      he.live b' (List.mem_append_right _ hb')) (fun e ↦ h1 (e ▸ hb')) hp h

/-- **A read byte, data memory at the entry, is none the run may hand out.** -/
theorem rd_notProv {p : BitVec 64} (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) : ¬Prov c p := by
  obtain ⟨ho, -, hr, -, hb, hx, -⟩ := he.rd p hp
  rintro (h | h | h | h)
  · exact ho h
  · exact not_unm_of_isSome hm h
  · exact hx (oldLine_shared h)
  · exact (takes_cases h).elim (fun h ↦ hb (block_blocks h)) fun h ↦ hr (h.imp fun _ h ↦ ⟨taken_rs h.1, h.2⟩)

/-- A read byte is none of the bytes that the run writes. -/
theorem rd_notWr {p : BitVec 64} (hp : c.Rd p) : ¬Wr c p := by
  obtain ⟨-, hs, hr, hps, -, hx, -⟩ := he.rd p hp
  rintro (h | h | h | h)
  · exact hs (scratch_ret h)
  · exact hr ⟨_, List.mem_cons_self .., h⟩
  · exact hps h
  · exact hx (.inl h)

end OEntry

/-- An object of the call is off the blocks that it takes. -/
theorem objs_takes (he : OEntry c) {p : BitVec 64} (hr : InRegions c.objs p) : ¬InRegions c.takes p := fun h ↦
  (he.prov_off (.inr (.inr (.inr h)))).2.2 hr

/-- **At the entry**: the run's own state, the entry's lines, the moved blocks. -/
theorem ORun.entry (he : OEntry c) : ORun c c.lines c.mv.taken c.sp c.pf c.h.proof c.σ c.m0 where
  frame := Frame.refl he.rt
  ret := rfl
  hole := .refl _
  keep _ h _ _ _ := h
  blocks b h := ⟨he.live b (List.mem_append_right _ h), he.takenPos b h, fun _ hp ↦ .inr (.inr (.inr ⟨b, List.mem_append_right _ h, hp⟩))⟩
  blApart := by
    have hpw := he.rsPair
    rw [rs_perm] at hpw
    exact (List.pairwise_append.mp hpw).2.1
  newLive _ h h' := absurd h h'
  blOff b h p hp := by
    have hr : InRegions c.rs p := ⟨b, taken_rs h, hp⟩
    have h1 := he.rsOffAll p hr
    exact ⟨he.sharedAll p (.inr (.inr (.inr (.inl hr)))), h1.2.2.1, h1.2.2.2.1⟩
  disp := he.disp
  linesFrom i hi _ hp := .inr (.inr (.inl ⟨i, hi, hp⟩))
  stackX q hq := he.shared q (hq.elim .inl fun h ↦ .inr (.inr (h.elim .inl fun h ↦ .inr (h.elim .inr .inl))))
  ps := he.psAt
  argsX q hq := (he.facts.args q hq).2.2.2.2.1
  pvFrom _ h := .inr (.inr (.inr (takes_proof h)))
  since _ := .refl

/-- A byte that the runtime owns now, or that is not data memory now, is from what the run may hand out. -/
theorem ORun.born (h : ORun c lines bl sp' pf' pv σc d) {p : BitVec 64} (hp : Born σc d.dmem p) : Prov c p := by
  rcases hp with hp | hp
  · exact (h.frame.2.2.2.2.1 p hp).imp_right fun h ↦ h.imp_right id
  · rcases h.frame.none_at hp with (h' | h') | h'
    · exact .inl h'
    · exact .inr (.inr h')
    · exact .inr (.inl h')

/-- The call's stack stays data memory. -/
theorem ORun.stackMapped (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {p : BitVec 64} (hp : scratchRet c.m0 c.N p) : (d.dmem.get? p).isSome :=
  h.frame.1 p (fun h' ↦ (he.prov_off (h'.imp_right .inr)).1 hp) (he.stack_mapped hp)

/-- The transcript's blocks are live along the run. -/
theorem ORun.psLive (h : ORun c lines bl sp' pf' pv σc d) : ∀ b ∈ (hT c pv).blocks, b ∈ σc.live := by
  intro b hb
  obtain ⟨-, hpv, -, hobl, hsl, hslots, -⟩ := h.ps
  simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap] at hb
  rcases hb with (hb | hb) | ⟨s, hs, hb⟩
  · exact (hpv.2.1 b hb).1
  · exact (hobl b hb).1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact ((hslots i (by rw [← hsl]; exact hi) hi).2.1 b hb).1

/-- A byte of a live block is none the runtime's, data memory, and no byte of a GOT slot. -/
theorem ORun.live_off (h : ORun c lines bl sp' pf' pv σc d) {b : Region} (hb : b ∈ σc.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬Born σc d.dmem p := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  rintro (h' | h')
  · exact h.frame.2.2.1.1 b hb j hj h'
  · exact not_isNone_of_isSome ((h.frame.2.2.1.2.2 b hb).1 j hj) h'

/-- The transcript, its blocks, the objects that the call was given and the stack are not the runtime's and are data memory. -/
theorem ORun.fix_off (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {p : BitVec 64} (hp : scratchRet c.m0 c.N p ∨ PsB c pv p ∨ InRegions c.objs p) :
    ¬Born σc d.dmem p := fun hb ↦ by
  have := he.prov_off (h.born hb)
  rcases hp with hp | (hp | ⟨b, hb', hp⟩) | hp
  · exact this.1 hp
  · exact this.2.1 hp
  · exact h.live_off (h.psLive b hb') hp hb
  · exact this.2.2 hp

/-- A shared byte is not the runtime's and is data memory. -/
theorem ORun.shared_off (h : ORun c lines bl sp' pf' pv σc d) {p : BitVec 64} (hp : c.X.Shared lines d.dmem p) : ¬Born σc d.dmem p := fun hb ↦
  hb.elim (h.disp.own p hp).1 (not_isNone_of_isSome (h.disp.mapped p hp))

/-- None of the run's blocks is on the stack, in the transcript or in the objects that the call was given. -/
theorem ORun.block_off (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {b : Region} (hb : b ∈ bl) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    ¬scratchRet c.m0 c.N p ∧ ¬PsB c pv p ∧ ¬InRegions c.objs p :=
  have := he.prov_off ((h.blocks b hb).2.2 p hp)
  ⟨this.1, fun h' ↦ h'.elim this.2.1 (h.blOff b hb p hp).2.2, this.2.2⟩

/-- The stack and the objects that the call was given are off the transcript and its blocks, whichever the proof's block is now. -/
theorem ORun.obj_ps (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {p : BitVec 64} (hp : scratchRet c.m0 c.N p ∨ InRegions c.objs p) : ¬PsB c pv p := by
  rintro (h' | ⟨b, hb, hin⟩)
  · exact hp.elim (he.psOff p (.inl h')).1 fun hr ↦ (he.rsOff p hr).2.2.1 h'
  · rcases hT_blocks hb with hb | ⟨hb, -⟩
    · have := he.prov_off (h.pvFrom p ⟨b, hb, hin⟩)
      exact hp.elim this.1 this.2.2
    · exact hp.elim (he.psOff p (.inr ⟨b, hb, hin⟩)).1 fun hr ↦ (he.rsOff p hr).2.2.2.1 ⟨b, hb, hin⟩

omit [Kraken.Labels] in
/-- The result's bytes are among the objects that the call was given. -/
theorem out_rs {p : BitVec 64} (hp : InRange c.out 48 p) : InRegions c.objs p := ⟨_, List.mem_cons_self .., hp⟩

/-- No byte of a GOT slot is on the stack, in the objects that the call was given, or in a live block. -/
theorem ORun.got_off (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬scratchRet c.m0 c.N (gotAddr l + BitVec.ofNat 64 i) ∧ ¬InRegions c.objs (gotAddr l + BitVec.ofNat 64 i) ∧
      ¬InRange c.ps psSize (gotAddr l + BitVec.ofNat 64 i) ∧ ∀ b ∈ σc.live, ¬InRange b.1 b.2 (gotAddr l + BitVec.ofNat 64 i) :=
  ⟨he.rt.2.2.2.2.2 l hl i hi, fun hr ↦ (he.rsOff _ hr).2.2.2.2.2 l hl i hi (by unfold InRange; simp), he.psGot l hl i hi,
    fun b hb ↦ h.frame.2.2.2.2.2.1.2.1 b hb l hl i hi⟩

/-- **Writes of the function's own**, on the stack below the return address, in the result, in the run's blocks or in the transcript's record, which then has the transcript `sp2`, `pf2`. -/
theorem ORun.writePs {sp2 : Sponge} {pf2 : List UInt8} (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hk : Kept d.dmem d'.dmem) {Wk : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem Wk)
    (hW : ∀ p, Wk p → scratch c.m0 c.N p ∨ InRange c.out 48 p ∨ InRange c.ps psSize p ∨ ∃ b ∈ bl, InRange b.1 b.2 p)
    (hps : ProverStateAt σc d'.dmem c.ps sp2 pf2 c.os (hT c pv)) : ORun c lines bl sp2 pf2 pv σc d' := by
  -- Where the function writes: none the runtime's, no GOT slot, none shared.
  have hfix : ∀ p, Wk p → scratchRet c.m0 c.N p ∨ InRegions c.objs p ∨ InRange c.ps psSize p ∨ ∃ b ∈ bl, InRange b.1 b.2 p := fun p hp ↦
    (hW p hp).imp scratch_ret fun h ↦ h.imp_left out_rs
  have hoff : ∀ p, Wk p → ¬Born σc d.dmem p ∧ ¬c.X.Shared lines d.dmem p := fun p hp ↦ by
    rcases hfix p hp with h' | h' | h' | ⟨b, hb, h'⟩
    · exact ⟨h.fix_off he (.inl h'), h.stackX p (.inl h')⟩
    · exact ⟨h.fix_off he (.inr (.inr h')), h.stackX p (.inr (.inr (.inr h')))⟩
    · exact ⟨h.fix_off he (.inr (.inl (.inl h'))), h.stackX p (.inr (.inl h'))⟩
    · exact ⟨h.live_off (h.blocks b hb).1 h', (h.blOff b hb p h').1⟩
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬Wk (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi hp ↦ by
    obtain ⟨g1, g2, g3, g4⟩ := h.got_off he hl hi
    rcases hfix _ hp with h' | h' | h' | ⟨b, hb, h'⟩
    · exact g1 h'
    · exact g2 h'
    · exact g3 h'
    · exact g4 b (h.blocks b hb).1 h'
  have f2 : ProverX64V3Clmul.KeccakGkr.Frame c.rt σc σc Wk (fun _ ↦ False) d d' :=
    Frame.of_same h.frame.rtAt hk hs (fun p hp ho ↦ (hoff p hp).1 (.inl ho)) hgot
  have hag : ∀ q, c.X.Shared lines d.dmem q → d'.dmem.get? q = d.dmem.get? q := fun q hq ↦ hs q fun hw ↦ (hoff q hw).2 hq
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    Disp.shared_congr fun hT q hq ↦ hag q (Disp.shared_of_array hT hq)
  refine ⟨Frame.drop_born ((h.frame.trans f2).mono (fun _ h ↦ h) fun _ h ↦ h.elim id False.elim) fun p hp ↦ ?_, ?_,
    h.hole.trans (.of_sameOutside hs fun q hq ↦ ?_), h.keep, h.newLive, h.blocks, h.blApart, fun b hb p hp ↦ by rw [hsh]; exact h.blOff b hb p hp,
    h.disp.of_kept hk hag, h.linesFrom, fun q hq ↦ by rw [hsh]; exact h.stackX q hq, fun q hq ↦ by rw [hsh]; exact h.argsX q hq,
    hps, h.pvFrom,
    fun hT ↦ (h.since hT).trans (h.disp.since_write hT hk hag)⟩
  · rcases hW p hp with h' | h' | h' | ⟨b, hb, h'⟩
    · exact .inl (.inl h')
    · exact .inl (.inr (.inl h'))
    · exact .inl (.inr (.inr (.inl h')))
    · rcases (h.blocks b hb).2.2 p h' with h'' | h'' | h''
      · exact .inr (.inl h'')
      · exact .inr (.inr (.inl h''))
      · exact .inr (.inr (.inr h''))
  · refine (ProverAsm.Commit.X64.Keep.retOf_congr (x := { d' with regs := c.m0.regs }) (y := { d with regs := c.m0.regs }) rfl fun i hi ↦ hs _ fun hp ↦ ?_).trans h.ret
    obtain ⟨h1, h2⟩ := he.ret_byte hi
    rcases hW _ hp with h' | h' | h' | ⟨b, hb, h'⟩
    · exact h2 h'
    · exact (he.rsOff _ (out_rs h')).1 h1
    · exact (he.psOff _ (.inl h')).1 h1
    · exact (h.block_off he hb h').1 h1
  · refine Classical.byContradiction fun hn ↦ (hoff q hq).1 (.inr ?_)
    cases hq' : d.dmem.get? q <;> simp_all

/-- **Writes of the function's own**, on the stack below the return address, in the result or in the run's blocks. -/
theorem ORun.write (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hk : Kept d.dmem d'.dmem) {Wk : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem Wk)
    (hW : ∀ p, Wk p → scratch c.m0 c.N p ∨ InRange c.out 48 p ∨ ∃ b ∈ bl, InRange b.1 b.2 p) :
    ORun c lines bl sp' pf' pv σc d' := by
  have hoff : ∀ p, Wk p → ¬PsB c pv p := fun p hp ↦ by
    rcases hW p hp with h' | h' | ⟨b, hb, h'⟩
    · exact h.obj_ps he (.inl (scratch_ret h'))
    · exact h.obj_ps he (.inr (out_rs h'))
    · exact (h.block_off he hb h').2.1
  exact h.writePs he hk hs (fun p hp ↦ (hW p hp).imp_right fun h ↦ h.imp_right .inr)
    (psAt_keep h.ps hs (fun p hp ↦ ⟨fun h1 ↦ hoff p hp (.inl h1), fun h1 ↦ hoff p hp (.inr h1)⟩) h.psLive)

/-- **A call** from a state `d` of the run, as a `Frame` from the call: it writes `W'` and takes `G'`, blocks that the run or the transcript held; each live block is still live or is taken; a new one has its bytes from
what the runtime owned, from unmapped memory, or from what was taken. The transcript after the call has the proof `pf''` in the block `pv'`. The run holds the blocks `bl'`. -/
theorem ORun.call (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {σ2 : RtState} {W' G' : BitVec 64 → Prop}
    (hf : ProverX64V3Clmul.KeccakGkr.Frame c.rt σc σ2 W' G' d d') (hhole : HoleKept d d')
    (hW' : ∀ p, W' p → scratch c.m0 c.N p ∨ InRange c.out 48 p ∨ InRange c.ps psSize p ∨ ∃ b ∈ bl, InRange b.1 b.2 p)
    (hG' : ∀ p, G' p → (∃ b ∈ bl, InRange b.1 b.2 p) ∨ InRegions (pv.block 1) p)
    (hlive : ∀ b ∈ σc.live, b ∈ σ2.live ∨ (b.2 ≠ 0 ∧ ∀ p, InRange b.1 b.2 p → G' p))
    (hnew : ∀ b ∈ σ2.live, b ∈ σc.live ∨ ∀ p, InRange b.1 b.2 p → Born σc d.dmem p ∨ G' p)
    {sp'' : Sponge} {pf'' : List UInt8} {pv' : VecHdr} (hps : ProverStateAt σ2 d'.dmem c.ps sp'' pf'' c.os (hT c pv'))
    (hpv : ∀ p, InRegions (pv'.block 1) p → InRegions (pv.block 1) p ∨ Born σc d.dmem p ∨ G' p)
    {bl' : List Region} (hbl : ∀ b ∈ bl', b ∈ σ2.live ∧ 0 < b.2 ∧ (b ∈ bl ∨ ∀ p, InRange b.1 b.2 p → Born σc d.dmem p ∨ G' p) ∧
      ∀ p, InRange b.1 b.2 p → ¬InRegions (hT c pv').blocks p)
    (hap : bl'.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    ORun c lines bl' sp'' pf'' pv' σ2 d' := by
  have hpvS : ∀ {p}, InRegions (pv.block 1) p → InRegions (hT c pv).blocks p := fun hp ↦ block_blocks (h := hT c pv) hp
  -- What the call takes may be handed out, and is none of the shared bytes, the stack's, or the GOT slots'.
  have hGP : ∀ p, G' p → Prov c p := fun p hp ↦ (hG' p hp).elim (fun ⟨b, hb, hin⟩ ↦ (h.blocks b hb).2.2 p hin) (h.pvFrom p)
  have hGS : ∀ p, G' p → ¬c.X.Shared lines d.dmem p := fun p hp ↦ (hG' p hp).elim (fun ⟨b, hb, hin⟩ ↦ (h.blOff b hb p hin).1)
    fun hp ↦ h.stackX p (.inr (.inr (.inl (hpvS hp))))
  have hBS : ∀ p, Born σc d.dmem p ∨ G' p → Prov c p ∧ ¬c.X.Shared lines d.dmem p := fun p hp ↦
    hp.elim (fun hp ↦ ⟨h.born hp, fun hs ↦ h.shared_off hs hp⟩) fun hp ↦ ⟨hGP p hp, hGS p hp⟩
  have hWS : ∀ p, W' p → ¬c.X.Shared lines d.dmem p := fun p hp ↦ by
    rcases hW' p hp with h' | h' | h' | ⟨b, hb, h'⟩
    · exact h.stackX p (.inl (scratch_ret h'))
    · exact h.stackX p (.inr (.inr (.inr (out_rs h'))))
    · exact h.stackX p (.inr (.inl h'))
    · exact (h.blOff b hb p h').1
  have hsame := hf.2.2.2.1
  have hag : ∀ q, c.X.Shared lines d.dmem q → d'.dmem.get? q = d.dmem.get? q := fun q hq ↦ hsame q fun hc ↦ by
    rcases hc with hc | hc | hc | hc
    · exact h.shared_off hq (.inl hc)
    · exact hWS q hc hq
    · exact hGS q hc hq
    · exact h.shared_off hq (.inr hc)
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    Disp.shared_congr fun hT q hq ↦ hag q (Disp.shared_of_array hT hq)
  refine ⟨Frame.drop_gift (Frame.drop_born ((h.frame.trans hf).mono (fun _ h ↦ h) fun _ h ↦ h) fun p hp ↦ ?_) fun p hp ↦ (hGP p hp).imp_right id,
    ?_, h.hole.trans hhole, fun b hb hpos h1 h2 ↦ ?_, fun b hb hnb p hp ↦ ?_, fun b hb ↦ ⟨(hbl b hb).1, (hbl b hb).2.1, fun p hp ↦ ?_⟩, hap,
    fun b hb p hp ↦ ?_, h.disp.of_run hf hag hGS (fun i hi hpos ↦ ?_) fun b hb ↦ (hnew b hb).imp_right fun hb p hp ↦ (hBS p (hb p hp)).2,
    h.linesFrom, fun q hq ↦ ?_, fun q hq ↦ by rw [hsh]; exact h.argsX q hq, hps, fun p hp ↦ (hpv p hp).elim (h.pvFrom p) fun hp ↦ (hBS p hp).1, fun hT ↦
      since_give (h.since hT) hf (fun q hq ↦ (hGP q hq).elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr (.inl h))) fun h ↦
        h.elim (fun h ↦ .inl (.inr (.inr h))) .inr) (ProverX64V3Clmul.Runtime.PoolAt.array (h.disp.pool hT).pool).2
        (fun q hq ↦ hag q (Disp.shared_of_workers hT hq)) fun q hq ↦ hag q (h.disp.shared_of_id hq)⟩
  · -- the writes
    rcases hW' p hp with h' | h' | h' | ⟨b, hb, h'⟩
    · exact .inl (.inl h')
    · exact .inl (.inr (.inl h'))
    · exact .inl (.inr (.inr (.inl h')))
    · rcases (h.blocks b hb).2.2 p h' with h'' | h'' | h''
      · exact .inr (.inl h'')
      · exact .inr (.inr (.inl h''))
      · exact .inr (.inr (.inr (.inl h'')))
  · -- the return address
    refine (ProverAsm.Commit.X64.Keep.retOf_congr (x := { d' with regs := c.m0.regs }) (y := { d with regs := c.m0.regs }) rfl fun i hi ↦ hsame _ fun hp ↦ ?_).trans h.ret
    obtain ⟨h1, h2⟩ := he.ret_byte hi
    rcases hp with hp | hp | hp | hp
    · exact h.fix_off he (.inl h1) (.inl hp)
    · rcases hW' _ hp with h' | h' | h' | ⟨b, hb, h'⟩
      · exact h2 h'
      · exact (he.rsOff _ (out_rs h')).1 h1
      · exact (he.psOff _ (.inl h')).1 h1
      · exact (h.block_off he hb h').1 h1
    · exact (he.prov_off (hGP _ hp)).1 h1
    · exact h.fix_off he (.inl h1) (.inr hp)
  · -- a block of the entry is not taken
    rcases hlive b (h.keep b hb hpos h1 h2) with h' | ⟨-, hg⟩
    · exact h'
    · exact absurd (hGP _ (hg b.1 (inRange_first hpos))) (he.live_notProv hb h1 h2 (inRange_first hpos))
  · -- a new live block
    exact (hnew b hb).elim (fun h' ↦ h.newLive b h' hnb p hp) fun h' ↦ (hBS p (h' p hp)).1
  · exact (hbl b hb).2.2.1.elim (fun h' ↦ (h.blocks b h').2.2 p hp) fun h' ↦ (hBS p (h' p hp)).1
  · rw [hsh]
    have hP : Prov c p ∧ ¬c.X.Shared lines d.dmem p :=
      (hbl b hb).2.2.1.elim (fun h' ↦ ⟨(h.blocks b h').2.2 p hp, (h.blOff b h' p hp).1⟩) fun h' ↦ hBS p (h' p hp)
    exact ⟨hP.2, (he.prov_off hP.1).2.1, (hbl b hb).2.2.2 p hp⟩
  · -- the lines stay live
    have hpos' : 0 < (lineBlock (lines i)).2 := Nat.mul_pos (by decide) hpos
    rcases hlive _ ((h.disp.tls i hi).2.1 hpos) with h' | ⟨-, hg⟩
    · exact h'
    · exact absurd (.inl (.inr (.inr ⟨i, hi, inRange_first hpos'⟩))) (hGS _ (hg _ (inRange_first hpos')))
  · rw [hsh]
    rcases hq with hq | hq | ⟨b, hb, hin⟩ | hq
    · exact h.stackX q (.inl hq)
    · exact h.stackX q (.inr (.inl hq))
    · rcases hT_blocks hb with hb | ⟨-, hb⟩
      · rcases hpv q ⟨b, hb, hin⟩ with h' | h'
        · exact h.stackX q (.inr (.inr (.inl (hpvS h'))))
        · exact (hBS q h').2
      · exact h.stackX q (.inr (.inr (.inl ⟨b, hb pv, hin⟩)))
    · exact h.stackX q (.inr (.inr (.inr hq)))

/-- **The bytes that the call may only read keep their values** along the run. -/
theorem ORun.rd_get (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {p : BitVec 64} (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) :
    d.dmem.get? p = c.m0.dmem.get? p :=
  h.frame.get_eq (he.rd p hp).1 (he.rd_notWr hp) (fun hg ↦ he.rd_notProv hp hm (.inr (.inr hg))) hm

/-- The stack arguments are data memory. -/
theorem OEntry.args_mapped (he : OEntry c) {p : BitVec 64} (hp : InRange c.argP 24 p) : (c.m0.dmem.get? p).isSome := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  have key : ∀ k v, k < 4 → 0 < k → Prove.stackWord c.m0 k v → ∀ i < 8, (c.m0.dmem.get? (c.argP + BitVec.ofNat 64 (8 * (k - 1) + i))).isSome := fun k v h4 h0 hw i hi ↦ by
    have := hw.1 i hi
    rwa [show c.argP + BitVec.ofNat 64 (8 * (k - 1) + i) = rspOf c.m0 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 i from by
      unfold OCall.argP
      rw [BitVec.add_assoc, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
      omega]
  obtain ⟨-, w1, w2, w3, -⟩ := he.pre
  rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ 16 ≤ j) with h | h | h
  · have := key 1 _ (by decide) (by decide) w1 j h
    rwa [show 8 * (1 - 1) + j = j by omega] at this
  · have := key 2 _ (by decide) (by decide) w2 (j - 8) (by omega)
    rwa [show 8 * (2 - 1) + (j - 8) = j by omega] at this
  · have := key 3 _ (by decide) (by decide) w3 (j - 16) (by omega)
    rwa [show 8 * (3 - 1) + (j - 16) = j by omega] at this

/-- The stack arguments are none that the run may hand out. -/
theorem OEntry.args_notProv (he : OEntry c) {p : BitVec 64} (hp : InRange c.argP 24 p) : ¬Prov c p := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := he.facts.args p hp
  rintro (h' | h' | h' | h')
  · exact h1 h'
  · exact not_unm_of_isSome (he.args_mapped hp) h'
  · exact h5 (oldLine_shared h')
  · exact (takes_cases h').elim (fun h ↦ h4 (block_blocks h)) fun h ↦ h2 (h.imp fun _ h ↦ ⟨taken_rs h.1, h.2⟩)

/-- **The stack arguments keep their bytes** along the run. -/
theorem ORun.args_get (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {p : BitVec 64} (hp : InRange c.argP 24 p) : d.dmem.get? p = c.m0.dmem.get? p := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := he.facts.args p hp
  refine h.frame.get_eq h1 ?_ ?_ (he.args_mapped hp)
  · rintro (h' | h' | h' | h')
    · obtain ⟨r1, r2, r3, -, -⟩ := he.rsp_toNat
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff r1] at h'
      have ho := (he.rsOk (c.out, 48) (List.mem_cons_self ..)).1
      have o1 : ∀ i < 48, ¬((rspOf c.m0).toNat - c.N ≤ c.out.toNat + i ∧ c.out.toNat + i < (rspOf c.m0).toNat + 8) := fun i hi hin ↦ by
        refine (he.rsOff _ (out_rs (inRange_of_lt c.out hi))).1 (he.stack_iff.mpr ?_)
        rw [r3, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by unfold NoWrap at ho; omega)]
        omega
      have a0 := o1 0 (by decide)
      have a1 := o1 47 (by decide)
      have a2 := o1 24 (by decide)
      unfold NoWrap at ho
      unfold InRange OCall.argP at hp
      generalize c.out.toNat = o at *
      bv_omega
    · exact h2 (inObjs_rs (out_rs h'))
    · exact h3 h'
    · exact h5 (.inl h')
  · exact fun h' ↦ he.args_notProv hp (.inr (.inr h'))

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.entry
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.write
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.call
