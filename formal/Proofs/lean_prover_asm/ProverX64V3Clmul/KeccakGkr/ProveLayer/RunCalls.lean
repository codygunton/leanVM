module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunCtx

/-!
# The calls of `prove_layer` into the C library (x86-64)

One lemma for each function of the library: from the run's state at the callee's entry (RSP at the frame's offset `8`, the direction flag clear) to its return. There the run goes on (`LRun`), and an `LSt` from the
entry says what memory kept: the frame but the ranges `dr`, and the bytes of `Keep` but those that were taken or written.

- `LRun.after`: the step that all share, for a callee that leaves the transcript alone;
- `LRun.malloc`, `LRun.calloc`, `LRun.memalign`: a null pointer, or a new block, which joins the run's;
- `LRun.free`: a block of the run is given back;
- `LRun.memset`, `LRun.memcpy`: to a destination in the frame or in a block of the run.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks psAt_keep eq_add_of_inRange not_unm_of_isSome inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (inRange_first live_disj)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- A byte of the frame in one of the ranges `dr`. -/
def InDr (c : LCall) (dr : List (Nat × Nat)) (q : BitVec 64) : Prop := ∃ ab ∈ dr, ∃ j < 74480, ab.1 ≤ j ∧ j < ab.2 ∧ q = c.l + BitVec.ofNat 64 j

/-- A byte of one of the run's blocks, of the result or of the scratch's blocks: what the function may write outside its frame. -/
def Ours (c : LCall) (bl : List Region) (q : BitVec 64) : Prop := (InRange c.out 456 q ∨ InRegions (scratchBlocks c.tb c.pdb) q) ∨ InRegions bl q

/-- The bytes that a call keeps which takes `G` and writes `D`. -/
def KeepBut [Host] (c : LCall) (σ : RtState) (d : DataMem) (G D : BitVec 64 → Prop) (q : BitVec 64) : Prop := Keep c σ d q ∧ ¬G q ∧ ¬D q

end

public section

variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc σ2 : RtState} {d d' : MachineData}

/-- **The runtime's precondition at a callee's entry**, for its stack of `Si` bytes, and the calling rule. -/
theorem LRun.callPre (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) {Si : Nat} (hSi : Fits c Si) :
    RtPre c.rt Si σc d ∧ CallRule d ∧ Si + 8 ≤ c.dc.S := by
  have hS := he.fits hSi
  have hl := he.l_ok.1
  refine ⟨(h.lst he (r := 8) hr hdf).rtPre (by omega), .of ?_ hdf, by omega⟩
  rw [hr, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **After a call that leaves the transcript alone**: it writes its stack, the frame's ranges `dr` and the bytes `D`, takes the bytes `G`, both of them the run's; each live block is live or taken, and a new one has
its bytes from the runtime's memory, from unmapped memory, or from what was taken. The run holds the blocks `bl'`. -/
theorem LRun.after (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) {Si : Nat} (hSi : Fits c Si)
    {W G D : BitVec 64 → Prop} {dr : List (Nat × Nat)} (hF : Skip.Frame c.rt σc σ2 W G d d') (hr' : rspOf d' = rspOf d + 8#64) (hdf' : d'.df = false) (hbp' : reg d' .rbp = reg d .rbp)
    (hlow : (0, 16) ∈ dr) (hW : ∀ q, W q → scratch d Si q ∨ InDr c dr q ∨ D q) (hD : ∀ q, D q → Ours c bl q) (hG : ∀ q, G q → InRegions bl q)
    (hlive : ∀ b ∈ σc.live, b ∈ σ2.live ∨ (b.2 ≠ 0 ∧ ∀ p, InRange b.1 b.2 p → G p))
    (hnew : ∀ b ∈ σ2.live, b ∈ σc.live ∨ ∀ p, InRange b.1 b.2 p → Born σc d.dmem p ∨ G p)
    {bl' : List Region} (hbl : ∀ b ∈ bl', b ∈ σ2.live ∧ (b ∈ bl ∨ ∀ p, InRange b.1 b.2 p → Born σc d.dmem p ∨ G p)) (hap : bl'.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    LRun c lines bl' sp' pf' pv σ2 d' ∧ LSt c.dc 16 (KeepBut c σc d.dmem G D) dr d σ2 d' := by
  obtain ⟨-, -, hSi'⟩ := h.callPre he hr hdf hSi
  have hfr := he.frameOk.1
  have L := h.lst he (r := 8) hr hdf
  have hstk : ∀ q, scratch d Si q → skipK.Stk c.dc q := fun q hq ↦ scratchRet_stk hfr hr hSi' (scratch_ret hq)
  have hdrS : ∀ q, InDr c dr q → skipK.Stk c.dc q := fun q ⟨_, _, j, hj, _, _, e⟩ ↦ e ▸ hfr.frame_stack hj
  have hblS : ∀ q, InRegions bl q → ¬scratchRet c.m0 c.N q ∧ ¬PsB c pv q ∧ ¬InRegions c.rs q := fun q ⟨b, hb, hq⟩ ↦ h.block_off he hb hq
  have hDS : ∀ q, D q → ¬scratchRet c.m0 c.N q ∧ ¬PsB c pv q := fun q hq ↦ (hD q hq).elim
    (fun hq ↦ ⟨(he.rsOff q (out_rs hq)).1, h.obj_ps he (.inr (out_rs hq))⟩) fun hq ↦ ⟨(hblS q hq).1, (hblS q hq).2.1⟩
  -- What changes is none of the transcript's.
  have hps : ∀ q, (σc.own q ∨ W q ∨ G q ∨ (d.dmem.get? q).isNone) → ¬PsB c pv q := fun q hq hp ↦ by
    rcases hq with hq | hq | hq | hq
    · exact h.fix_off he (.inr (.inl hp)) (.inl hq)
    · rcases hW q hq with hq | hq | hq
      · exact h.obj_ps he (.inl (he.stk_ret (hstk q hq))) hp
      · exact h.obj_ps he (.inl (he.stk_ret (hdrS q hq))) hp
      · exact (hDS q hq).2 hp
    · exact (hblS q (hG q hq)).2.1 hp
    · exact h.fix_off he (.inr (.inl hp)) (.inr hq)
  have hpsLive : ∀ b ∈ (hT c pv).blocks, b ∈ σ2.live := fun b hb ↦ by
    have hl := h.psLive b hb
    refine (hlive b hl).resolve_right fun ⟨_, hg⟩ ↦ ?_
    have h0 := inRange_first (h.frame.2.2.1.2.2 b hl).2.2.2.2.1
    exact (hblS _ (hG _ (hg _ h0))).2.1 (.inr ⟨b, hb, h0⟩)
  have hWo : ∀ q, W q → scratch c.m0 c.N q ∨ Ours c bl q := fun q hq ↦ by
    rcases hW q hq with hq | hq | hq
    · exact .inl (he.stk_scratch (hstk q hq))
    · exact .inl (he.stk_scratch (hdrS q hq))
    · exact .inr (hD q hq)
  refine ⟨h.call he hF.base hF.hole (fun q hq ↦ (hWo q hq).imp_right fun h' ↦ h'.imp_right .inr) (fun q hq ↦ .inl (hG q hq)) hlive hnew
    (psAt_keep h.ps hF.2.2.2.1 (fun q hq ↦ ⟨fun h1 ↦ hps q hq (.inl h1), fun h1 ↦ hps q hq (.inr h1)⟩) hpsLive) (fun _ hq ↦ .inl hq)
    (fun b hb ↦ ⟨(hbl b hb).1, (hF.2.2.1.2.2 b (hbl b hb).1).2.2.2.2.1, (hbl b hb).2, fun q hq hp ↦ ?_⟩) hap,
    ((L.sub (X' := KeepBut c σc d.dmem G D) fun q hq ↦ hq.1).more hlow).call hSi' hF hr' hdf' hbp' hW
      (fun q hq ↦ ⟨fun hk ↦ hk.2.2 hq, fun hs ↦ (hDS q hq).1 (he.stk_ret hs)⟩) fun q hq ↦ ⟨fun hk ↦ hk.2.1 hq, fun hs ↦ (hblS q (hG q hq)).1 (he.stk_ret hs)⟩⟩
  rcases (hbl b hb).2 with h' | h'
  · exact (h.blOff b h' q hq).2.2 hp
  · rcases h' q hq with h' | h'
    · exact h.fix_off he (.inr (.inl (.inr hp))) h'
    · exact (hblS q (hG q h')).2.1 (.inr hp)

/-- **An allocation's end**: null, or a new block that joins the run's, all of whose bytes the runtime owned or were unmapped. -/
@[expose] def Got (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σ : RtState) (d : DataMem) (p : BitVec 64) (n : Nat) (σ' : RtState)
    (d' : MachineData) : Prop :=
  p ≠ 0 ∧ LRun c lines ((p, n) :: bl) sp' pf' pv σ' d' ∧ ∀ q, InRange p n q → Born σ d q

/-- **After an allocation** that writes its stack and the frame's ranges `dr`. -/
theorem LRun.alloc (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) {Si : Nat} (hSi : Fits c Si)
    {W : BitVec 64 → Prop} {dr : List (Nat × Nat)} (hF : Skip.Frame c.rt σc σ2 W (fun _ ↦ False) d d') (hr' : rspOf d' = rspOf d + 8#64) (hdf' : d'.df = false) (hbp' : reg d' .rbp = reg d .rbp)
    (hlow : (0, 16) ∈ dr) (hW : ∀ q, W q → scratch d Si q ∨ InDr c dr q) :
    LSt c.dc 16 (Keep c σc d.dmem) dr d σ2 d' ∧ (σ2.live = σc.live → LRun c lines bl sp' pf' pv σ2 d') ∧
      ∀ p n, p ≠ 0 → Handed Si σc σ2 (fun _ ↦ False) d d' p n → σ2.live = (p, n) :: σc.live → Got c lines bl sp' pf' pv σc d.dmem p n σ2 d' := by
  have key := fun {bl'} (hnew) (hl : ∀ b ∈ σc.live, b ∈ σ2.live) (hbl) (hap) ↦ h.after (bl' := bl') (D := fun _ ↦ False) he hr hdf hSi hF hr' hdf' hbp' hlow (fun q hq ↦ (hW q hq).imp_right .inl)
    (fun _ hq ↦ hq.elim) (fun _ hq ↦ hq.elim) (fun b hb ↦ .inl (hl b hb)) hnew hbl hap
  have sub : ∀ {σ' m'}, LSt c.dc 16 (KeepBut c σc d.dmem (fun _ ↦ False) fun _ ↦ False) dr d σ' m' → LSt c.dc 16 (Keep c σc d.dmem) dr d σ' m' :=
    fun L ↦ L.sub fun q hq ↦ ⟨hq, id, id⟩
  obtain ⟨-, -, hSi'⟩ := h.callPre he hr hdf hSi
  refine ⟨?_, fun hl ↦ ?_, fun p n hp hH hl ↦ ?_⟩
  · refine (((h.lst he (r := 8) hr hdf).more hlow).call (D := fun _ ↦ False) hSi' hF hr' hdf' hbp' (fun q hq ↦ (hW q hq).imp_right .inl)
      (fun _ hq ↦ hq.elim) fun _ hq ↦ hq.elim)
  · exact (key (fun b hb ↦ .inl (hl ▸ hb)) (fun b hb ↦ hl ▸ hb) (fun b hb ↦ ⟨hl ▸ (h.blocks b hb).1, .inl hb⟩) h.blApart).1
  · have hborn : ∀ q, InRange p n q → Born σc d.dmem q := fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact (hH.2.2 i hi).1.imp_right fun h' ↦ h'.resolve_right id
    refine ⟨hp, (key (fun b hb ↦ ?_) (fun b hb ↦ hl ▸ List.mem_cons_of_mem _ hb) (fun b hb ↦ ?_) (List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, h.blApart⟩)).1, hborn⟩
    · rw [hl] at hb
      exact (List.mem_cons.mp hb).elim (fun e ↦ .inr (by subst e; exact fun q hq ↦ .inl (hborn q hq))) .inl
    · rw [hl]
      exact (List.mem_cons.mp hb).elim (fun e ↦ by subst e; exact ⟨List.mem_cons_self, .inr fun q hq ↦ .inl (hborn q hq)⟩)
        fun hb ↦ ⟨List.mem_cons_of_mem _ (h.blocks b hb).1, .inl hb⟩
    · have hpw := hF.2.2.1.2.1
      unfold LiveDisjoint at hpw
      rw [hl] at hpw
      exact (List.pairwise_cons.mp hpw).1 b (h.blocks b hb).1

/-- **Where a copy or a fill may write**: in the frame from its offset `16` on, in the ranges `dr`, or in the run's own bytes outside the frame. -/
@[expose] def Dst (c : LCall) (bl : List Region) (dr : List (Nat × Nat)) (q : BitVec 64) : Prop :=
  (∃ ab ∈ dr, ∃ j < 74480, 16 ≤ j ∧ ab.1 ≤ j ∧ j < ab.2 ∧ q = c.l + BitVec.ofNat 64 j) ∨ Ours c bl q

/-- A byte where a copy may write: data memory, none the runtime's, off the callee's stack and the GOT slots. -/
theorem LRun.dst_ok (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) {Si : Nat} (hSi : Fits c Si) {dr : List (Nat × Nat)} {q : BitVec 64}
    (hq : Dst c bl dr q) : ¬Born σc d.dmem q ∧ ¬scratchRet d Si q ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨-, -, hSi'⟩ := h.callPre he hr hdf hSi
  have L := h.lst he (r := 8) hr hdf
  have hfr := he.frameOk.1
  rcases hq with ⟨-, -, j, hj, h16, -, -, rfl⟩ | hq
  · have hs := he.stk_ret (hfr.frame_stack (o := j) hj)
    exact ⟨h.fix_off he (.inl hs), L.offScratch hSi' h16 hj, fun l hl i hi e ↦ (h.got_off he hl hi).1 (e ▸ hs)⟩
  · have hs : ¬scratchRet c.m0 c.N q ∧ ¬Born σc d.dmem q := hq.elim (fun hq ↦ ⟨(he.rsOff q (out_rs hq)).1, h.fix_off he (.inr (.inr (out_rs hq)))⟩)
      fun ⟨b, hb, hq⟩ ↦ ⟨(h.block_off he hb hq).1, h.live_off (h.blocks b hb).1 hq⟩
    refine ⟨hs.2, fun h' ↦ hs.1 (he.stk_ret (scratchRet_stk hfr hr hSi' h')), fun l hl i hi e ↦ ?_⟩
    obtain ⟨-, g2, -, g4⟩ := h.got_off he hl hi
    exact hq.elim (fun hq ↦ g2 (e ▸ out_rs hq)) fun ⟨b, hb, hq⟩ ↦ g4 b (h.blocks b hb).1 (e ▸ hq)

/-- After a copy or a fill of the `n` bytes at `p`. -/
theorem LRun.filled (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) {Si : Nat} (hSi : Fits c Si) {dr : List (Nat × Nat)} {p : BitVec 64} {n : Nat}
    (hp : ∀ q, InRange p n q → Dst c bl dr q) (hlow : (0, 16) ∈ dr) (hr' : rspOf d' = rspOf d + 8#64) (hdf' : d'.df = false) (hbp' : reg d' .rbp = reg d .rbp)
    (hF : Skip.Frame c.rt σc σc (fun q ↦ scratch d Si q ∨ InRange p n q) (fun _ ↦ False) d d') :
    LRun c lines bl sp' pf' pv σc d' ∧ LSt c.dc 16 (KeepBut c σc d.dmem (fun _ ↦ False) (InRange p n)) dr d σc d' := by
  have L := h.after (bl' := bl) (D := fun q ↦ InRange p n q ∧ Ours c bl q) (dr := dr) he hr hdf hSi hF hr' hdf' hbp' hlow (fun q hq ↦ hq.imp_right fun hq ↦ (hp q hq).imp
    (fun ⟨ab, hab, j, hj, _, h1, h2, e⟩ ↦ ⟨ab, hab, j, hj, h1, h2, e⟩) fun h' ↦ ⟨hq, h'⟩) (fun _ hq ↦ hq.2) (fun _ hq ↦ hq.elim) (fun _ hb ↦ .inl hb) (fun _ hb ↦ .inl hb)
    (fun b hb ↦ ⟨(h.blocks b hb).1, .inl hb⟩) h.blApart
  exact ⟨L.1, L.2.sub fun q hq ↦ ⟨hq.1, id, fun h' ↦ hq.2.2 h'.1⟩⟩

end

public section

variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {Si : Nat} {R : MachineState → Prop}

/-- **A call of `malloc`** of `n` bytes, with the block's alignment. -/
theorem LRun.mallocA (hmal : MallocSpec c.rt Si) (hSi : Fits c Si) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! "malloc") {n : Nat} (hn : (reg st.data .rdi).toNat = n) (hpos : 0 < n)
    (cont : ∀ st' σ', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LSt c.dc 16 (Keep c σc st.data.dmem) [(0, 16)] st.data σ' st'.data →
      (reg st'.data .rax = 0 ∧ LRun c lines bl sp' pf' pv σ' st'.data ∧ Host.refuses) ∨ (Got c lines bl sp' pf' pv σc st.data.dmem (reg st'.data .rax) n σ' st'.data ∧ MallocAligned n (reg st'.data .rax)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, -⟩ := h.callPre he hr hdf hSi
  have hrun := hmal σc st.data ⟨hpre, by omega, hcr⟩
  rw [← hpc] at hrun
  refine Eventually.bind hrun fun st' ⟨h1, h2, ⟨σ', hpost, ha, hh⟩, h4⟩ ↦ ?_
  have h3 := Skip.saved_own hpost
  obtain ⟨a1, a2, a3⟩ := h.alloc he hr hdf hSi (Skip.Frame.of_post hpost hh) h2 h4 (h3.1 .rbp rfl) (List.mem_singleton_self _) fun q hq ↦ .inl hq
  rw [hn] at ha
  exact cont st' σ' h1 (fun r hr ↦ h3.1 r hr) a1 (ha.imp (fun h ↦ ⟨h.1, a2 h.2.1, h.2.2⟩) fun h ↦ ⟨a3 _ _ h.1 h.2.1 h.2.2.2, h.2.2.1⟩)

/-- **A call of `malloc`** of `n` bytes. -/
theorem LRun.malloc (hmal : MallocSpec c.rt Si) (hSi : Fits c Si) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! "malloc") {n : Nat} (hn : (reg st.data .rdi).toNat = n) (hpos : 0 < n)
    (cont : ∀ st' σ', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LSt c.dc 16 (Keep c σc st.data.dmem) [(0, 16)] st.data σ' st'.data →
      (reg st'.data .rax = 0 ∧ LRun c lines bl sp' pf' pv σ' st'.data ∧ Host.refuses) ∨ Got c lines bl sp' pf' pv σc st.data.dmem (reg st'.data .rax) n σ' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  h.mallocA hmal hSi he hr hdf hpc hn hpos fun st' σ' h1 h2 h3 h4 ↦ cont st' σ' h1 h2 h3 (h4.imp_right And.left)

/-- **A call of `calloc`** of `n` bytes: the new block's are zero. -/
theorem LRun.calloc (hca : CallocSpec c.rt Si) (hSi : Fits c Si) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! "calloc") {n : Nat} (hn : (reg st.data .rdi).toNat * (reg st.data .rsi).toNat = n) (hpos : 0 < n)
    (cont : ∀ st' σ', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LSt c.dc 16 (Keep c σc st.data.dmem) [(0, 16)] st.data σ' st'.data →
      (reg st'.data .rax = 0 ∧ LRun c lines bl sp' pf' pv σ' st'.data ∧ Host.refuses) ∨
        (Got c lines bl sp' pf' pv σc st.data.dmem (reg st'.data .rax) n σ' st'.data ∧ BytesAt st'.data.dmem (reg st'.data .rax) (List.replicate n 0)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, -⟩ := h.callPre he hr hdf hSi
  refine Skip.calloc_call hca hpc hpre (by omega) hcr fun st' σ' h1 h2 h3 h4 hF hres ↦ ?_
  obtain ⟨a1, a2, a3⟩ := h.alloc he hr hdf hSi hF h2 h4 (h3.1 .rbp rfl) (List.mem_singleton_self _) fun q hq ↦ .inl hq
  rw [hn] at hres
  exact cont st' σ' h1 (fun r hr ↦ h3.1 r hr) a1 (hres.imp (fun h ↦ ⟨h.1, a2 h.2.1, h.2.2⟩) fun h ↦ ⟨a3 _ _ h.1 h.2.1 h.2.2.2, h.2.2.1⟩)

/-- **A call of `posix_memalign`** of `n` bytes, the pointer's word at the frame's offset `o`. -/
theorem LRun.memalign (hpm : PosixMemalignSpec c.rt Si) (hSi : Fits c Si) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64)
    (hdf : st.data.df = false) (hpc : st.pc = Kraken.label! "posix_memalign") {o n : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 8 ≤ 74480)
    (hal : ∃ k, 3 ≤ k ∧ (reg st.data .rsi).toNat = 2 ^ k) (hn : (reg st.data .rdx).toNat = n) (hpos : 0 < n)
    (cont : ∀ st' σ', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LSt c.dc 16 (Keep c σc st.data.dmem) [(0, 16), (o, o + 8)] st.data σ' st'.data →
      ((reg st'.data .rax).setWidth 32 ≠ 0 ∧ LRun c lines bl sp' pf' pv σ' st'.data ∧ Host.refuses) ∨
        ((reg st'.data .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64, WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 q.toNat ∧ q.toNat % (reg st.data .rsi).toNat = 0 ∧
          Got c lines bl sp' pf' pv σc st.data.dmem q n σ' st'.data) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, hSi'⟩ := h.callPre he hr hdf hSi
  have L := h.lst he (r := 8) hr hdf
  have hfr := he.frameOk.1
  have hnw : NoWrap (c.l + BitVec.ofNat 64 o) 8 := by
    have h1 := hfr.top
    have h2 : (c.dc.base + BitVec.ofNat 64 o).toNat = c.dc.base.toNat + o := hfr.base_add (show o < 74480 by omega)
    have h3 : skipK.fsz = 74480 := rfl
    unfold NoWrap
    show (c.dc.base + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64
    omega
  have hat : ∀ i < 8, (st.data.dmem.get? (c.l + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome ∧ ¬σc.own (c.l + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬scratchRet st.data Si (c.l + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [Prove.add_add_ofNat]
    exact ⟨(L.frameAt (o := o + i) (by omega)).1, (L.frameAt (o := o + i) (by omega)).2, L.offScratch hSi' (by omega) (by omega)⟩
  refine Skip.posix_memalign_call hpm hpc hpre hcr hal (by rw [hdi]; exact fun i hi ↦ (hat i hi).1) (by rw [hdi]; exact hnw) (by rw [hdi]; exact fun i hi ↦ (hat i hi).2)
    (by rw [hdi]; exact L.gotFrame (by omega)) (by omega) fun st' σ' h1 h2 h3 h4 hF hres ↦ ?_
  rw [hdi] at hF hres
  rw [hn] at hres
  obtain ⟨a1, a2, a3⟩ := h.alloc (dr := [(0, 16), (o, o + 8)]) he hr hdf hSi hF h2 h4 (h3.1 .rbp rfl) (List.mem_cons_self ..) fun q hq ↦ hq.imp_right fun hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), o + i, by omega, by simp, by simp only; omega, Prove.add_add_ofNat _ _ _⟩
  refine cont st' σ' h1 (fun r hr ↦ h3.1 r hr) a1 (hres.symm.imp (fun h ↦ ⟨h.1, a2 h.2.1, h.2.2⟩) fun ⟨h0, q, hw, hH, hq, hl⟩ ↦ ⟨h0, q, hw, hq, a3 _ _ ?_ hH hl⟩)
  have := hF.2.2.1.2.2 (q, n) (hl ▸ List.mem_cons_self)
  exact this.2.2.1

/-- **A call of `free`** on a block `b` of the run: the others, `bl'`, stay. -/
theorem LRun.free (hfree : FreeSpec c.rt Si) (hSi : Fits c Si) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! "free") {b : Region} (hdi : reg st.data .rdi = b.1) (hb : b ∈ bl) {bl' : List Region} (hsub : bl'.Sublist bl) (hnb : b ∉ bl')
    (cont : ∀ st' σ', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines bl' sp' pf' pv σ' st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (InRange b.1 b.2) fun _ ↦ False) [(0, 16)] st.data σ' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, hSi'⟩ := h.callPre he hr hdf hSi
  have hfr := he.frameOk.1
  refine free_call_off hfree hpc hpre hcr (n := b.2) (by rw [hdi]; exact (h.blocks b hb).1) (fun i hi hs ↦ ?_) fun st' σ' h1 h2 h3 h4 hF hl hhk ↦ ?_
  · exact (h.block_off he hb (by rw [hdi]; exact inRange_of_lt _ hi)).1 (he.stk_ret (scratchRet_stk hfr hr hSi' hs))
  rw [hdi] at hF hl
  have hlv : ∀ x ∈ σc.live, x ∈ σ'.live ∨ (x.2 ≠ 0 ∧ ∀ p, InRange x.1 x.2 p → InRange b.1 b.2 p) := fun x hx ↦ by
    by_cases hxb : x = b
    · exact .inr ⟨by rw [hxb]; exact Nat.pos_iff_ne_zero.mp (h.blocks b hb).2.1, fun p hp ↦ hxb ▸ hp⟩
    · exact .inl (by rw [hl]; exact (List.mem_erase_of_ne hxb).mpr hx)
  have hbl : ∀ x ∈ bl', x ∈ σ'.live ∧ (x ∈ bl ∨ ∀ p, InRange x.1 x.2 p → Born σc st.data.dmem p ∨ InRange b.1 b.2 p) := fun x hx ↦
    ⟨by rw [hl]; exact (List.mem_erase_of_ne (a := x) (b := b) fun e ↦ hnb (by rw [← e]; exact hx)).mpr (h.blocks x (hsub.subset hx)).1, .inl (hsub.subset hx)⟩
  obtain ⟨a1, a2⟩ := h.after (D := fun _ ↦ False) (bl' := bl') he hr hdf hSi (Skip.Frame.of_base hF hhk) h2 h4 (h3 .rbp rfl) (List.mem_singleton_self _) (fun q hq ↦ .inl hq) (fun _ hq ↦ hq.elim)
    (fun q hq ↦ ⟨b, hb, hq⟩) hlv (fun x hx ↦ .inl (List.mem_of_mem_erase (by rw [← show σ'.live = σc.live.erase b from hl]; exact hx))) hbl (h.blApart.sublist hsub)
  exact cont st' σ' h1 h3 a1 a2

/-- **A call of `memset`** of `n` bytes at `p`. -/
theorem LRun.memset (hms : MemsetSpec c.rt Si) (hSi : Fits c Si) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! "memset") {p : BitVec 64} {n : Nat} (hdi : reg st.data .rdi = p) (hn : (reg st.data .rdx).toNat = n) (hpos : 0 < n) (hnw : NoWrap p n) {dr : List (Nat × Nat)}
    (hp : ∀ q, InRange p n q → Dst c bl dr q) (hlow : (0, 16) ∈ dr)
    (cont : ∀ st', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines bl sp' pf' pv σc st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) (InRange p n)) dr st.data σc st'.data →
      BytesAt st'.data.dmem p (List.replicate n (UInt8.ofNat (reg st.data .rsi).toNat)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, -⟩ := h.callPre he hr hdf hSi
  have ok := fun i (hi : i < n) ↦ h.dst_ok he hr hdf hSi (hp _ (inRange_of_lt p hi))
  refine Skip.memset_call hms hpc hpre hcr ?_ ?_ ?_ ?_ ?_ ?_ fun st' h1 h2 h3 h4 hF hb ↦ ?_
  all_goals rw [hdi, hn] at *
  · exact fun i hi ↦ Option.isSome_iff_ne_none.mpr fun e ↦ (ok i hi).1 (.inr (by rw [e]; rfl))
  · exact hnw
  · exact hpos
  · exact fun i hi ↦ (ok i hi).2.1
  · exact fun i hi ho ↦ (ok i hi).1 (.inl ho)
  · exact fun l hl i hi hin ↦ (h.dst_ok he hr hdf hSi (hp _ hin)).2.2 l hl i hi rfl
  · obtain ⟨a1, a2⟩ := h.filled he hr hdf hSi hp hlow h2 h4 (h3 .rbp rfl) hF
    exact cont st' h1 h3 a1 a2 hb

/-- **A call of `memcpy`** of `n` bytes from `s` to `p`. -/
theorem LRun.memcpy (hmc : MemcpySpec c.rt Si) (hSi : Fits c Si) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! "memcpy") {p s : BitVec 64} {n : Nat} (hdi : reg st.data .rdi = p) (hsi : reg st.data .rsi = s) (hn : (reg st.data .rdx).toNat = n) (hpos : 0 < n)
    (hnw : NoWrap p n) (hsM : Mapped st.data.dmem s n) (hsN : NoWrap s n) (hds : Apart p n s n) {dr : List (Nat × Nat)}
    (hp : ∀ q, InRange p n q → Dst c bl dr q) (hlow : (0, 16) ∈ dr)
    (cont : ∀ st', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines bl sp' pf' pv σc st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) (InRange p n)) dr st.data σc st'.data →
      BytesAt st'.data.dmem p (bytesOf st.data.dmem s n) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, -⟩ := h.callPre he hr hdf hSi
  have ok := fun i (hi : i < n) ↦ h.dst_ok he hr hdf hSi (hp _ (inRange_of_lt p hi))
  refine Skip.memcpy_call hmc hpc hpre hcr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun st' h1 h2 h3 h4 hF hb ↦ ?_
  all_goals simp only [hdi, hsi, hn] at *
  · exact fun i hi ↦ Option.isSome_iff_ne_none.mpr fun e ↦ (ok i hi).1 (.inr (by rw [e]; rfl))
  · exact hnw
  · exact hpos
  · exact hsM
  · exact hsN
  · exact hds
  · exact fun i hi ↦ (ok i hi).2.1
  · exact fun i hi ho ↦ (ok i hi).1 (.inl ho)
  · exact fun l hl i hi hin ↦ (h.dst_ok he hr hdf hSi (hp _ hin)).2.2 l hl i hi rfl
  · obtain ⟨a1, a2⟩ := h.filled he hr hdf hSi hp hlow h2 h4 (h3 .rbp rfl) hF
    exact cont st' h1 h3 a1 a2 hb

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.malloc
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.calloc
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.memalign
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.free
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.memset
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.memcpy
