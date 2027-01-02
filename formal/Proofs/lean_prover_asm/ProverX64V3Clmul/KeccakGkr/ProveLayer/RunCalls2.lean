module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunCalls
public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Contract
public import ProverAsm.Commit.X64.Keep.ClaimRead
public import ProverAsm.Transcript.X64Tier.Draw

/-!
# The calls of `prove_layer` into the transcript (x86-64)

- `LRun.psPre`: the run's state at the callee's entry is the callee's `PsCallPre`, with regions of the frame and blocks of the run as its other arguments;
- `LRun.psAfter`: a call that may move the proof's block and blocks of the run to new ones;
- `LRun.addScalar`, `LRun.duplex`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks eq_add_of_inRange not_unm_of_isSome inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (inRange_first live_disj)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **`add_scalar`'s contract as `prove_layer` takes it**: for a proof below `2 ^ 61` bytes, a return with the hole of the C library's data left alone, or a failed allocation. -/
def AddScalarAt [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sponge proof openings h x, proof.length < 2 ^ 61 → SpecOrAbort (Kraken.label! addScalarSym)
    (AddScalarPre rt S σ sponge proof openings h x) fun m m' ↦ AddScalarPost rt S σ sponge proof openings h x m m' ∧ HoleKept m m'

/-- The region of the frame of `f.2` bytes from the kit's offset `f.1`. -/
def frameReg (c : LCall) (f : Nat × Nat) : Region := (c.l + BitVec.ofNat 64 f.1, f.2)

end

public section

variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc σ2 : RtState} {d d' : MachineData}

omit [Kraken.Labels] in
/-- Two ranges without a common byte are apart, the first range first. -/
theorem apartB {a b : Region} (ha : NoWrap a.1 a.2) (hb : NoWrap b.1 b.2) (h1 : 0 < a.2) (h2 : 0 < b.2) (h : ∀ q, InRange a.1 a.2 q → ¬InRange b.1 b.2 q) : Apart a.1 a.2 b.1 b.2 :=
  Or.symm (apart_of_off ha hb h1 h2 h)

/-- **The round constants** are off the stack, the objects, the transcript and what the run may hand out. -/
theorem LEntry.rc_off (he : LEntry c) {q : BitVec 64} (hq : InRange rcAddr rcSize q) :
    ¬scratchRet c.m0 c.N q ∧ ¬InRegions c.rs q ∧ ¬InRange c.ps psSize q ∧ ¬InRegions c.h.blocks q ∧ ¬Prov c q ∧ ¬c.X.Shared c.lines c.m0.dmem q ∧ (c.m0.dmem.get? q).isSome := by
  have h1 := he.rcPsOff q (.inl hq)
  have h2 : ¬InRegions c.rs q := fun h ↦ (he.rsOff q h).2.1 hq
  have h3 : ¬InRange c.ps psSize q := fun h ↦ (he.psOff q (.inl h)).2 hq
  have h4 : ¬InRegions c.h.blocks q := fun h ↦ (he.psOff q (.inr h)).2 hq
  have h5 := he.shared q (.inr (.inl hq))
  have h6 : (c.m0.dmem.get? q).isSome := by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    have hl : ProverAsm.Statement.Keccak.rcBytes.length = rcSize := ProverAsm.Commit.X64.Keep.rcBytes_length
    rw [he.pre.1.2.2.2.2.1 i (by rw [hl]; exact hi)]
    rfl
  refine ⟨h1.1, h2, h3, h4, ?_, h5, h6⟩
  rintro (h | h | h | h)
  · exact h1.2 h
  · exact not_unm_of_isSome h6 h
  · exact h5 (oldLine_shared h)
  · exact h4 (block_blocks h)

/-- The round constants keep their bytes. -/
theorem LRun.rcAt (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) : RcAt d.dmem := fun i hi ↦ by
  have hl : ProverAsm.Statement.Keccak.rcBytes.length = rcSize := ProverAsm.Commit.X64.Keep.rcBytes_length
  have hq : InRange rcAddr rcSize (rcAddr + BitVec.ofNat 64 i) := inRange_of_lt _ (by rw [← hl]; exact hi)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he.rc_off hq
  refine (h.frame.get_eq (fun ho ↦ h5 (.inl ho)) ?_ (fun hg ↦ h5 (.inr (.inr hg))) h7).trans (he.pre.1.2.2.2.2.1 i hi)
  rintro (h' | h' | h' | h' | h')
  · exact h1 (scratch_ret h')
  · exact h2 (out_rs (.inl h'))
  · exact h2 (out_rs (.inr h'))
  · exact h3 h'
  · exact h6 (.inl h')

/-- **The precondition of a call on the transcript**, from the run's state at the callee's entry: its other arguments are the round constants, regions `fs` of the frame and blocks `bs` of the run. -/
theorem LRun.psPre (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) {Si : Nat} (hSi : Fits c Si) {fs : List (Nat × Nat)}
    (hfs : ∀ f ∈ fs, 16 ≤ f.1 ∧ 0 < f.2 ∧ f.1 + f.2 ≤ 74480) (hfp : fs.Pairwise fun f g ↦ f.1 + f.2 ≤ g.1 ∨ g.1 + g.2 ≤ f.1) {bs : List Region} (hbs : bs.Sublist bl) :
    PsCallPre c.rt Si σc c.ps sp' pf' c.os (hT c pv) ((rcAddr, rcSize) :: (fs.map (frameReg c) ++ bs)) d := by
  obtain ⟨hpre, hcr, hSi'⟩ := h.callPre he hr hdf hSi
  have L := h.lst he (r := 8) hr hdf
  have hfr := he.frameOk.1
  have hrd := hr
  have hnwF : ∀ f ∈ fs, NoWrap (frameReg c f).1 (frameReg c f).2 ∧ (frameReg c f).1.toNat = c.l.toNat + f.1 := fun f hf ↦ by
    obtain ⟨h1, h2, h3⟩ := hfs f hf
    have e : (c.dc.base + BitVec.ofNat 64 f.1).toNat = c.dc.base.toNat + f.1 := hfr.base_add (show f.1 < 74480 by omega)
    have t := hfr.top
    have k : skipK.fsz = 74480 := rfl
    refine ⟨?_, e⟩
    show (c.dc.base + BitVec.ofNat 64 f.1).toNat + f.2 ≤ 2 ^ 64
    omega
  -- The kinds of the bytes.
  have bS : ∀ q, InRange (stackRegion d Si).1 (stackRegion d Si).2 q → scratchRet c.m0 c.N q := fun q hq ↦ he.stk_ret (scratchRet_stk hfr hr hSi' hq)
  have bF : ∀ f ∈ fs, ∀ q, InRange (frameReg c f).1 (frameReg c f).2 q → scratchRet c.m0 c.N q ∧ ¬scratchRet d Si q := fun f hf q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    obtain ⟨h1, h2, h3⟩ := hfs f hf
    have hi' : i < f.2 := hi
    rw [show (frameReg c f).1 + BitVec.ofNat 64 i = c.l + BitVec.ofNat 64 (f.1 + i) from Prove.add_add_ofNat _ _ _]
    exact ⟨he.stk_ret (hfr.frame_stack (o := f.1 + i) (show f.1 + i < 74480 by omega)), L.offScratch hSi' (by omega) (by omega)⟩
  have bB : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬scratchRet c.m0 c.N q ∧ ¬PsB c pv q ∧ Prov c q := fun b hb q hq ↦
    have := h.block_off he (hbs.subset hb) hq
    ⟨this.1, this.2.1, (h.blocks b (hbs.subset hb)).2.2 q hq⟩
  have bP : ∀ r ∈ (c.ps, psSize) :: (hT c pv).blocks, ∀ q, InRange r.1 r.2 q → PsB c pv q := fun r hr q hq ↦
    (List.mem_cons.mp hr).elim (fun e ↦ .inl (by rw [e] at hq; exact hq)) fun hr ↦ .inr ⟨r, hr, hq⟩
  have rcP : ∀ q, InRange rcAddr rcSize q → ¬PsB c pv q := fun q hq hp ↦ by
    obtain ⟨-, -, h3, h4, h5, -, -⟩ := he.rc_off hq
    rcases hp with hp | ⟨b, hb, hp⟩
    · exact h3 hp
    · exact (hT_blocks hb).elim (fun hb ↦ h5 (h.pvFrom q ⟨b, hb, hp⟩)) fun hb ↦ h4 ⟨b, hb.1, hp⟩
  have pos : ∀ r ∈ (c.ps, psSize) :: (hT c pv).blocks, 0 < r.2 := fun r hr ↦ (List.mem_cons.mp hr).elim (fun e ↦ by rw [e]; exact (by decide : 0 < psSize)) Prove.psBlocks_pos
  have hD := h.ps.2.2.2.2.2.2
  have nwB : ∀ b ∈ bs, NoWrap b.1 b.2 ∧ 0 < b.2 := fun b hb ↦ ⟨(h.frame.2.2.1.2.2 b (h.blocks b (hbs.subset hb)).1).2.1, (h.blocks b (hbs.subset hb)).2.1⟩
  have nwS : NoWrap (stackRegion d Si).1 (stackRegion d Si).2 := by
    obtain ⟨a1, a2, -⟩ := hpre.1
    have : (rspOf d - BitVec.ofNat 64 Si).toNat = (rspOf d).toNat - Si := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans a1), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt a1 (BitVec.isLt _))]
    show (rspOf d - BitVec.ofNat 64 Si).toNat + (Si + 8) ≤ 2 ^ 64
    omega
  have rc0 : 0 < rcSize := by decide
  have rcN : NoWrap rcAddr rcSize := he.pre.1.2.2.2.2.2.2.2.2.2.1
  -- The arguments past the round constants.
  have E : ∀ r ∈ fs.map (frameReg c) ++ bs, NoWrap r.1 r.2 ∧ 0 < r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬scratchRet d Si q ∧ ¬InRange rcAddr rcSize q ∧ ¬PsB c pv q ∧ ¬σc.own q := fun r hr ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
      refine ⟨(hnwF f hf).1, (hfs f hf).2.1, fun q hq ↦ ⟨(bF f hf q hq).2, fun hc ↦ (he.rc_off hc).1 (bF f hf q hq).1, h.obj_ps he (.inl (bF f hf q hq).1),
        fun ho ↦ h.fix_off he (.inl (bF f hf q hq).1) (.inl ho)⟩⟩
    · exact ⟨(nwB r hr).1, (nwB r hr).2, fun q hq ↦ ⟨fun hs ↦ (bB r hr q hq).1 (he.stk_ret (scratchRet_stk hfr hrd hSi' hs)), fun hc ↦ (he.rc_off hc).2.2.2.2.1 (bB r hr q hq).2.2, (bB r hr q hq).2.1,
        fun ho ↦ h.live_off (h.blocks r (hbs.subset hr)).1 hq (.inl ho)⟩⟩
  have Ep : (fs.map (frameReg c) ++ bs).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_, h.blApart.sublist hbs, fun a ha b hb ↦ ?_⟩
    · refine (List.Pairwise.and_mem.mp hfp).imp fun {f g} ⟨hf, hg, hfg⟩ ↦ ?_
      have h1 := (hnwF f hf).2
      have h2 := (hnwF g hg).2
      unfold Apart
      rw [h1, h2]
      show c.l.toNat + f.1 + f.2 ≤ _ ∨ c.l.toNat + g.1 + g.2 ≤ _
      omega
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
      exact apartB (hnwF f hf).1 (nwB b hb).1 (hfs f hf).2.1 (nwB b hb).2 fun q h1 h2 ↦ (bB b hb q h2).1 (bF f hf q h1).1
  refine ⟨hdf, hcr.1, hpre, h.ps, ⟨fun r hr ↦ ?_, ?_⟩, fun p hp ↦ ?_, he.psGot⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact nwS
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact rcN
      · exact (E r hr).1
    · exact hD.1 r hr
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact apartB nwS rcN (Nat.succ_pos _) rc0 fun q h1 h2 ↦ (he.rc_off h2).1 (bS q h1)
        · exact apartB nwS (E r hr).1 (Nat.succ_pos _) (E r hr).2.1 fun q h1 h2 ↦ ((E r hr).2.2 q h2).1 h1
      · exact apartB nwS (hD.1 r hr) (Nat.succ_pos _) (pos r hr) fun q h1 h2 ↦ h.obj_ps he (.inl (bS q h1)) (bP r hr q h2)
    · refine List.pairwise_append.mpr ⟨List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, Ep⟩, hD.2, fun a ha b hb ↦ ?_⟩
      · exact apartB rcN (E r hr).1 rc0 (E r hr).2.1 fun q h1 h2 ↦ ((E r hr).2.2 q h2).2.1 h1
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact apartB rcN (hD.1 b hb) rc0 (pos b hb) fun q h1 h2 ↦ rcP q h1 (bP b hb q h2)
        · exact apartB (E a ha).1 (hD.1 b hb) (E a ha).2.1 (pos b hb) fun q h1 h2 ↦ ((E a ha).2.2 q h1).2.2.1 (bP b hb q h2)
  · obtain ⟨r, hr, hq⟩ := hp
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fun ho ↦ h.fix_off he (.inr (.inl (.inl hq))) (.inl ho)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fun ho ↦ (he.rc_off hq).2.2.2.2.1 (h.born (.inl ho))
    · exact ((E r hr).2.2 p hq).2.2.2

omit [Kraken.Labels] in
/-- A `Vec`'s block is alone. -/
theorem block_pair (h : VecHdr) (n : Nat) : (h.block n).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
  unfold VecHdr.block
  split
  · exact .nil
  · exact List.pairwise_singleton ..

omit [Kraken.Labels] in
/-- The transcript's blocks are live. -/
theorem ps_live {σ : RtState} {m : DataMem} {a : BitVec 64} {s : Sponge} {pr : List UInt8} {os : List (List UInt8)} {h : PsHeap} (hp : ProverStateAt σ m a s pr os h) : ∀ b ∈ h.blocks, b ∈ σ.live := by
  intro b hb
  obtain ⟨-, hpv, -, hobl, hsl, hslots, -⟩ := hp
  simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap] at hb
  rcases hb with (hb | hb) | ⟨s, hs, hb⟩
  · exact (hpv.2.1 b hb).1
  · exact (hobl b hb).1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact ((hslots i (by rw [← hsl]; exact hi) hi).2.1 b hb).1

/-- **A call's effect on the runtime as a `Frame`**: it writes its stack and `W`, none of it the runtime's afterwards, and may take and unmap `G`. -/
theorem frame_of_rel {rt : Runtime} {n : Nat} {σ σ' : RtState} {W G G0 Rel : BitVec 64 → Prop} {m m' : MachineData} (h : RtPostRel rt n σ σ' G0 Rel m m') (h0 : ∀ q, G0 q → W q ∨ G q)
    (hR : ∀ q, Rel q → G q) (hW : ∀ q, W q → ¬σ'.own q) (hh : HoleKept m m') : Skip.Frame rt σ σ' (fun q ↦ scratch m n q ∨ W q) G m m' :=
  ⟨fun q hq ↦ h.1.2 q fun h' ↦ hq (h'.imp_right (hR q)), h.inv, h.apart, fun q hq ↦ h.frame q fun h' ↦ hq (by
      rcases h' with h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl (.inl h'))
      · exact (h0 q h').elim (fun h ↦ .inr (.inl (.inr h))) fun h ↦ .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h'))),
    fun q hq ↦ by
      rcases h.owns q hq with h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact (h0 q h').elim (fun h ↦ absurd hq (hW q h)) fun h ↦ .inr (.inr h), h.got, h.threads, hh⟩

/-- **After a call that may move the proof's block and the run's blocks `gone`** to the blocks `pv'.block 1 ++ nb`: it writes its stack, the frame's ranges `dr`, the transcript's `288` bytes and the run's own bytes `D`.
The blocks `keep` stay. -/
theorem LRun.moved (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) {Si : Nat} (hSi : Fits c Si) {W D : BitVec 64 → Prop}
    {gone keep nb : List Region} {dr : List (Nat × Nat)} (hF : Skip.Frame c.rt σc σ2 (fun q ↦ scratch d Si q ∨ W q) (InRegions (pv.block 1 ++ gone)) d d')
    (hr' : rspOf d' = rspOf d + 8#64) (hdf' : d'.df = false) (hbp' : reg d' .rbp = reg d .rbp) (hlow : (0, 16) ∈ dr) (hW : ∀ q, W q → InDr c dr q ∨ InRange c.ps psSize q ∨ D q) (hD : ∀ q, D q → Ours c bl q)
    (hgone : ∀ b ∈ gone, b ∈ bl) (hkeep : keep.Sublist bl) (hdisj : ∀ b ∈ keep, b ∉ gone) {sp'' : Sponge} {pf'' : List UInt8} {pv' : VecHdr}
    (hps : ProverStateAt σ2 d'.dmem c.ps sp'' pf'' c.os (hT c pv')) (hsw : LiveSwap σc σ2 (pv.block 1 ++ gone) (pv'.block 1 ++ nb))
    (hfrom : ∀ b ∈ pv'.block 1 ++ nb, b ∈ pv.block 1 ++ gone ∨ ∀ q, InRange b.1 b.2 q → Born σc d.dmem q ∨ InRegions (pv.block 1 ++ gone) q)
    (hap : (pv'.block 1 ++ nb).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    LRun c lines (nb ++ keep) sp'' pf'' pv' σ2 d' ∧ LSt c.dc 16 (KeepBut c σc d.dmem (InRegions (pv.block 1 ++ gone)) fun q ↦ InRange c.ps psSize q ∨ D q) dr d σ2 d' := by
  obtain ⟨-, -, hSi'⟩ := h.callPre he hr hdf hSi
  have hfr := he.frameOk.1
  have L := h.lst he (r := 8) hr hdf
  have hla := h.frame.2.2.1
  have hla2 := hF.2.2.1
  have hpvb : ∀ b ∈ pv.block 1, b ∈ (hT c pv).blocks := fun b hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)
  -- The blocks that the call may take are live, off the stack.
  have hold : ∀ b ∈ pv.block 1 ++ gone, b ∈ σc.live ∧ ∀ q, InRange b.1 b.2 q → ¬scratchRet c.m0 c.N q := fun b hb ↦ (List.mem_append.mp hb).elim
    (fun hb ↦ ⟨h.psLive b (hpvb b hb), fun q hq hs ↦ h.obj_ps he (.inl hs) (.inr ⟨b, hpvb b hb, hq⟩)⟩)
    fun hb ↦ ⟨(h.blocks b (hgone b hb)).1, fun q hq ↦ (h.block_off he (hgone b hb) hq).1⟩
  have first : ∀ {x : Region}, x ∈ σc.live → InRange x.1 x.2 x.1 := fun hx ↦ inRange_first (hla.2.2 _ hx).2.2.2.2.1
  -- A block that stays is none of the new ones.
  have ne : ∀ x ∈ σc.live, x ∉ pv.block 1 ++ gone → ∀ b ∈ pv'.block 1 ++ nb, b ≠ x := fun x hx hnx b hb e ↦ by
    subst e
    rcases hfrom b hb with h' | h'
    · exact hnx h'
    · rcases h' _ (first hx) with h' | ⟨y, hy, hin⟩
      · exact h.live_off hx (first hx) h'
      · exact live_disj hla hx (hold y hy).1 (fun e ↦ hnx (e ▸ hy)) (first hx) hin
  have stay : ∀ x ∈ σc.live, x ∉ pv.block 1 ++ gone → x ∈ σ2.live := fun x hx hnx ↦ (hsw x).mpr (.inl ⟨hx, hnx⟩)
  have isNew : ∀ b ∈ pv'.block 1 ++ nb, b ∈ σ2.live := fun b hb ↦ (hsw b).mpr (.inr hb)
  have kp : ∀ b ∈ keep, b ∈ σc.live ∧ b ∉ pv.block 1 ++ gone := fun b hb ↦ ⟨(h.blocks b (hkeep.subset hb)).1, fun h' ↦ (List.mem_append.mp h').elim
    (fun h' ↦ (h.blOff b (hkeep.subset hb) b.1 (first (h.blocks b (hkeep.subset hb)).1)).2.2 ⟨b, hpvb b h', first (h.blocks b (hkeep.subset hb)).1⟩) (hdisj b hb)⟩
  -- A block of the openings stays.
  have op : ∀ x ∈ (hT c pv').blocks, x ∈ pv'.block 1 ∨ (x ∈ σc.live ∧ x ∉ pv.block 1 ++ gone ∧ x ∈ (hT c pv).blocks) := fun x hx ↦ by
    have hx : x ∈ pv'.block 1 ++ (c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1)) := by rw [← List.append_assoc]; exact hx
    refine (List.mem_append.mp hx).imp_right fun hx ↦ ?_
    have hm : x ∈ (hT c pv).blocks := by
      show x ∈ pv.block 1 ++ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1)
      rw [List.append_assoc]
      exact List.mem_append_right _ hx
    have hl := h.psLive x hm
    refine ⟨hl, fun h' ↦ ?_, hm⟩
    rcases List.mem_append.mp h' with h' | h'
    · have hp : (pv.block 1 ++ (c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1))).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
        rw [← List.append_assoc]
        exact (List.pairwise_cons.mp h.ps.2.2.2.2.2.2.2).2
      have h0 := (hla.2.2 x hl).2.2.2.2.1
      have := (List.pairwise_append.mp hp).2.2 x h' x hx
      unfold Apart at this
      omega
    · exact (h.blOff x (hgone x h') x.1 (first hl)).2.2 ⟨x, hm, first hl⟩
  have dis2 : ∀ {x y : Region}, x ∈ σ2.live → y ∈ σ2.live → x ≠ y → Apart x.1 x.2 y.1 y.2 := fun hx hy hxy ↦
    @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hla2.2.1 _ hx _ hy hxy
  have hWo : ∀ q, (scratch d Si q ∨ W q) → scratch c.m0 c.N q ∨ (InRange c.out 456 q ∨ InRegions (scratchBlocks c.tb c.pdb) q) ∨ InRange c.ps psSize q ∨ ∃ b ∈ bl, InRange b.1 b.2 q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact .inl (he.stk_scratch (scratchRet_stk hfr hr hSi' (scratch_ret hq)))
    rcases hW q hq with ⟨_, _, j, hj, _, _, rfl⟩ | hq | hq
    · exact .inl (he.stk_scratch (hfr.frame_stack hj))
    · exact .inr (.inr (.inl hq))
    · exact (hD q hq).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr h))
  refine ⟨h.call he hF.base hF.hole hWo (fun q ⟨b, hb, hq⟩ ↦ (List.mem_append.mp hb).symm.imp (fun hb ↦ ⟨b, hgone b hb, hq⟩) fun hb ↦ ⟨b, hb, hq⟩)
    (fun x hx ↦ ?_) (fun b hb ↦ ?_) hps (fun q ⟨b, hb, hq⟩ ↦ ?_) (fun b hb ↦ ?_) (List.pairwise_append.mpr ⟨(List.pairwise_append.mp hap).2.1, h.blApart.sublist hkeep, fun a ha b hb ↦ ?_⟩),
    ((L.sub (X' := KeepBut c σc d.dmem (InRegions (pv.block 1 ++ gone)) fun q ↦ InRange c.ps psSize q ∨ D q) fun q hq ↦ hq.1).more hlow).call hSi' hF hr' hdf' hbp' (fun q hq ↦ ?_)
      (fun q hq ↦ ⟨fun hk ↦ hk.2.2 hq, fun hs ↦ ?_⟩) fun q hq ↦ ⟨fun hk ↦ hk.2.1 hq, fun hs ↦ ?_⟩⟩
  · by_cases hx' : x ∈ pv.block 1 ++ gone
    · exact .inr ⟨Nat.pos_iff_ne_zero.mp (hla.2.2 x hx).2.2.2.2.1, fun p hp ↦ ⟨x, hx', hp⟩⟩
    · exact .inl (stay x hx hx')
  · rcases (hsw b).mp hb with hb | hb
    · exact .inl hb.1
    · rcases hfrom b hb with h' | h'
      · exact .inl (hold b h').1
      · exact .inr h'
  · rcases hfrom b (List.mem_append_left _ hb) with h' | h'
    · exact .inr (.inr ⟨b, h', hq⟩)
    · exact .inr (h' q hq)
  · have hl : b ∈ σ2.live := (List.mem_append.mp hb).elim (fun hb ↦ isNew b (List.mem_append_right _ hb)) fun hb ↦ stay b (kp b hb).1 (kp b hb).2
    refine ⟨hl, (hla2.2.2 b hl).2.2.2.2.1, (List.mem_append.mp hb).elim (fun hb ↦ ?_) fun hb ↦ .inl (hkeep.subset hb), fun q hq ⟨x, hx, hin⟩ ↦ ?_⟩
    · rcases hfrom b (List.mem_append_right _ hb) with h' | h'
      · exact .inr fun q hq ↦ .inr ⟨b, h', hq⟩
      · exact .inr h'
    · have hxl : x ∈ σ2.live := ps_live hps x hx
      have hne : Apart b.1 b.2 x.1 x.2 := by
        rcases op x hx with hx | ⟨h1, h2, h3⟩
        · rcases List.mem_append.mp hb with hb | hb
          · exact Or.symm ((List.pairwise_append.mp hap).2.2 x hx b hb)
          · exact Or.symm (dis2 hxl hl (ne b (kp b hb).1 (kp b hb).2 x (List.mem_append_left _ hx)))
        · rcases List.mem_append.mp hb with hb | hb
          · exact dis2 hl hxl (ne x h1 h2 b (List.mem_append_right _ hb))
          · exact absurd ⟨x, h3, hin⟩ (h.blOff b (hkeep.subset hb) q hq).2.2
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart hne (hla2.2.2 b hl).2.1 (hla2.2.2 x hxl).2.1 hin hq
  · exact dis2 (isNew a (List.mem_append_right _ ha)) (stay b (kp b hb).1 (kp b hb).2) (ne b (kp b hb).1 (kp b hb).2 a (List.mem_append_right _ ha))
  · exact hq.imp_right fun hq ↦ hW q hq
  · rcases hq with hq | hq
    · exact h.obj_ps he (.inl (he.stk_ret hs)) (.inl hq)
    · exact (hD q hq).elim (fun hq ↦ (he.rsOff q (out_rs hq)).1 (he.stk_ret hs)) fun ⟨b, hb, hq⟩ ↦ (h.block_off he hb hq).1 (he.stk_ret hs)
  · obtain ⟨b, hb, hq⟩ := hq
    exact (hold b hb).2 q hq (he.stk_ret hs)

end

public section

variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {S : Nat} {R : MachineState → Prop}

/-- **The run from a state to where a rule takes it.** A rule that goes from `st` to each state of `P`, as the lemmas on the calls do, gives also that `st` reaches it, which a named stop after the call needs. -/
theorem withReach {P : MachineState → Prop} (h : ∀ R, (∀ s, P s → Eventually (step1 Host.exe) R s) → Eventually (step1 Host.exe) R st)
    (cont : ∀ s, P s → Reaches st s → Eventually (step1 Host.exe) R s) : Eventually (step1 Host.exe) R st :=
  (eventually_reaches (h P fun _ hs ↦ .done _ hs)).bind fun s ⟨h1, h2⟩ ↦ cont s h1 h2

/-- **A call of `add_scalar`** on the element at the frame's offset `o`. Its other end is a failed allocation. -/
theorem LRun.addScalar (hadd : AddScalarAt c.rt S) (hSi : Fits c (addScalarStack S)) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64)
    (hdf : st.data.df = false) (hpc : st.pc = Kraken.label! addScalarSym) (hdi : reg st.data .rdi = c.ps) {o : Nat} (hsi : reg st.data .rsi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 24 ≤ 74480)
    {x : E} (hx : BytesAt st.data.dmem (c.l + BitVec.ofNat 64 o) x.toBytes) (hgr : sp'.ground = none) (hlen : pf'.length < 2 ^ 61) (hab : ∀ st', AllocAbort st' → Reaches st st' → R st')
    (cont : ∀ st' σ' pv', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines bl (observed sp' x) (pf' ++ x.toBytes) pv' σ' st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (InRegions (pv.block 1)) (InRange c.ps psSize)) [(0, 16)] st.data σ' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hP := h.psPre he hr hdf hSi (fs := [(o, 24)]) (bs := []) (fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ⟨ho, Nat.succ_pos 23, ho'⟩) (List.pairwise_singleton ..) (List.nil_sublist _)
  have hpre : AddScalarPre c.rt S σc sp' pf' c.os (hT c pv) x st.data := ⟨by rw [hdi, hsi]; exact hP, h.rcAt he, hgr, by rw [hsi]; exact hx⟩
  have hrun := hadd σc sp' pf' c.os (hT c pv) x hlen st.data hpre
  rw [← hpc] at hrun
  refine (eventually_reaches (s := st) hrun).bind fun st' ⟨h', hre⟩ ↦ ?_
  rcases h' with ⟨h1, h2, ⟨σ', pv', hpost, hps, hsw, hmv, hno, hdj, hdf'⟩, hhk⟩ | hab'
  · rw [hdi] at hpost hps hno hdj
    have hF := frame_of_rel (W := InRange c.ps psSize) (G := InRegions (pv.block 1 ++ [])) hpost (fun q hq ↦ hq.imp_right fun hq ↦ hq.elim (fun h ↦ by rw [List.append_nil]; exact h) False.elim)
      (fun q hq ↦ by rw [List.append_nil]; exact hq) (fun q hq ho ↦ hno q ⟨_, List.mem_singleton_self _, hq⟩ ho) hhk
    have hfr : ∀ b ∈ pv'.block 1 ++ [], b ∈ pv.block 1 ++ [] ∨ ∀ q, InRange b.1 b.2 q → Born σc st.data.dmem q ∨ InRegions (pv.block 1 ++ []) q := fun b hb ↦ by
      rw [List.append_nil] at hb ⊢
      rcases hmv with e | hH
      · exact .inl (e ▸ hb)
      · refine .inr fun q hq ↦ ?_
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        exact or_assoc.mpr ((hH b hb).2.2 i hi).1
    obtain ⟨a1, a2⟩ := h.moved (D := fun _ ↦ False) (gone := []) (keep := bl) (nb := []) (pv' := pv') he hr hdf hSi hF h2 hdf' (hpost.1.1 .rbp rfl) (List.mem_singleton_self _) (fun q hq ↦ .inr (.inl hq))
      (fun _ hq ↦ hq.elim) (fun _ hb ↦ absurd hb List.not_mem_nil) (List.Sublist.refl _) (fun _ _ ↦ List.not_mem_nil) hps (by rw [List.append_nil, List.append_nil]; exact hsw)
      hfr (by rw [List.append_nil]; exact block_pair _ _)
    rw [List.append_nil] at a2
    exact cont st' σ' pv' h1 hpost.regs a1 (a2.sub fun q hq ↦ ⟨hq.1, hq.2.1, fun h' ↦ hq.2.2 (h'.resolve_right id)⟩)
  · exact .done _ (hab st' hab' hre)

/-- **A call of `duplex`** with its challenge at the frame's offset `o`: the sponge of a draw, when no ground waits. -/
theorem LRun.duplex (hdup : DuplexSpec) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64)
    (hdf : st.data.df = false) (hpc : st.pc = Kraken.label! duplexSym) {o : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = c.ps) (ho : 16 ≤ o) (ho' : o + 24 ≤ 74480)
    (hgr : sp'.ground = none)
    (cont : ∀ st', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines bl (sampled sp').2 pf' pv σc st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (InRegions (pv.block 1)) (InRange c.ps psSize)) [(0, 16), (o, o + 24)] st.data σc st'.data →
      BytesAt st'.data.dmem (c.l + BitVec.ofNat 64 o) (sampled sp').1.toBytes → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hSi : Fits c duplexStack := Nat.le_trans (by decide) he.room
  have hP := h.psPre he hr hdf hSi (fs := [(o, 24)]) (bs := []) (fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ⟨ho, Nat.succ_pos 23, ho'⟩) (List.pairwise_singleton ..) (List.nil_sublist _)
  obtain ⟨-, -, hrt, hps, hdj, hno, -⟩ := hP
  have hdj : ProverAsm.Statement.TranscriptTier.Disjoint (stackRegion st.data duplexStack :: (rcAddr, rcSize) :: frameReg c (o, 24) :: (c.ps, psSize) :: (hT c pv).blocks) := hdj
  have hst : stateSize ≤ psSize := by decide
  have L := h.lst he (r := 8) hr hdf
  have hsmp : sampled sp' = (challengeOf (duplexed sp').state, duplexed sp') := ProverAsm.Transcript.X64Tier.sampled_none hgr
  have hpair := List.pairwise_cons.mp hdj.2
  have hps0 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair.2).2)
  have sub : ∀ q, InRange c.ps stateSize q → InRange c.ps psSize q := fun q hq ↦ Nat.lt_of_lt_of_le hq hst
  have shr : ∀ {a : BitVec 64} {n : Nat}, Apart a n c.ps psSize → Apart a n c.ps stateSize := fun h ↦ h.imp_right fun h ↦ Nat.le_trans (Nat.add_le_add_left hst _) h
  have nwO : NoWrap (c.l + BitVec.ofNat 64 o) 24 := hdj.1 (frameReg c (o, 24)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hpre : DuplexPre sp' st.data := by
    refine ⟨hdf, hrt.1, h.rcAt he, by rw [hsi]; exact hps.1, ?_, ?_⟩
    · rw [hdi]
      intro i hi
      rw [Prove.add_add_ofNat]
      exact (L.frameAt (o := o + i) (by have : i < 24 := hi; omega)).1
    · rw [hdi, hsi]
      refine ⟨fun r hr ↦ ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact hdj.1 _ (List.mem_cons_self ..)
        · exact hdj.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · exact Nat.le_trans (Nat.add_le_add_left hst _) he.psNoWrap
        · exact nwO
      · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton ..⟩⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact hpair.1 _ (List.mem_cons_self ..)
          · exact shr (hpair.1 (c.ps, psSize) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          · exact hpair.1 (frameReg c (o, 24)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact shr ((List.pairwise_cons.mp hpair.2).1 (c.ps, psSize) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          · exact (List.pairwise_cons.mp hpair.2).1 (frameReg c (o, 24)) (List.mem_cons_self ..)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr
          exact Or.symm (shr (hps0.1 (c.ps, psSize) (List.mem_cons_self ..)))
  refine Eventually.bind (Spec.apply (hdup sp') hpc hpre) fun st' ⟨h1, h2, hb, hfs, hs, hsv, hdf'⟩ ↦ ?_
  rw [hdi] at hb hs
  rw [hsi] at hfs hs
  have hoff : ∀ q, (InRange c.ps stateSize q ∨ InRange (c.l + BitVec.ofNat 64 o) 24 q ∨ scratch st.data duplexStack q) → scratchRet c.m0 c.N q ∨ InRange c.ps stateSize q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inr hq
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      rw [Prove.add_add_ofNat]
      exact .inl (he.stk_ret (he.frameOk.1.frame_stack (o := o + i) (show o + i < 74480 by omega)))
    · exact .inl (he.stk_ret (scratchRet_stk he.frameOk.1 hr (he.fits hSi) (scratch_ret hq)))
  have hnwP : NoWrap c.ps psSize := he.psNoWrap
  have hps' : ProverStateAt σc st'.data.dmem c.ps (duplexed sp') pf' c.os (hT c pv) := ProverAsm.Transcript.X64Tier.ProverStateAt.keep_fs h.ps hfs hsv.2 hs
    (fun q hq ↦ by
      have hq' : ¬InRegions (hT c pv).blocks q := fun hb ↦ (hoff q hq).elim (fun hs ↦ h.obj_ps he (.inl hs) (.inr hb)) fun hs ↦ by
        obtain ⟨b, hb, hin⟩ := hb
        exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp h.ps.2.2.2.2.2.2.2).1 b hb) hnwP (h.ps.2.2.2.2.2.2.1 b (List.mem_cons_of_mem _ hb)) hin (sub q hs)
      refine ⟨fun hp ↦ (hoff q hq).elim (fun hs ↦ h.obj_ps he (.inl hs) (.inl ?_)) fun hs ↦ ?_, hq'⟩
      · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
        rw [Prove.add_add_ofNat]
        exact inRange_of_lt _ (by unfold proofOff psSize at *; omega)
      · unfold NoWrap psSize at hnwP
        unfold InRange proofOff psSize at hp
        unfold InRange stateSize at hs
        bv_omega)
    h.psLive
  have hF : Skip.Frame c.rt σc σc (fun q ↦ scratch st.data duplexStack q ∨ (InRange c.ps stateSize q ∨ InRange (c.l + BitVec.ofNat 64 o) 24 q)) (InRegions (pv.block 1 ++ [])) st.data st'.data := by
    have hoff' : ∀ q, (scratch st.data duplexStack q ∨ (InRange c.ps stateSize q ∨ InRange (c.l + BitVec.ofNat 64 o) 24 q)) → scratchRet c.m0 c.N q ∨ InRange c.ps psSize q := fun q hq ↦
      (hoff q (by rcases hq with h | h | h; exacts [.inr (.inr h), .inl h, .inr (.inl h)])).imp_right (sub q)
    refine (Skip.Frame.of_heap_writes h.frame.2.1 h.frame.2.2.1 h.frame.2.2.2.2.2.1 hsv.2 (fun q hq ↦ hs q fun h' ↦ hq (by rcases h' with h | h | h; exacts [.inr (.inl h), .inr (.inr h), .inl h]))
      (fun q hq ho ↦ h.fix_off he ((hoff' q hq).imp_right fun h ↦ .inl (.inl h)) (.inl ho)) (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_).mono (fun _ h ↦ h) fun _ h ↦ h.elim
    · refine Classical.byContradiction fun hn ↦ h.fix_off he ((hoff' q hq).imp_right fun h ↦ .inl (.inl h)) (.inr ?_)
      cases hq' : st.data.dmem.get? q <;> simp_all
    · obtain ⟨g1, -, g3, -⟩ := h.got_off he hl hi
      exact (hoff' _ hq).elim g1 g3
  have hlvP : ∀ b ∈ pv.block 1, b ∈ σc.live := fun b hb ↦ h.psLive b (List.mem_append_left _ (List.mem_append_left _ hb))
  have hsw : LiveSwap σc σc (pv.block 1 ++ []) (pv.block 1 ++ []) := fun b ↦ by
    rw [List.append_nil]
    by_cases hb : b ∈ pv.block 1
    · exact ⟨fun _ ↦ .inr hb, fun _ ↦ hlvP b hb⟩
    · exact ⟨fun h ↦ .inl ⟨h, hb⟩, fun h ↦ h.elim (·.1) fun h ↦ absurd h hb⟩
  have hWd : ∀ q, (InRange c.ps stateSize q ∨ InRange (c.l + BitVec.ofNat 64 o) 24 q) → InDr c [(0, 16), (o, o + 24)] q ∨ InRange c.ps psSize q ∨ False := fun q hq ↦ by
    rcases hq with hq | hq
    · exact .inr (.inl (sub q hq))
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), o + i, by omega, by simp, by simp only; omega, Prove.add_add_ofNat _ _ _⟩
  obtain ⟨a1, a2⟩ := h.moved (D := fun _ ↦ False) (gone := []) (keep := bl) (nb := []) (pv' := pv) (dr := [(0, 16), (o, o + 24)]) he hr hdf hSi hF h2 hdf' (hsv.1 .rbp rfl) (List.mem_cons_self ..)
    hWd (fun _ hq ↦ hq.elim) (fun _ hb ↦ absurd hb List.not_mem_nil) (List.Sublist.refl _) (fun _ _ ↦ List.not_mem_nil) hps' hsw (fun b hb ↦ .inl hb) (by rw [List.append_nil]; exact block_pair _ _)
  rw [List.append_nil] at a2
  rw [hsmp] at cont
  exact cont st' h1 (fun r hr ↦ hsv.1 r hr) a1 (a2.sub fun q hq ↦ ⟨hq.1, hq.2.1, fun h' ↦ hq.2.2 (h'.resolve_right id)⟩) hb

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.addScalar
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.duplex
