module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.LanesStep
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Frame
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Step

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the reads: `Mid` and `RowKit`'s pieces

The reads run on `RowKit`'s frame, as a row piece (`RowKit.RC`): `Mid.rc` turns `KECCAK`'s state
between its pieces (`Mid`) into a row piece's precondition, and `mid_of_rc` turns a row piece's
precondition back into `Mid`, `keccak_steps` off the segment's machine from the entry
(`lanes_offSeg`) and so kept, live and apart from the new blocks across the step from the entry.
`kept_word` reads a frame word of the entry outside `fw` at a later end of the handler.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM LeanVM.Semantics

public section

/-- The handler's frame writes lie in the frame. -/
theorem fwOffs_bnd : fwOffs.all (fun q ↦ decide (q.1 + q.2 ≤ 2800 ∧ 0 < q.2)) = true := by decide

variable [Host] {c : OpCtx}

/-- **A frame byte at an offset off `fwOffs`** is none of the handler's writes. -/
theorem not_fw (H : OpPre c) {o n : Nat} (hon : o + n ≤ 2800)
    (hfree : fwOffs.all (fun q ↦ decide (q.1 + q.2 ≤ o ∨ o + n ≤ q.1)) = true) :
    ∀ i < n, ¬ fw c (c.R + BitVec.ofNat 64 (o + i)) := by
  obtain ⟨h8, htop⟩ := Arith.Back.frame_nums H
  intro i hi hw
  have ep : (c.R + BitVec.ofNat 64 (o + i)).toNat = c.R.toNat + (o + i) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold fw frameW at hw
  rcases hw with hw | ⟨q, hq, hw⟩
  · have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, ep] at hw
    omega
  · have hq' := List.all_eq_true.1 hfree q hq
    have hb := List.all_eq_true.1 fwOffs_bnd q hq
    simp only [decide_eq_true_eq] at hq' hb
    have eq1 : (c.R + BitVec.ofNat 64 q.1).toNat = c.R.toNat + q.1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eq1]; omega), eq1, ep] at hw
    omega

/-- **A frame word of the entry off `fwOffs`** is kept at a later end of the handler. -/
theorem kept_word (H : OpPre c) {m : MachineData} (hE : OpEnd c (fw c) m) {o n v : Nat}
    (hon : o + n ≤ 2800)
    (hfree : fwOffs.all (fun q ↦ decide (q.1 + q.2 ≤ o ∨ o + n ≤ q.1)) = true)
    (h : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ by
    have e : c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (o + i) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [e]
    exact hE.keep _ ((Arith.frame_range H.toHFrame (o := o + i) (k := 1) (by decide)
      (by omega)).2.2 _ (by
        have := inRange_off0 (b := c.R + BitVec.ofNat 64 (o + i)) (n := 1) (i := 0) (by decide)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this))
      (not_fw H hon hfree i hi)

variable {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
  {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

/-- **`keccak_steps` is off the segment's machine at the entry**: its 24 bytes and its block. -/
theorem lanes_offSeg (P : Pre c mo tail b8 cap out x flags la hk ks) :
    ∀ b ∈ (la, 24) :: hk.block lanesBytes,
      OffSeg c.σ c.m0.dmem c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W b := by
  have L := P.lanes
  have hla : LiveApart c.σ c.m0.dmem := P.on.rt.2.2.1
  -- the block's facts
  have hblk : ∀ b ∈ hk.block lanesBytes, NoWrap b.1 b.2 ∧ 0 < b.2 ∧
      ∀ p, InRange b.1 b.2 p → (c.m0.dmem.get? p).isSome ∧ ¬ c.σ.own p := fun b hb ↦ by
    obtain ⟨hl, hm, hnw⟩ := L.live b hb
    refine ⟨hnw, ?_, fun p hp ↦ ⟨mapped_byte hm hp, Execute.SegWalk.not_own_of_live hla hl hp⟩⟩
    unfold VecHdr.block at hb
    split at hb
    · cases hb
    · next hc =>
      rw [List.mem_singleton] at hb
      subst hb
      have : hk.cap.toNat ≠ 0 := fun h0 ↦ hc (BitVec.eq_of_toNat_eq (by simp [h0]))
      show 0 < lanesBytes * hk.cap.toNat
      simp only [lanesBytes]
      omega
  -- the header's facts
  have hhdr : ∀ p, InRange la 24 p → (c.m0.dmem.get? p).isSome := fun p hp ↦ by
    obtain ⟨h0, h8, h16, -⟩ := L.hdr
    have hj : (p - la).toNat < 24 := hp
    have ep : p = la + BitVec.ofNat 64 (p - la).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    set j := (p - la).toNat
    rw [ep]
    have shift : ∀ k, k ≤ j → la + BitVec.ofNat 64 k + BitVec.ofNat 64 (j - k) =
        la + BitVec.ofNat 64 j := fun k hk ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hk]
    by_cases j8 : j < 8
    · exact h0.1 j j8
    by_cases j16 : j < 16
    · have := h8.1 (j - 8) (by omega)
      rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, shift 8 (by omega)] at this
    · have := h16.1 (j - 16) (by omega)
      rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, shift 16 (by omega)] at this
  have hstkNW : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) :=
    Execute.SegWalk.stack_noWrap P.on.rt.1
  have estk : rspOf c.m0 - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S := by
    rw [P.rsp, BitVec.ofNat_add]
    ring
  intro b hb
  have hnw : NoWrap b.1 b.2 := by
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact L.noWrap
    · exact (hblk b hb').1
  refine ⟨hnw, ?_, fun p hp ↦ ⟨?_, ?_, ?_⟩, L.seg b hb, fun r hr ↦ ?_⟩
  · rcases List.mem_cons.1 hb with rfl | hb'
    · exact (by decide : (0 : Nat) < 24)
    · exact (hblk b hb').2.1
  · rcases List.mem_cons.1 hb with rfl | hb'
    · exact hhdr p hp
    · exact ((hblk b hb').2.2 p hp).1
  · rcases List.mem_cons.1 hb with rfl | hb'
    · exact L.notOwned p ⟨_, List.mem_singleton_self _, hp⟩
    · exact ((hblk b hb').2.2 p hp).2
  · rintro (hs | hf)
    · have hap : Apart b.1 b.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
        rw [estk]
        exact L.stack b hb
      exact not_inRange_of_apart' hnw hstkNW hap hp hs
    · exact not_inRange_of_apart' hnw P.frame.noWrap (L.frame b hb) hp hf
  · rw [List.mem_singleton] at hr
    rw [hr]
    exact L.table b hb

/-- **`Mid` is a row piece's entry**: `RowKit`'s precondition at `m`, the machine `s`. -/
theorem Mid.rc (P : Pre c mo tail b8 cap out x flags la hk ks) {s : SegMem GPow}
    {m : MachineData} (M : Mid c la hk s m) :
    ∃ σ' h' tb', (⟨c, fw c, s, m, σ', h', tb'⟩ : RC).Pre := by
  obtain ⟨σ', h', tb', hst, hra, hOn, hF, hlk, hro, -, -⟩ := M.step
  exact ⟨σ', h', tb', {
    op := P.toOpPre
    mid := M.toOpEnd
    step := hst
    rows := hra
    on := hOn
    fr := hF
    lk := hlk
    off := hro
    entry := M.entry
    own := M.own
    ownPaged := P.toOpPre.ownPaged
    align := M.align
    segW := M.segW
    pendW := kept_word P.toOpPre M.toOpEnd (o := 176) (by decide) (by decide) P.frameW.pendW
    fixW := kept_word P.toOpPre M.toOpEnd (o := 488) (by decide) (by decide) P.frameW.fixW
    pcW := kept_word P.toOpPre M.toOpEnd (o := 12) (by decide) (by decide)
      P.opLocals.pc32 }⟩

/-- **A row piece's precondition is `Mid`**: the step from the handler's entry keeps
`keccak_steps` off the machine (`lanes_offSeg`), live and apart from the new blocks. -/
theorem mid_of_rc (P : Pre c mo tail b8 cap out x flags la hk ks) {s : SegMem GPow}
    {m : MachineData} {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr}
    (Pr : (⟨c, fw c, s, m, σ', h', tb'⟩ : RC).Pre) (hrows : s.seg.rows = c.s.seg.rows) (hrg : SegMem.SameRanges c.s s)
    (hfp : WordAt m.dmem (c.R + 64#64) 8 c.fp) : Mid c la hk s m := by
  have hst := Pr.step
  have H0 := P.on.held
  have L := lanes_offSeg P
  exact {
    toOpEnd := Pr.mid
    step := ⟨σ', h', tb', hst, Pr.rows, Pr.on, Pr.fr, Pr.lk, Pr.off,
      fun b hb ↦ hst.offSeg_live (L b (List.mem_cons_of_mem _ hb)) (P.lanes.live b hb).1 H0 b
        (List.mem_singleton_self _),
      fun b hb r hr ↦ hst.offSeg_apart_new H0 (L b (List.mem_cons_of_mem _ hb)) r hr⟩
    entry := Pr.entry
    own := Pr.own
    ranges := hrg
    rowsEq := hrows
    align := Pr.align
    segW := Pr.segW
    fpW := hfp
    lanes := fun p hp ↦ hp.elim (fun h ↦ hst.offSeg_kept H0 (L _ List.mem_cons_self) p h)
      fun ⟨b, hb, hpb⟩ ↦ hst.offSeg_kept H0 (L b (List.mem_cons_of_mem _ hb)) p hpb }

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads
