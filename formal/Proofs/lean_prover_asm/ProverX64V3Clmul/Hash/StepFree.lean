module

public import ProverX64V3Clmul.Hash.StepExit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the resize's end

The steps from links' 131 (the header's words; `free` of the old block, if there is one) and 150
(after `free`).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

section
variable [Kraken.Labels] {C : Copy} {c : Ctx C} {d d' : MachineData}

/-- **A header and its table in memory that is the same there.** -/
theorem rawTab_same (ok : C.Ok) {ctrl : BitVec 64} {t : Tab C} (h : RawTableAt C.esz C.enc d.dmem c.hdr ctrl t)
    (hN : BlkN C.esz ctrl t.mask)
    (hh : ∀ i < 32, d'.dmem.get? (c.hdr + BitVec.ofNat 64 i) = d.dmem.get? (c.hdr + BitVec.ofNat 64 i))
    (hs : ∀ a, InRange (blkOf C.esz ctrl t.mask).1 (blkOf C.esz ctrl t.mask).2 a → d'.dmem.get? a = d.dmem.get? a) :
    RawTableAt C.esz C.enc d'.dmem c.hdr ctrl t := by
  have ht := TabAt.same (d' := d') ok (ctrl := ctrl) (t := t) ⟨h.ctrlBytes, h.elems⟩ hN hs
  exact ⟨h.ptr.of_agree fun i hi => hh i (by omega), word_same (o := 8) h.mask fun i hi => hh _ (by omega),
    word_same (o := 16) h.growth fun i hi => hh _ (by omega),
    word_same (o := 24) h.items fun i hi => hh _ (by omega), h.align, ht.1, ht.2⟩

/-- The end state reads the data memory alone. -/
theorem Fin.congr {σ' : RtState} {L bl : List Region} {ctrl' : BitVec 64} {t' : Tab C}
    (h : Fin c σ' L bl ctrl' t' d) (he : d'.dmem = d.dmem) : Fin c σ' L bl ctrl' t' d' := by
  obtain ⟨⟨h1, h2, ht, h3, h4⟩, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨⟨by rw [he]; exact h1, h2, ht, h3, fun b hb => ?_⟩, h5, by rw [he]; exact h6, h7, h8,
    h9.imp_right fun h b hb => ?_, h10, by rw [he]; exact h11⟩
  · have := h4 b hb
    exact ⟨by rw [he]; exact this.1, this.2⟩
  · have := h b hb
    exact ⟨by rw [he]; exact this.1, this.2⟩

/-- A clean region's byte is not on a callee's stack, nor the runtime's, nor in the old block. -/
theorem clean_call (he : Entry c) {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p ∨ InRegions c.blk p)
    (hd : rspOf d = c.base) {b : BitVec 64} {n i : Nat} (hc : Clean c b n) (hi : i < n) :
    ¬σ'.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d c.S (b + BitVec.ofNat 64 i) ∧
      ¬InRegions c.blk (b + BitVec.ofNat 64 i) :=
  ⟨not_own_clean hown hc hi, fun h => hc.2.2 i hi (he.scratch_out hd h), fun h => hc.2.2 i hi (.inr (.inr h))⟩

theorem scratch_ret {S : Nat} {a : BitVec 64} (h : scratch d S a) : scratchRet d S a := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

end

end

public section

variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **RSP at a call** from the frame's base. -/
theorem rsp_call {A : Cut2} (hrs : ∃ ws, A.rs = base5 ++ ws) (h17 : g 17 = c.base) {S : SState} {d d1 : MachineData}
    (hm : Match (A.envAt k g d) S d1) (h : rOk S .rsp (.ptr 0 0) = true) : rspOf d1 = c.base := by
  obtain ⟨ws, hrs⟩ := hrs
  rw [show rspOf d1 = _ from hm.regs .rsp (.ptr 0 0) (of_decide_eq_true h)]
  show (A.envAt k g d).base 0 + BitVec.ofInt 64 0 = _
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine (Env.base_eq (n := 120) ?_).trans h17
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, hrs]
  rfl

/-- The base regions' bytes at a cut over them. -/
theorem base_call (he : Entry c) {A : Cut2} (cA : CutOk C A []) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k c.m0 frameSize (Out c) H A P g st c.rel)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) : Clean c b n := by
  obtain ⟨h17, h5, hl⟩ := base_ghosts he.ok cA hA
  have hlt : r < 5 := by
    have h := regions_lt (B := A.toCut) (g' := g) hr
    rw [cA.rs] at h
    simpa [base5] using h
  refine he.base_clean (r := r) ?_
  rw [← base_regions cA.rs h17 h5 hl hlt]
  exact hr

/-- **The old block's `free`**: the end state keeps the new table. -/
theorem fin_free (he : Entry c) (h0 : c.t.mask ≠ 0) {σ' σ2 : RtState} {nc : BitVec 64} {nm : Nat} {d1 d2 : MachineData}
    (hp : ∃ b, nm + 1 = 2 ^ b) (h3 : 3 ≤ nm) (hcap : c.t.items + 1 ≤ capOf nm)
    (hrt : RtNow c σ' c.σ.live [blkOf C.esz nc nm] d1) (hd : rspOf d1 = c.base) (hk : KeptRel c.rel c.m0.dmem d1.dmem)
    (htab : RawTableAt C.esz C.enc d1.dmem c.hdr nc (cur c.t nm (c.t.mask + 1)))
    (hpost : RtPostFree c.rt c.S σ' σ2 (InRange (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2) d1 d2)
    (hlive : σ2.live = σ'.live.erase (blkOf C.esz c.ctrl c.t.mask)) :
    Fin c σ2 (c.σ.live.erase (blkOf C.esz c.ctrl c.t.mask)) [blkOf C.esz nc nm] nc
      (cur c.t nm (c.t.mask + 1)) d2 := by
  have hbl := blk_eq he h0
  have hh := hrt.handed _ (List.mem_singleton_self _)
  have hap := hrt.apart he h0
  have hWo := win_oldBlk he ⟨_, _, hrt⟩ h0
  have hN := blkN_of he.ok.e1 hh.2.1
  obtain ⟨-, -, -, hTm⟩ := cur_final he.ok he.rep hp h3 (by omega) (Nat.lt_add_one c.t.mask)
  have hlt : 0 < (blkOf C.esz nc nm).2 := blk_pos
  have hne : blkOf C.esz nc nm ≠ blkOf C.esz c.ctrl c.t.mask := fun heq => by
    rw [← heq] at hap
    unfold Apart at hap
    omega
  -- the block's and the header's bytes are none the call writes
  have hold : ∀ a, InRange (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2 a → InRegions c.blk a :=
    fun a h => ⟨_, by rw [hbl]; exact List.mem_singleton_self _, h⟩
  have hbmap : ∀ {i}, i < (blkOf C.esz nc nm).2 → ¬σ'.own ((blkOf C.esz nc nm).1 + BitVec.ofNat 64 i) ∧
      ¬scratch d1 c.S ((blkOf C.esz nc nm).1 + BitVec.ofNat 64 i) ∧
      ¬InRange (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2
        ((blkOf C.esz nc nm).1 + BitVec.ofNat 64 i) ∧
      ¬(d1.dmem.get? ((blkOf C.esz nc nm).1 + BitVec.ofNat 64 i)).isNone := fun {i} hi =>
    ⟨(hh.2.2 i hi).2.1, fun h => (hh.2.2 i hi).2.2 (he.scratch_sub hd (scratch_ret h)),
      apart_not_mem hap hh.2.1 hWo.noWrap hi, fun h => by
        have := hh.1 i hi
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this⟩
  have hhdr : ∀ i < 32, d2.dmem.get? (c.hdr + BitVec.ofNat 64 i) = d1.dmem.get? (c.hdr + BitVec.ofNat 64 i) :=
    fun i hi => by
      obtain ⟨h1, h2, h3⟩ := clean_call he hrt.own hd he.hdr_clean hi
      refine hpost.2.2.2.1 _ fun h => ?_
      rcases h with h | h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 (hold _ h)
      · have := he.hdr_clean.kept hk hi
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  have hblk : ∀ a, InRange (blkOf C.esz nc nm).1 (blkOf C.esz nc nm).2 a → d2.dmem.get? a = d1.dmem.get? a :=
    fun a ha => by
      obtain ⟨i, hi, rfl⟩ := inRange_off ha
      obtain ⟨h1, h2, h3, h4⟩ := hbmap hi
      exact hpost.2.2.2.1 _ fun h => h.elim h1 fun h => h.elim h2 fun h => h.elim h3 h4
  have htab' := rawTab_same (d' := d2) he.ok htab (by rw [hTm]; exact hN) hhdr (by rw [hTm]; exact hblk)
  have hlive' : σ2.live = [blkOf C.esz nc nm] ++ c.σ.live.erase (blkOf C.esz c.ctrl c.t.mask) := by
    rw [hlive, hrt.live]
    exact List.erase_cons_tail (by simpa using hne)
  refine fin_new he hp h3 hcap ⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2.1⟩, fun a ha => ?_,
    ⟨hpost.2.2.2.2.2.2.1.trans hrt.threads.1, hpost.2.2.2.2.2.2.2.trans hrt.threads.2⟩, hlive', fun b hb => ?_⟩
    htab' (by rw [hlive', hbl]; exact List.Perm.refl _)
  · rcases hpost.2.2.2.2.1 a ha with h | h | h
    · exact hrt.own a h
    · exact unm_rel hk h
    · exact .inr (hold a h)
  · rw [List.mem_singleton] at hb
    subst hb
    refine ⟨fun i hi => hpost.1.2 _ (fun h => h.elim (hbmap hi).1 (hbmap hi).2.2.1) (hh.1 i hi), hh.2.1, fun i hi => ⟨(hh.2.2 i hi).1, fun h => ?_, (hh.2.2 i hi).2.2⟩⟩
    obtain ⟨h1, -, h3, h4⟩ := hbmap hi
    rcases hpost.2.2.2.2.1 _ h with h | h | h
    · exact h1 h
    · exact h4 h
    · exact h3 h

variable (hE : c.E.Ok) (hp : Placed code k) (W : Walks C code jt) (he : Entry c)
include hE hp W he

/-- **After `free`** (links' 150): the return. -/
theorem step150 (hA : AtC k c 11 g st) : Goal k c 11 g st := by
  obtain ⟨hheap, hdf, hhk, σ', L, bl, ctrl', t', hF⟩ := (show P150 c g st.data from hA.p.1)
  obtain ⟨S0, hw, hok⟩ := W.w150
  refine walkC hE hp he hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hww : writesWithin S0 [] = true := by
    have h := hok
    simp only [exitOk, Bool.and_eq_true] at h
    exact h.2
  have hs := hm.sameOutside_within hA.wf hww
  have hd : st'.data.dmem = st.data.dmem := by
    have hS : S0.mem = [] := by
      cases h : S0.mem with
      | nil => rfl
      | cons w l => simp [writesWithin, h] at hww
    exact hm.dmem_eq_ro hA.wf hS
  refine finish he ⟨[], rfl⟩ hA hm hpc hok (fun q hq => ?_) (fun a h => (hheap a h).imp_right .inl)
    (hm.df.trans hdf) (fun p hp' hn => by rw [hd]; exact hhk p hp' hn) (hF.congr hd)
  simp only [node, Copy.c150, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> simp

/-- **The copy done** (links' 131): the header's words, then `free` of the old block if there is one. -/
theorem step131 (hfree : ∀ σ n, FreeFn c.E c.rt c.S σ n) (hA : AtC k c 10 g st) : Goal k c 10 g st := by
  have hP : Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) st.data (c.t.mask + 1) := hA.p.1
  obtain ⟨σ', hrt⟩ := hP.newt.rt
  have hN := hP.newt.blkN he
  have hWn := hP.newt.win he
  obtain ⟨hrep, hit, hgr, hTm⟩ := cur_final he.ok he.rep hP.newt.pow2 hP.newt.m3
    (by have := hP.newt.cap; omega) (Nat.lt_add_one c.t.mask)
  have hcap := hP.newt.cap
  have h17 : g 17 = c.base := hA.fixed.base_eq
  have hhne : ∀ i < 32, ¬heapN C g (c.hdr + BitVec.ofNat 64 i) := fun i hi =>
    apart_not_mem (hWn.apart (c.hdr, 32) (by simp [baseRegs])).symm he.hdr_noWrap hWn.noWrap hi
  -- the header after the leaf's writes
  have key : ∀ {S : SState} {st' : MachineState} {lim : List (Nat × Nat × Nat)},
      Match ((node C 10).envAt k g st.data) S st'.data → writesWithin S lim = true →
      (∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 112) ∨ (q.1 = 1 ∧ q.2.2 ≤ 24)) → hdrOk S = true →
      Wr c (InRange c.hdr 32) st.data st'.data ∧
        RtNow c σ' c.σ.live [blkOf C.esz (g 24) (g 25).toNat] st'.data ∧
        RawTableAt C.esz C.enc st'.data.dmem c.hdr (g 24) (cur c.t (g 25).toNat (c.t.mask + 1)) := by
    intro S st' lim hm hww hl hh
    have hw := wr_hdr he cut131 hA hm hww fun q hq => (hl q hq).imp_right fun h => ⟨h.1, by omega⟩
    simp only [hdrOk, Bool.and_eq_true] at hh
    have ht := TabAt.same (d' := st'.data) he.ok hP.tab (by rw [hTm]; exact hN) fun a ha => by
      rw [hTm] at ha
      refine hw.win he.frame_clean.1 hWn ha fun h => ?_
      obtain ⟨i, hi, rfl⟩ := inRange_off h
      exact hhne i hi ha
    have h0 := leaf_word he cut131 hA hm (o := 0) (by decide) hh.1.1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    refine ⟨hw, hrt.keep hw.same hw.kept fun a ha => ?_, h0, ?_, ?_, ?_, hP.newt.al, ht.1, ht.2⟩
    · rcases ha with h | h
      · obtain ⟨i, hi, rfl⟩ := inRange_off h
        exact he.safe_frame hrt.own hi
      · obtain ⟨i, hi, rfl⟩ := inRange_off h
        exact he.safe_hdr hrt.own hi
    · rw [hTm]
      exact leaf_word he cut131 hA hm (o := 8) (by decide) hh.1.2
    · have := leaf_word he cut131 hA hm (o := 16) (by decide) hh.2
      rw [hgr, ← hP.base.items, ← hP.cap]
      rwa [show (Sym.bin .sub .W64 (v 26) (v 23)).eval ((node C 10).envAt k g st.data) = g 26 - g 23 from sub64,
        toNat_sub_le (by rw [hP.cap, hP.base.items]; omega)] at this
    · rw [hit]
      refine word_same (o := 24) (d := c.m0) he.tab.items fun i hi => ?_
      rw [hdr_keep he cut131 hA hm hww (by omega) fun q hq => (hl q hq).imp_right fun h => ⟨h.1, .inr (by omega)⟩]
      exact hdr_same he cut131 hA hhne (by omega)
  obtain ⟨S0, S1, S2, hw, hok1, hok2⟩ := W.w131
  simp only [Bool.and_eq_true] at hok1 hok2
  refine walkC hE hp he hA hw ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the old table was the empty one
    have h22 : (g 22).toNat = 0 := of_decide_eq_true (tst64.symm.trans hc.1)
    rw [hP.base.mask] at h22
    have hww : writesWithin S0 [(1, (0, 24))] = true := by
      have h := hok1.1
      simp only [exitOk, Bool.and_eq_true] at h
      exact h.2
    obtain ⟨hwr, hrt', htab⟩ := key hm hww (by simp) hok1.2
    refine finish he ⟨[], rfl⟩ hA hm hpc hok1.1 (fun q hq => ?_)
      (fun a h => (hP.newt.heapish h).imp_right .inl) (hwr.df.trans hP.base.df) (hP.base.hole.trans hwr.hole)
      (fin_new he hP.newt.pow2 hP.newt.m3 hcap hrt' htab ?_)
    · simp only [node, Copy.c131, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp
    · rw [hrt'.live, show c.blk = [] by simp [Ctx.blk, block, h22]]
      exact List.Perm.refl _
  · -- the old block does not end at the top of memory
    exfalso
    have h22 : ¬(g 22).toNat = 0 := of_decide_eq_false (tst64.symm.trans hc.2.1)
    rw [hP.base.mask] at h22
    have hNo := old_blkN he h22
    have hle := hNo.le
    have hfst := hNo.fst
    have hlm := (he.liveApart.2.2 _ (he.live (blkOf C.esz c.ctrl c.t.mask) (by
      rw [blk_eq he h22]; exact List.mem_singleton_self _)).1).2.2.2.2.2
    rw [hfst] at hlm
    simp only [blkOf] at hlm
    have h1 : low .W64 (BinOp.apply .add .W64 (C.offS.eval ((node C 10).envAt k g st.data)) (g 22)) =
        low .W64 (BitVec.ofNat 64 18446744073709551599) := eq_of_beq hc.1
    rw [low_W64, low_W64, add64, he.ok.offS] at h1
    have h2 := congrArg BitVec.toNat h1
    rw [show ((node C 10).envAt k g st.data).vars 22 = g 22 from rfl, hP.base.mask, BitVec.toNat_add,
      toNat_lt64 (by omega), hP.base.mask, Nat.mod_eq_of_lt (by omega), toNat_lt64 (by decide)] at h2
    omega
  · -- `free`
    have h22 : ¬(g 22).toNat = 0 := of_decide_eq_false (tst64.symm.trans hc.2.1)
    rw [hP.base.mask] at h22
    have hbl := blk_eq he h22
    have hblm : blkOf C.esz c.ctrl c.t.mask ∈ c.blk := by rw [hbl]; exact List.mem_singleton_self _
    have hww : writesWithin S2 [(0, (0, 8)), (1, (0, 24))] = true := by
      have h := hok2.2
      simp only [callOk2, Bool.and_eq_true] at h
      exact h.1.1.1.1.2
    obtain ⟨hwr, hrt1, htab⟩ := key hm hww (by simp) hok2.1.2
    have hrsp := rsp_call ⟨[], rfl⟩ h17 hm hok2.1.1.1
    have hk1 : KeptRel c.rel c.m0.dmem st1.data.dmem := hA.kept.trans hwr.kept
    have hrdi : reg st1.data .rdi = (blkOf C.esz c.ctrl c.t.mask).1 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (of_decide_eq_true hok2.1.1.2)]
      show BinOp.apply .sub .W64 (g 21) (C.offS.eval ((node C 10).envAt k g st.data)) = _
      rw [sub64, he.ok.offS, show ((node C 10).envAt k g st.data).vars 22 = g 22 from rfl, hP.base.mask, hP.base.ctrl]
      rfl
    have hWo := win_oldBlk he ⟨_, _, hrt1⟩ h22
    have hlm := he.liveApart.2.2 _ (he.live _ hblm).1
    have hmem : blkOf C.esz c.ctrl c.t.mask ∈ σ'.live := by
      rw [hrt1.live]; exact List.mem_append_right _ (he.live _ hblm).1
    refine Eventually.monoR (At2.callR (B := node C 11) (H' := heap c 11) (P' := factW c 11) hA hm hpc
      (hfree σ' (blkOf C.esz c.ctrl c.t.mask).2).spec
      ⟨⟨he.rtPre_call hrt1 hrsp hk1, by rw [hrdi]; exact hmem, fun i hi hs => he.stk_rel (he.scratch_sub hrsp hs)
        (.inr ⟨_, hblm, by rw [hrdi]; exact inRange_add _ hi⟩), (by call_rule hwr.df.trans hP.base.df), fun q hq =>
        he.thaw _ (same_leaf he hA hm hww (by simp [BaseLim])) q (.inr (.inr (.inl (.inr ⟨_, hblm, by rwa [hrdi] at hq⟩))))⟩, he.onStk hrsp⟩ rfl (σ := []) (res := []) (resM := []) (p := 5)
      (lim := [(0, (0, 8)), (1, (0, 24))]) (clim := []) (cp := [])
      (Rc := fun a => σ'.own a ∨ scratch st1.data c.S a ∨
        InRange (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2 a ∨ (st1.data.dmem.get? a).isNone)
      hok2.2 ?_) fun st2 h2 => .inr ⟨11, _, h2, show 1 < 2 by decide⟩
    intro st2 ⟨⟨σ2, hcase, hhk⟩, hdf2⟩
    rw [hrdi] at hcase
    obtain ⟨hpost, hlive⟩ : RtPostFree c.rt c.S σ' σ2
        (InRange (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2) st1.data st2.data ∧
        σ2.live = σ'.live.erase (blkOf C.esz c.ctrl c.t.mask) := by
      rcases hcase with ⟨hz, -⟩ | ⟨-, h1, h2⟩
      · exact absurd hz hlm.2.2.1
      · exact ⟨h1, h2⟩
    have hin : ∀ a, InRange (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2 a → InRegions c.blk a :=
      fun a h => ⟨_, hblm, h⟩
    refine ⟨CallEff.of_rt_free hpost hk1 (fun a ha => ?_) (fun _ => rel_out) (fun a ha => .inl (he.scratch_out hrsp ha))
      (fun a ha => .inl (.inr (hin a ha))) (fun r b n hr i hi => hwr.kept _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi h => ?_), (fun q hq => by cases hq), fresh2_none (Nat.le_refl 5), (fun q hq => by cases hq),
      (fun q hq => by cases hq), fun a ha => ?_, ?_⟩
    · rcases hrt1.own a ha with (h | h) | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
    · obtain ⟨h1, h2, h3⟩ := clean_call he hrt1.own hrsp (base_call he cut131 hA hr) hi
      exact h.elim h1 fun h => h.elim h2 fun h => h3 (hin _ h)
    · rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
      · refine .inl ?_
        have hq' : q = (0, 0, 112) ∨ q = (0, 0, 8) ∨ q = (1, 0, 24) := by
          simpa [node, Copy.c131] using hq
        rcases hq' with rfl | rfl | rfl
        · exact ⟨(0, 0, 112), List.mem_cons_self, b, sz, hb, h1, h2⟩
        · exact ⟨(0, 0, 112), List.mem_cons_self, b, sz, hb, h1, by simp only at h2 ⊢; omega⟩
        · exact ⟨(1, 0, 32), List.mem_cons_of_mem _ List.mem_cons_self, b, sz, hb, h1, by simp only at h2 ⊢; omega⟩
      · exact .inr (.inl h)
    · refine ⟨⟨fun a h => hP.newt.heapish h, hdf2, (hP.base.hole.trans hwr.hole).trans hhk, σ2, _, _, _, _,
        fin_free he h22 hP.newt.pow2 hP.newt.m3 hcap hrt1 hrsp hk1 htab hpost hlive⟩, accW_nil rfl⟩

end

end ProverX64V3Clmul.Hash
