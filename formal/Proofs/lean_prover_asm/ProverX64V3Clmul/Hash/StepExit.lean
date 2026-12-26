module

public import ProverX64V3Clmul.Hash.StepProbe
public import ProverAsm.Runtime.Hole
public import Elf.X64.Sym.Cfg.Rt

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the end

- `Leave`'s writes to the header: `wr_hdr`, `leaf_word`; a header's word the walks left alone, as at
  the entry: `hdr_same`, `hdr_keep`.
- `finish`: a return at the table's end state (`Fin`) meets the contract (`Q`).
- `fin_new`: the end state of the resize. `free_step`: `free` of the old block.
- The steps from links' 131 (the header's words, then `free`) and 150 (after `free`).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

/-! ## Memory -/

section
variable [Kraken.Labels] {C : Copy} {c : Ctx C} {d d' : MachineData}

/-- **A table in memory that is the same in its block.** -/
theorem TabAt.same (ok : C.Ok) {ctrl : BitVec 64} {t : Tab C} (h : TabAt d.dmem ctrl t) (hN : BlkN C.esz ctrl t.mask)
    (hs : ∀ a, InRange (blkOf C.esz ctrl t.mask).1 (blkOf C.esz ctrl t.mask).2 a → d'.dmem.get? a = d.dmem.get? a) :
    TabAt d'.dmem ctrl t :=
  ⟨fun j hj => (hs _ (hN.in_ctrl (by omega))).trans (h.1 j hj), fun i hi hf k hk =>
    (hs _ (hN.in_bk hi (by rw [← ok.len]; exact hk))).trans (h.2 i hi hf k hk)⟩

/-- The bytes of a word are the same: so is the word. -/
theorem word_same {a : BitVec 64} {v : Nat} {o : Nat} (h : WordAt d.dmem (a + BitVec.ofNat 64 o) 8 v)
    (hs : ∀ i < 8, d'.dmem.get? (a + BitVec.ofNat 64 (o + i)) = d.dmem.get? (a + BitVec.ofNat 64 (o + i))) :
    WordAt d'.dmem (a + BitVec.ofNat 64 o) 8 v :=
  h.of_agree fun i hi => by rw [addr_add]; exact hs i hi

theorem blk_pos {E m : Nat} {a : BitVec 64} : 0 < (blkOf E a m).2 := by
  unfold blkOf; simp only; omega

/-- The frame's bytes are on the callee's side of the call's stack. -/
theorem frame_scr (he : Entry c) {a : BitVec 64} (h : InRange c.base 112 a) : scratch c.m0 c.n a := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
  have hn : c.n = c.S + 112 := rfl
  have hF : frameSize = 112 := rfl
  have hL : rspOf c.m0 - BitVec.ofNat 64 c.n = c.low := rfl
  unfold scratch
  rw [inRange_iff (by omega)] at h
  rw [hL, inRange_iff (by omega)]
  omega

theorem low_scr (he : Entry c) {a : BitVec 64} (h : InRange c.low c.S a) : scratch c.m0 c.n a := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
  have hn : c.n = c.S + 112 := rfl
  have hF : frameSize = 112 := rfl
  have hL : rspOf c.m0 - BitVec.ofNat 64 c.n = c.low := rfl
  unfold scratch
  rw [inRange_iff (by omega)] at h
  rw [hL, inRange_iff (by omega)]
  omega

/-- A block handed out from the entry, the header and the stack are pairwise apart. -/
theorem disj_new (he : Entry c) {σ' : RtState} {b : BitVec 64} {n : Nat}
    (h : Handed c.n c.σ σ' (fun _ ↦ False) c.m0 d b n) (hn : 0 < n) :
    Disjoint ((c.hdr, 32) :: stackRegion c.m0 c.n :: [(b, n)]) := by
  have hW := win_new he h hn
  refine ⟨fun x hx => ?_, List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons (fun y hy => ?_)
    (List.pairwise_singleton _ _))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact he.hdr_noWrap
    · exact he.stack_noWrap
    · exact hW.noWrap
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact he.hdr_stack
    · exact (hW.apart (c.hdr, 32) (by simp [baseRegs])).symm
  · rw [List.mem_singleton] at hy
    subst hy
    exact apart_of_bytes (b := c.low) (n := c.n + 8) (by omega) hn fun i hi => (h.2.2 i hi).2.2

/-- **The resize's end state**: the new table at the header, holding every entry. -/
theorem fin_new (he : Entry c) {σ' : RtState} {L : List Region} {nc : BitVec 64} {nm : Nat}
    (hp : ∃ b, nm + 1 = 2 ^ b) (h3 : 3 ≤ nm) (hcap : c.t.items + 1 ≤ capOf nm)
    (hrt : RtNow c σ' L [blkOf C.esz nc nm] d)
    (htab : RawTableAt C.esz C.enc d.dmem c.hdr nc (cur c.t nm (c.t.mask + 1)))
    (hlive : σ'.live.Perm (blkOf C.esz nc nm :: c.blk.foldl List.erase c.σ.live)) :
    Fin c σ' L [blkOf C.esz nc nm] nc (cur c.t nm (c.t.mask + 1)) d := by
  obtain ⟨hrep, hit, hgr, hm⟩ := cur_final he.ok he.rep hp h3 (by omega) (Nat.lt_add_one c.t.mask)
  have hb : block C.esz nc (cur c.t nm (c.t.mask + 1)).mask = [blkOf C.esz nc nm] := by
    rw [hm]; exact block_ne he.ok.e16 (by omega)
  have hr : regions C.esz nc (cur c.t nm (c.t.mask + 1)).mask = [blkOf C.esz nc nm] := by
    rw [regions_ne (by omega), hb]
  have hh := hrt.handed _ (List.mem_singleton_self _)
  refine ⟨hrt, by rw [hb]; exact hlive, htab, hrep, by omega, .inr fun b hb' => ?_, ?_, fun b hb' => ?_⟩
  · rw [hb, List.mem_singleton] at hb'
    subst hb'
    exact ⟨hh.1, hh.2.1, fun i hi => ⟨(hh.2.2 i hi).1.imp_right (Or.imp_right False.elim), (hh.2.2 i hi).2⟩⟩
  · rw [hr]
    exact disj_new he hh (blk_pos (a := nc))
  · rw [hb, List.mem_singleton] at hb'
    subst hb'
    exact ⟨by rw [hrt.live]; exact List.mem_cons_self, hh.1, hh.2.1⟩

end

end

public section

variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- Ranges of the frame and of the header. -/
@[expose] def BaseLim (lim : List (Nat × Nat × Nat)) : Prop :=
  ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 112) ∨ (q.1 = 1 ∧ q.2.2 ≤ 32)

section
variable {A : Cut2} {ws : List (Nat × Nat)} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P : (Nat → BitVec 64) → MachineData → Prop} {S : SState} {lim : List (Nat × Nat × Nat)}

/-- A cut over the base regions: its frame and header. -/
theorem base_reg (_ : C.Ok) (hrs : ∃ ws, A.rs = base5 ++ ws) (h17 : g 17 = c.base) (h5 : g 5 = c.hdr) (d : MachineData) :
    (A.envAt k g d).regions[0]? = some (c.base, 120) ∧ (A.envAt k g d).regions[1]? = some (c.hdr, 32) := by
  obtain ⟨ws, hrs⟩ := hrs
  constructor
  · show (A.regions g)[0]? = _
    rw [Cut.regions_get, hrs, ← h17]; rfl
  · show (A.regions g)[1]? = _
    rw [Cut.regions_get, hrs, ← h5]; rfl

/-- Ranges of the frame and the header, as bytes. -/
theorem inLim_base (he : Entry c) (hrs : ∃ ws, A.rs = base5 ++ ws) (h17 : g 17 = c.base) (h5 : g 5 = c.hdr)
    {d : MachineData} (hl : BaseLim lim) {a : BitVec 64} (h : InLim (A.envAt k g d) lim a) :
    InRange c.base 112 a ∨ InRange c.hdr 32 a := by
  obtain ⟨h0, h1⟩ := base_reg (k := k) he.ok hrs h17 h5 d
  obtain ⟨q, hq, b, sz, hb, ha, ha'⟩ := h
  have hf := he.frame_clean.1
  have hh := he.hdr_noWrap
  unfold NoWrap at hf
  rcases hl q hq with ⟨hq0, hq2⟩ | ⟨hq0, hq2⟩
  · rw [hq0, h0] at hb
    cases hb
    exact .inl ((inRange_iff (by omega)).2 (by omega))
  · rw [hq0, h1] at hb
    cases hb
    exact .inr ((inRange_iff (by omega)).2 (by omega))

/-- **A leaf writing the frame and the header.** -/
theorem wr_hdr (he : Entry c) (cA : CutOk C A ws) (hA : At2 k c.m0 frameSize (Out c) H A P g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hw : writesWithin S lim = true) (hl : BaseLim lim) :
    Wr c (InRange c.hdr 32) st.data st'.data := by
  obtain ⟨h17, h5, -⟩ := base_ghosts he.ok cA hA
  refine ⟨fun a ha => hm.sameOutside_within hA.wf hw a fun h => ha ?_, hm.kept_ro hA.wf, hm.df, leaf_hole hA hm⟩
  refine (inLim_base he ⟨ws, cA.rs⟩ h17 h5 hl h).imp_left fun h => ?_
  unfold InRange at h ⊢
  omega

/-- **A header's byte a leaf leaves alone.** -/
theorem hdr_keep (he : Entry c) (cA : CutOk C A ws) (hA : At2 k c.m0 frameSize (Out c) H A P g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hw : writesWithin S lim = true) {i : Nat} (hi : i < 32)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 112) ∨ (q.1 = 1 ∧ (i < q.2.1 ∨ q.2.2 ≤ i))) :
    st'.data.dmem.get? (c.hdr + BitVec.ofNat 64 i) = st.data.dmem.get? (c.hdr + BitVec.ofNat 64 i) := by
  obtain ⟨h17, h5, -⟩ := base_ghosts he.ok cA hA
  obtain ⟨h0, h1⟩ := base_reg (k := k) (A := A) he.ok ⟨ws, cA.rs⟩ h17 h5 st.data
  refine hm.sameOutside_within hA.wf hw _ fun ⟨q, hq, b, sz, hb, ha, ha'⟩ => ?_
  have hh := he.hdr_noWrap
  have hap := he.frame_hdr
  have hx : (c.hdr + BitVec.ofNat 64 i).toNat = c.hdr.toNat + i := toNat_add_ofNat _ _ (by omega)
  unfold Apart at hap
  rcases hl q hq with ⟨hq0, hq2⟩ | ⟨hq0, hq2⟩
  · rw [hq0, h0] at hb
    cases hb
    omega
  · rw [hq0, h1] at hb
    cases hb
    omega

/-- **A header's byte the cuts so far left alone** is the entry's. -/
theorem hdr_same (he : Entry c) (cA : CutOk C A ws) (hA : At2 k c.m0 frameSize (Out c) H A P g st)
    (hH : ∀ i < 32, ¬H g (c.hdr + BitVec.ofNat 64 i)) {i : Nat} (hi : i < 32) :
    st.data.dmem.get? (c.hdr + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.hdr + BitVec.ofNat 64 i) := by
  obtain ⟨h17, h5, -⟩ := base_ghosts he.ok cA hA
  obtain ⟨h0, -⟩ := base_reg (k := k) (A := A) he.ok ⟨ws, cA.rs⟩ h17 h5 st.data
  refine hA.frame _ fun h => ?_
  rcases h with ⟨q, hq, b, sz, hb, ha, ha'⟩ | h | h | h
  · have hh := he.hdr_noWrap
    have hap := he.frame_hdr
    have hx : (c.hdr + BitVec.ofNat 64 i).toNat = c.hdr.toNat + i := toNat_add_ofNat _ _ (by omega)
    unfold Apart at hap
    rw [cA.dirty, List.mem_singleton] at hq
    subst hq
    rw [h0] at hb
    cases hb
    simp only at ha ha'
    omega
  · exact hH i hi h
  · exact he.hdr_clean.2.2 i hi h
  · have := he.hdr_clean.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **A header's word a leaf writes.** -/
theorem leaf_word (he : Entry c) (cA : CutOk C A ws) (hA : At2 k c.m0 frameSize (Out c) H A P g st)
    (hm : Match (A.envAt k g st.data) S st'.data) {o : Nat} (ho : o + 8 ≤ 32) {x : Sym} (hw : w8Ok S o x = true) :
    WordAt st'.data.dmem (c.hdr + BitVec.ofNat 64 o) 8 (x.eval (A.envAt k g st.data)).toNat := by
  obtain ⟨h17, h5, -⟩ := base_ghosts he.ok cA hA
  obtain ⟨-, h1⟩ := base_reg (k := k) (A := A) he.ok ⟨ws, cA.rs⟩ h17 h5 st.data
  refine ProverAsm.Runtime.wordAt_of_digits (x.eval (A.envAt k g st.data)).isLt fun i hi => ?_
  have := of_decide_eq_true (List.all_eq_true.mp hw i (List.mem_range.mpr hi))
  rw [addr_add, leaf_byte hm h1 (by omega) this]
  unfold byteOf
  rw [Nat.pow_mul]

end

/-- **A return at the end state meets the contract.** -/
theorem finish (he : Entry c) {j : Nat} {A : Cut2} (hrs : ∃ ws, A.rs = base5 ++ ws)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g0 : Nat → BitVec 64}
    {st0 : MachineState} (hA : At2 k c.m0 frameSize (Out c) H A P g st)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((v 16).eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk frameSize A.toCut S (v 16) lim = true) (hl : BaseLim (A.dirty ++ lim))
    (hH : ∀ a, H g a → c.σ.own a ∨ Unm c.m0 a ∨ InRegions c.blk a) (hdf : st'.data.df = false)
    (hhk : HoleKept c.m0 st'.data) {σ' : RtState} {L bl : List Region} {ctrl' : BitVec 64} {t' : Tab C}
    (hF : Fin c σ' L bl ctrl' t' st'.data) : End k c j g0 st0 st' := by
  have h17 : g 17 = c.base := hA.fixed.base_eq
  have h5 : g 5 = c.hdr := hA.fixed.regs .rdi
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  refine .done _ (.inl (.inl ⟨h1, h2, ⟨hdf, σ', ctrl', t', ⟨h3, hF.rt.at'.1, hF.rt.at'.2.1, h4.mono fun a ha => ?_,
    fun a ha => ?_, hF.rt.at'.2.2, hF.rt.threads⟩, fun a ha => ?_, hF.tab.toBy, hF.rep, hF.grow, hF.blk, hF.live, hF.moved,
    fun p ⟨r, hr, hin⟩ => ?_, hF.disj⟩, hhk⟩))
  · rcases ha with ha | ha | ha | ha
    · rcases inLim_base he hrs h17 h5 hl ha with h | h
      · exact .inr (.inl (frame_scr he h))
      · exact .inr (.inr (.inl (.inl h)))
    · rcases hH a ha with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl (.inr h)))
    · rcases ha with h | h | h
      · exact .inl h
      · exact .inr (.inl (low_scr he h))
      · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inr (.inr ha))
  · rcases hF.rt.own a ha with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · rcases hF.rt.own a ha with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := inRange_off hin
    exact not_own_clean hF.rt.own he.hdr_clean hi

end

end ProverX64V3Clmul.Hash
