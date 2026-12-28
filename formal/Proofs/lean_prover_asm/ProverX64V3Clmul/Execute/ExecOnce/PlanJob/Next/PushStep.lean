module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.FoundStep

/-!
# `next` (x86-64): the push and the insert slot

- `s_push` (`16`): the new name pushed with no pops.
- `slot_more`, `slot_found`: the insert's probe on the table; `fs_none`, `fs_some`: a group's first special byte from its mask.
- `s_slot0` (`17`), `s_slotNext` (`18`): the groups with no special byte. `s_slotHit` (`19`), `s_fixup` (`20`), `s_fixByte` (`21`): the
  insert slot.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable h2 ctrlEmpty bucketAt)
open ProverX64V3Clmul.Pool.Fixups (byteV ctz_spec)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

/-! ## The insert's probe -/

section
variable {t : RawTable String Nat} {tm : String → Option Nat} {h : Nat}

theorem strFoldHash_lt (s : String) : strFoldHash s < 2 ^ 64 := foldStep_lt _ _

/-- **A group with no special byte is not the insert's last.** -/
theorem slot_more {n : Nat} (hr : t.Rep strFoldHash tm) (hd : NoDeleted t)
    (hE : ∀ n' < n + 1, t.firstSpecial (t.probeAt h n') = none) : n + 1 < t.mask + 1 := by
  obtain ⟨m, hm, j, hj, he⟩ := exists_empty hr hd h
  refine Classical.byContradiction fun hn ↦ ?_
  have := HashTable.RawTable.firstSpecial_none (hE m (by omega)) j hj
  rw [he] at this
  exact absurd this (by decide)

/-- **The insert's probe ends** at the first group with a special byte. -/
theorem slot_found {n j : Nat} (hj : t.firstSpecial (t.probeAt h n) = some j) (hE : ∀ n' < n, t.firstSpecial (t.probeAt h n') = none) :
    ∀ fuel s, s ≤ n → n < s + fuel → t.slotFrom fuel (t.probeAt h s) (16 * s) = some ((t.probeAt h n + j) &&& t.mask)
  | 0, s, h1, h2 => absurd h2 (by omega)
  | fuel + 1, s, h1, h2 => by
    unfold RawTable.slotFrom
    rcases Nat.lt_or_ge s n with hlt | hge
    · rw [hE s hlt]
      have := slot_found hj hE fuel (s + 1) hlt (by omega)
      rw [show 16 * (s + 1) = 16 * s + 16 by omega] at this
      exact this
    · obtain rfl : s = n := by omega
      rw [hj]

/-- A group's mask of special bytes. -/
@[expose] def SpecM (t : RawTable String Nat) (pos R : Nat) : Prop :=
  R < 2 ^ 16 ∧ ∀ q, R.testBit q = (decide (q < 16) && decide (0x80 ≤ (t.ctrl (pos + q)).toNat))

theorem fs_none {pos : Nat} (hb : SpecM t pos 0) : t.firstSpecial pos = none := by
  unfold RawTable.firstSpecial
  refine ProverX64V3Clmul.Pool.Fixups.find?_range_none fun j hj ↦ ?_
  have := hb.2 j
  rw [Nat.zero_testBit] at this
  simpa [hj] using this.symm

theorem fs_some {pos R : Nat} (hb : SpecM t pos R) (h0 : R ≠ 0) : t.firstSpecial pos = some (lowB R) ∧ lowB R < 16 := by
  obtain ⟨h1, h2', h3⟩ := ctz_spec hb.1 h0
  refine ⟨?_, h3⟩
  have h3 : lowB R < 16 := h3
  change R.testBit (lowB R) = true at h1
  unfold RawTable.firstSpecial
  refine ProverX64V3Clmul.Pool.Fixups.find?_range_of_first 16 _ h3 ?_ fun j hj ↦ ?_
  · rw [hb.2] at h1
    simpa [h3] using h1
  · have := h2' j hj
    rw [hb.2] at this
    have hj16 : j < 16 := Nat.lt_trans hj h3
    simpa [hj16] using this

/-- **The fix-up**: a full bucket is only found in a table of fewer than 16 buckets, whose first group has a special byte. -/
theorem fix_some (hr : t.Rep strFoldHash tm) {i : Nat} (hs : t.slotFrom (t.mask + 1) (h &&& t.mask) 0 = some i) (hf : t.Full i) :
    ∃ j, t.firstSpecial 0 = some j := by
  obtain ⟨n, -, hn, j, hj, rfl, -⟩ := HashTable.RawTable.slotFrom_spec t h _ 0 _ hs
  obtain ⟨hj16, hsp⟩ := HashTable.RawTable.firstSpecial_some hj
  by_cases h16 : 16 ≤ t.mask + 1
  · rw [hr.shape.ctrl_group h16 (t.probeAt_le h n) hj16] at hsp
    unfold RawTable.Full at hf
    omega
  · obtain ⟨j', -, h'⟩ := HashTable.RawTable.firstSpecial_isSome (t := t) (pos := 0) (j := t.mask + 1) (by omega)
      (by rw [Nat.zero_add, hr.shape.ctrl_pad (by omega)]; decide)
    exact ⟨j', h'⟩

end

/-! ## Values -/

section
variable [Kraken.Labels] {E : Env}

/-- A control byte's sign. -/
theorem full_eval {x : UInt8} (h : E.load 7 0 1 = BitVec.ofNat 64 x.toNat) : fullS.eval E = decide (x.toNat < 0x80) ∧
    byteT.eval E = BitVec.ofNat 64 x.toNat := by
  have hb : byteT.eval E = BitVec.ofNat 64 x.toNat := zext_eval h (UInt8.toNat_lt _)
  refine ⟨?_, hb⟩
  have key : ∀ n < 256, (!(BitVec.msb (low .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n))))) = decide (n < 0x80) := by
    decide +kernel
  rw [← key _ (UInt8.toNat_lt x), ← hb]
  rfl

end

section
variable {g g' : Nat → BitVec 64} {d d' : MachineData}

theorem μ_push : μ 17 g' d' < μ 16 g d := by unfold μ; simp only [T]; omega

theorem μ_slot0n : μ 18 g' d' < μ 17 g d := by unfold μ; simp only [T]; omega

theorem μ_slotNext (h : (g' 51).toNat / 16 = (g 51).toNat / 16 + 1) : μ 18 g' d' < μ 18 g d := by
  have := (g' 51).isLt
  unfold μ; simp only [T]; omega

theorem μ_slotHit : μ 19 g' d' < μ 18 g d ∧ μ 19 g' d' < μ 17 g d ∧ μ 20 g' d' < μ 19 g d ∧ μ 22 g' d' < μ 19 g d := by
  unfold μ; simp only [T]; omega

theorem μ_fix : μ 21 g' d' < μ 20 g d ∧ μ 22 g' d' < μ 21 g d ∧ μ 23 g' d' < μ 22 g d ∧ μ 12 g' d' < μ 23 g d := by
  unfold μ; simp only [T]; omega

end

section
variable [Host] {c : NC} {k : Nat} {rt : Runtime} {cur : List Region} {g : Nat → BitVec 64} {st st' : MachineState} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {s : String}

/-- **The push** (`16`). -/
theorem s_push (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 16) (fact c cur 16) g st) : Goal rt k c cur 16 g st := by
  replace hA : c.x.At k cur push (fact c cur 16) g st := hA
  obtain ⟨s, hn, ctrl, t, hI, hlt, h49⟩ := hA.at2.p
  have hst := hI.st
  obtain ⟨i0, j0, x0, hh, hnm⟩ := hI.hint
  have hcl := hst.capLt
  have hlen : c.names.length < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) he.fits
  generalize hv : c.names.length = v at *
  refine hA.walk hp wPush ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.at2.wf
  have h7 : (push.envAt k g st.data).regions[7]? = some (g 63, 24) := regions_tail (B := push) (more := [(63, 24)]) rfl g (Nat.le_refl 7)
  have h5 := base_at (B := push) (more := [(63, 24)]) rfl hI.base.bg k st.data (r := 5) (by decide) rfl
  have b5 := Env.base_eq h5
  have e63 : g 63 = hn.ptr + BitVec.ofNat 64 (24 * v) := by
    have h1 := alias_of hA (x := nameAt (.var 49)) (o := 0) (by decide)
    rw [Env.base_eq h7, name_eval (E := push.envAt k g st.data) (i := .var 49) (I := v) (load_wordAt' (by rw [b5]; exact hst.vec.1.2.1))
      h49] at h1
    exact (h1.trans (BitVec.add_zero _)).symm
  have hnw7 := hA.at2.wf.noWrap 7 _ _ h7
  -- what the leaf wrote
  have hw : ∀ q, ¬ InRange (hn.ptr + BitVec.ofNat 64 (24 * v)) 24 q → ¬ InRange (c.a.names + BitVec.ofNat 64 16) 8 q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hq' ↦
    hm.sameOutside_within hA.at2.wf (lim := [(7, 0, 24), (5, 16, 24)]) (by rw [writesWithin, mem_push]; decide) q
      fun ⟨l, hl, b, sz, hb, h4, h5'⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · cases h7.symm.trans hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 63) (n := 24) h4 h5'
        exact hq (e63 ▸ inRange_base_add hi)
      · cases h5.symm.trans hb
        have hnw := (base_clean he 5 _ _ rfl).1.1
        unfold NoWrap at hnw
        have e : (c.a.names + BitVec.ofNat 64 16).toNat = c.a.names.toNat + 16 := toNat_add_ofNat _ _ (by omega)
        refine hq' ?_
        simp only at h4 h5'
        unfold InRange
        rw [BitVec.toNat_sub, e]
        omega
  have hel : ∀ q, InRange (hn.ptr + BitVec.ofNat 64 (24 * v)) 24 q → InWords (hn.block 24) q := fun q hq ↦
    hst.elem (i := v) (o := 0) hlt (by decide) hq
  have hnd : ∀ q, InRange (c.a.names + BitVec.ofNat 64 16) 8 q → InRange c.a.names 24 q := fun q hq ↦ inRange_sub hq (by decide) (by decide)
  obtain ⟨c1, c2, c3⟩ := hst.vec_change (d' := st'.data.dmem) he fun q _ hq hq' ↦ hw q (fun h ↦ hq (hel q h)) fun h ↦ hq' (hnd q h)
  have hN : ∀ q, c.N q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ c1 q (.inl (he.names q hq))
  have hoff : ∀ q, InRange c.a.names 24 q → ¬ InWords (hn.block 24) q := fun q hq ⟨b, hb, h'⟩ ↦
    (hst.held.own b (by rw [hst.eq]; exact List.mem_append_left _ hb)).2.2 q h' (.inr (.inl (he.wr (c.a.names, 24) (by simp [nextObjs]) q hq)))
  have hblk : ∀ i o n, i < v → o + n ≤ 24 → ∀ q, InRange (hn.ptr + BitVec.ofNat 64 (24 * i + o)) n q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun i o n hi ho q hq ↦ by
    refine hw q (fun h' ↦ ?_) fun h' ↦ hoff q (hnd q h') (hst.elem (by omega) ho hq)
    have := off_meet (N := 24 * hn.cap.toNat) hq h' (by omega) (by omega) (by omega)
    omega
  have hf : ∀ l < 8, findWrite 7 (16 + l) wPush.S0.mem = some (.lit 0, l) ∧ findWrite 7 (8 + l) wPush.S0.mem = some (.var 32, l) ∧
      findWrite 7 (0 + l) wPush.S0.mem = some (.var 31, l) ∧
      findWrite 5 (16 + l) wPush.S0.mem = some (.bin .add .W64 (.var 49) (.lit 1), l) := by rw [mem_push]; decide
  have w16 := word_write hm h7 (o := 16) (n := 8) (by decide) (fun l hl ↦ (hf l hl).1) (x := 0) rfl (by decide)
  have w8 := word_write hm h7 (o := 8) (n := 8) (by decide) (fun l hl ↦ (hf l hl).2.1) (x := s.utf8ByteSize)
    (by show (g 32).toNat = _; exact toNat_of_ofNat hnm.g32 hnm.lt) hnm.lt
  have w0 := word_write hm h7 (o := 0) (n := 8) (by decide) (fun l hl ↦ (hf l hl).2.2.1) (x := (g 31).toNat) rfl (g 31).isLt
  have wl := word_write hm h5 (o := 16) (n := 8) (by decide) (fun l hl ↦ (hf l hl).2.2.2) (x := v + 1) (by
    show (BinOp.apply .add .W64 (g 49) (BitVec.ofNat 64 1)).toNat = _
    rw [h49]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
    exact toNat_of_ofNat rfl (by omega)) (by omega)
  rw [e63] at w16 w8 w0
  rw [BitVec.add_zero] at w0
  have hR : ∀ q, c.R q → st'.data.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦ (c1 q (.inl hq)).trans (hst.reads q (.inl hq))
  have hvec : VecP c st'.data.dmem hn (c.names ++ [(s, 0)]) := by
    have hwd : ∀ {o x : Nat}, o + 8 ≤ 16 → WordAt st.data.dmem (c.a.names + BitVec.ofNat 64 o) 8 x →
        WordAt st'.data.dmem (c.a.names + BitVec.ofNat 64 o) 8 x := fun ho hw' ↦ word_agree hw' fun q hq ↦ by
      have h24 : InRange c.a.names 24 q := inRange_sub hq (by omega) (by decide)
      refine hw q (fun h' ↦ hoff q h24 (hel q h')) fun h' ↦ ?_
      have := off_meet (N := 24) hq h' (by omega) (by omega) (by decide)
      omega
    have hl' : (c.names ++ [(s, 0)]).length = v + 1 := by rw [List.length_append, List.length_singleton, hv]
    refine ⟨⟨?_, hwd (o := 8) (by decide) hst.vec.1.2.1, by rw [hl']; exact wl, by rw [hl']; exact hlt⟩, ?_, fun i hi ↦ ?_⟩
    · have := hwd (o := 0) (by decide) (by rw [BitVec.add_zero]; exact hst.vec.1.1)
      rwa [BitVec.add_zero] at this
    · have := hst.vec.2.1
      rw [hl']
      omega
    · rw [hl'] at hi
      by_cases hiv : i < v
      · rw [List.getElem_append_left (by omega)]
        obtain ⟨n1, n2⟩ := hst.vec.2.2 i (by omega)
        refine ⟨nameIn_agree n1 (hblk i 0 16 hiv (by decide)) hN, word_agree n2 fun q hq ↦ hblk i 16 8 hiv (by decide) q ?_⟩
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact hq
      · obtain rfl : i = v := by omega
        have : (c.names ++ [(s, 0)])[i]'(by rw [hl']; omega) = (s, 0) := by
          rw [List.getElem_append_right (by omega)]
          simp
        rw [this]
        refine ⟨⟨⟨g 31, w0, w8, fun l hl ↦ ?_, hnm.noWrap⟩, g 31, w0, hnm.inR⟩, w16⟩
        rw [hR _ (he.names _ (hnm.inR l (by rwa [ProverAsm.Model.Shim.length_toUTF8_toList] at hl)))]
        exact hnm.bytes l hl
  have hst' : St c cur st'.data.dmem hn (c.names ++ [(s, 0)]) ctrl t (nameMap c.names) :=
    ⟨hst.eq, hst.held.kept hk, fun q hq ↦ (c1 q hq).trans (hst.reads q hq), word_agree hst.flag fun q hq ↦ c2 q (.inr hq), hvec, c3,
      hst.rep, hst.noDel, hst.empty⟩
  -- the insert's first group
  have h0 : t.mask ≠ 0 := fun h ↦ by have := (hst.rep.empty h).2.1; have := hI.room; omega
  have b4 := Env.base_eq (base_at (B := push) (more := [(63, 24)]) rfl hI.base.bg k st.data (r := 4) (by decide) rfl)
  have hσ : ∀ j < 60, gOf σSlot0 (push.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 60) (by decide) hj _
  have e64 : gOf σSlot0 (push.envAt k g st.data) 64 = ctrl + BitVec.ofNat 64 (t.probeAt (strFoldHash s) 0) := by
    show (groupAt (.load 4 0 8) (.var 36) (.load 4 8 8)).eval (push.envAt k g st.data) = _
    rw [group_eval (E := push.envAt k g st.data) (a := .load 4 0 8) (p := .var 36) (m := .load 4 8 8)
      (load_wordAt' (by rw [b4, BitVec.add_zero]; exact hst.tbl.ptr)) hI.g36 (load_word (by rw [b4]; exact hst.tbl.mask)) hst.maskLt,
      toNat_of_ofNat rfl (strFoldHash_lt s)]
    rfl
  have hbg : BaseG c (gOf σSlot0 (push.envAt k g st.data)) := hI.base.bg.keep fun j hj ↦ hσ j (by omega)
  have hI' : InsS c cur (gOf σSlot0 (push.envAt k g st.data)) st'.data s hn (c.names ++ [(s, 0)]) ctrl t :=
    ⟨⟨hm.df.trans hI.base.df, hbg⟩, ⟨i0, j0, x0, hh.keep fun j _ hj ↦ hσ j (by omega), hnm.keep (hσ _ (by decide)) (hσ _ (by decide))⟩,
      (hσ _ (by decide)).trans hI.g36, hI.absent, hst', hI.room⟩
  obtain ⟨w1, w2, w3⟩ := grp_win hst' h0 (t.probeAt_le (strFoldHash s) 0) (B := slot0) (r := 7) (by decide)
  have hpc : st'.pc = Host.addrOf (k + slot0.i) := hpc
  refine Goal.to (j' := 17) (step1 (B := slot0) (P' := fact c cur 17) he rfl (by decide) rfl
    (al := [(groupAt (.load 4 0 8) (.var 36) (.load 4 8 8), 7, 0)]) rfl hA hm hpc ok_push hbg hst'.held.own (by decide) (e64 ▸ w1)
    (e64 ▸ w2) (e64 ▸ w3) (fun q hq ↦ ?_) ⟨s, hn, ctrl, t, hI', by rw [hv]; exact h49, trivial⟩) μ_push
  obtain rfl := List.mem_singleton.mp hq
  have b4' := Env.base_eq (base_at (B := slot0) (more := [(64, 16)]) rfl hbg k st'.data (r := 4) (by decide) rfl)
  rw [base7 (B := slot0) (gh := 64) (n := 16) (tl := []) rfl, e64,
    group_eval (E := slot0.envAt k (gOf σSlot0 (push.envAt k g st.data)) st'.data) (a := .load 4 0 8) (p := .var 36) (m := .load 4 8 8)
      (load_wordAt' (by rw [b4', BitVec.add_zero]; exact hst'.tbl.ptr)) hI'.g36 (load_word (by rw [b4']; exact hst'.tbl.mask)) hst.maskLt,
    toNat_of_ofNat rfl (strFoldHash_lt s)]
  exact (BitVec.add_zero _).symm

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
