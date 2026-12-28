module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Facts
public import ProverAsm.Model.Shim.Basic

/-!
# `next` (x86-64): the state in memory

- `NC.ok`: the entry's facts as the kit's.
- `Seen`: the bytes that the state's facts read; no leaf that writes only the frame and the iterator changes one (`SameBut.seen`).
- `nameIn_agree`, `VecP.agree`, `tbl_agree`, `St.agree`: the state in a memory that agrees on them.
- `PhA.st`: before the insert, the state is the entry's.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy bucketAt ctrlLen)

@[expose] public section

/-- The bytes that the state's facts read. -/
def Seen [Kraken.Labels] (c : NC) (cur : List Region) (q : BitVec 64) : Prop :=
  (c.R q ∨ HeapGot q) ∨ InRegions [(c.a.map, 32), (c.a.names, 24), (c.a.pr, 1)] q ∨ InWords cur q

end

public section

/-- A part of a range is in the range. -/
theorem inRange_sub {a q : BitVec 64} {o n N : Nat} (h : InRange (a + BitVec.ofNat 64 o) n q) (h1 : o + n ≤ N) (h2 : N ≤ 2 ^ 64) :
    InRange a N q := by
  unfold InRange at *
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  rw [BitVec.toNat_sub]
  have := a.isLt
  have := q.isLt
  omega

theorem word_agree {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ q, InRange a n q → d'.get? q = d.get? q) : WordAt d' a n v :=
  h.of_agree fun _ hi ↦ he _ (inRange_base_add hi)

/-- Two addresses that one word holds are equal. -/
theorem word_inj {d : DataMem} {a p q : BitVec 64} (h : WordAt d a 8 p.toNat) (h' : WordAt d a 8 q.toNat) : p = q :=
  BitVec.eq_of_toNat_eq (h.2.symm.trans h'.2)

theorem nameIn_agree {N : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64} {s : String} (h : NameIn N d a s)
    (h1 : ∀ q, InRange a 16 q → d'.get? q = d.get? q) (h2 : ∀ q, N q → d'.get? q = d.get? q) : NameIn N d' a s := by
  obtain ⟨⟨p, w1, w2, hb, hnw⟩, p', w1', hr⟩ := h
  obtain rfl := word_inj w1 w1'
  have k : ∀ {o : Nat}, o + 8 ≤ 16 → ∀ q, InRange (a + BitVec.ofNat 64 o) 8 q → d'.get? q = d.get? q :=
    fun ho q hq ↦ h1 q (inRange_sub hq ho (by decide))
  have w0 : WordAt d' a 8 p.toNat := by
    have := word_agree (a := a + BitVec.ofNat 64 0) (by rwa [BitVec.add_zero]) (k (o := 0) (by decide))
    rwa [BitVec.add_zero] at this
  exact ⟨⟨p, w0, word_agree w2 (k (o := 8) (by decide)),
    fun i hi ↦ (h2 _ (hr i (by rwa [ProverAsm.Model.Shim.length_toUTF8_toList] at hi))).trans (hb i hi), hnw⟩, p, w0, hr⟩

theorem strEntryIn_iff {N : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {k : String} {v : Nat} :
    strEntryIn N d a k v ↔ NameIn N d a k ∧ WordAt d (a + 16#64) 4 v := by
  unfold strEntryIn NameIn
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

theorem strEntryIn_agree {N : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64} {k : String} {v : Nat} (h : strEntryIn N d a k v)
    (h1 : ∀ q, InRange a 24 q → d'.get? q = d.get? q) (h2 : ∀ q, N q → d'.get? q = d.get? q) : strEntryIn N d' a k v := by
  obtain ⟨h3, h4⟩ := strEntryIn_iff.mp h
  exact strEntryIn_iff.mpr ⟨nameIn_agree h3 (fun q hq ↦ h1 q (Nat.lt_trans hq (by decide))) h2,
    word_agree h4 fun q hq ↦ h1 q (inRange_sub (o := 16) hq (by decide) (by decide))⟩

/-- An element of a `Vec` is in its block. -/
theorem elem_in {hn : VecHdr} {i o n : Nat} {q : BitVec 64} (hi : i < hn.cap.toNat) (hnw : ∀ b ∈ hn.block 24, NoWrap b.1 b.2)
    (hq : InRange (hn.ptr + BitVec.ofNat 64 (24 * i + o)) n q) (hn' : o + n ≤ 24) : InWords (hn.block 24) q := by
  have h0 : hn.cap ≠ 0 := fun h ↦ by rw [h] at hi; exact absurd hi (Nat.not_lt_zero _)
  have hb : hn.block 24 = [(hn.ptr, 24 * hn.cap.toNat)] := by simp only [VecHdr.block, h0, ↓reduceIte]
  rw [hb] at hnw ⊢
  have := hnw _ (List.mem_singleton_self _)
  unfold NoWrap at this
  simp only at this
  exact ⟨_, List.mem_singleton_self _, inRange_sub hq (by omega) (by omega)⟩

theorem VecP.agree {c : NC} {d d' : DataMem} {hn : VecHdr} {vn : List (String × Nat)} (h : VecP c d hn vn)
    (hnw : ∀ b ∈ hn.block 24, NoWrap b.1 b.2) (h1 : ∀ q, InRange c.a.names 24 q → d'.get? q = d.get? q)
    (h2 : ∀ q, c.N q → d'.get? q = d.get? q) (h3 : ∀ q, InWords (hn.block 24) q → d'.get? q = d.get? q) : VecP c d' hn vn := by
  obtain ⟨⟨w0, w1, w2, hl⟩, hc, he⟩ := h
  have k : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt d (c.a.names + BitVec.ofNat 64 o) 8 v → WordAt d' (c.a.names + BitVec.ofNat 64 o) 8 v :=
    fun ho hw ↦ word_agree hw fun q hq ↦ h1 q (inRange_sub hq ho (by decide))
  refine ⟨⟨?_, k (o := 8) (by decide) w1, k (o := 16) (by decide) w2, hl⟩, hc, fun i hi ↦ ?_⟩
  · have := k (o := 0) (by decide) (by rwa [BitVec.add_zero])
    rwa [BitVec.add_zero] at this
  · obtain ⟨h4, h5⟩ := he i hi
    refine ⟨nameIn_agree h4 (fun q hq ↦ h3 q (elem_in (i := i) (o := 0) (by omega) hnw hq (by decide))) h2, word_agree h5 fun q hq ↦
      h3 q (elem_in (i := i) (o := 16) (n := 8) (by omega) hnw ?_ (by decide))⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hq

theorem inWords_one {b : Region} {q : BitVec 64} (h : InRange b.1 b.2 q) : InWords [b] q := ⟨b, List.mem_singleton_self _, h⟩

theorem range_of_within {b : BitVec 64} {n : Nat} {p : Region} {q : BitVec 64} (h : Fun.Within b n p) (hq : InRange b n q) :
    InRange p.1 p.2 q := by
  obtain ⟨i, hi, rfl⟩ := at_off hq
  exact h.byte hi

/-- A table's map in a memory that agrees on what it reads. -/
theorem tbl_agree {N : BitVec 64 → Prop} {d d' : DataMem} {a ctrl : BitVec 64} {t : RawTable String Nat} {tm : String → Option Nat}
    (h : RawTableAtBy 24 (strEntryIn N) d a ctrl t) (hr : t.Rep strFoldHash tm)
    (hnw : ∀ b ∈ HashTable.block 24 ctrl t.mask, NoWrap b.1 b.2) (h1 : ∀ q, InRange a 32 q → d'.get? q = d.get? q)
    (h2 : ∀ q, N q → d'.get? q = d.get? q) (h3 : ∀ q, InWords (HashTable.block 24 ctrl t.mask) q → d'.get? q = d.get? q)
    (h4 : t.mask = 0 → ∀ q, InRange ctrl 16 q → d'.get? q = d.get? q) : RawTableAtBy 24 (strEntryIn N) d' a ctrl t := by
  have k : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt d (a + BitVec.ofNat 64 o) 8 v → WordAt d' (a + BitVec.ofNat 64 o) 8 v :=
    fun ho hw ↦ word_agree hw fun q hq ↦ h1 q (inRange_sub hq ho (by decide))
  refine ⟨?_, k (o := 8) (by decide) h.mask, k (o := 16) (by decide) h.growth, k (o := 24) (by decide) h.items, h.align,
    fun j hj ↦ ?_, fun i hi hf ↦ ?_⟩
  · have := k (o := 0) (by decide) (by rw [BitVec.add_zero]; exact h.ptr)
    rwa [BitVec.add_zero] at this
  · rw [← h.ctrlBytes j hj]
    unfold ctrlLen at hj
    rcases hr.small with h0 | h0
    · exact h4 h0 _ (inRange_base_add (by omega))
    · rw [block_eq hr.pow2 h0] at hnw h3
      exact h3 _ (inWords_one (((blkN_of (hnw _ (List.mem_singleton_self _))).ctrl_in (j := j) (n := 1) (by omega) (by omega)).byte
        (i := 0) (by decide) |> fun h ↦ by rwa [BitVec.add_zero] at h))
  · rcases hr.small with h0 | h0
    · have := (hr.empty h0).2.2 i (by omega)
      unfold RawTable.Full at hf
      rw [this] at hf
      exact absurd hf (by decide)
    · rw [block_eq hr.pow2 h0] at hnw h3
      refine strEntryIn_agree (h.elems i hi hf) (fun q hq ↦ h3 q (inWords_one (range_of_within
        ((blkN_of (hnw _ (List.mem_singleton_self _))).bk_in (k := 0) (n := 24) hi (by decide)) ?_))) h2
      rwa [BitVec.add_zero]

section
variable [Kraken.Labels] {c : NC} {cur : List Region} {d d' : DataMem}

theorem Held.kept (h : Held c cur d) (hk : Kept d d') : Held c cur d' := ⟨h.own.kept hk, h.pos, h.apart⟩

/-! ## The entry's facts -/

/-- An object that `next` writes for its caller is clean. -/
theorem obj_clean (he : c.Entry) {b : Region} (hb : b ∈ nextObjs c.it c.a) : c.x.Clean b.1 b.2 :=
  clean_own he.fn (he.objs.1 b hb) fun q hq ↦ .inr (he.wr b hb q hq)

/-- **The base regions are clean**, none empty. -/
theorem base_clean (he : c.Entry) : ∀ (j : Nat) (b : BitVec 64) (n : Nat), (baseList c)[j]? = some (b, n) → c.x.Clean b n ∧ 0 < n := by
  intro j b n hb
  match j, hb with
  | 0, hb => cases hb; exact ⟨clean_frame (x := c.x) he.fn, by decide⟩
  | 1, hb => cases hb; exact ⟨obj_clean he (b := (c.it, 72)) (by simp [nextObjs]), by decide⟩
  | 2, hb =>
    cases hb
    have := he.poolsR (poolAddr, 16) (by simp [HashTable.poolRegions, nextPools])
    exact ⟨clean_own (x := c.x) he.fn this.1 fun q hq ↦ .inl (this.2 q hq), by decide⟩
  | 3, hb => cases hb; exact ⟨clean_got (x := c.x) he.fn (by simp [runtimeSyms]) (by decide), by decide⟩
  | 4, hb => cases hb; exact ⟨obj_clean he (b := (c.a.map, 32)) (by simp [nextObjs]), by decide⟩
  | 5, hb => cases hb; exact ⟨obj_clean he (b := (c.a.names, 24)) (by simp [nextObjs]), by decide⟩
  | 6, hb => cases hb; exact ⟨obj_clean he (b := (c.a.pr, 1)) (by simp [nextObjs]), by decide⟩
  | _ + 7, hb => simp [baseList] at hb

/-- **The entry's facts as the kit's.** -/
theorem NC.ok (he : c.Entry) : c.x.Ok c.blocks where
  fn := he.fn
  len := rfl
  size := base_clean he
  wr j b n hb hro i hi := by
    have ob : ∀ b' ∈ nextObjs c.it c.a, i < b'.2 → c.W (b'.1 + BitVec.ofNat 64 i) := fun b' hb' hi' ↦
      he.wr b' hb' _ (inRange_base_add hi')
    match j, hb with
    | 0, hb => cases hb; exact .inr (frame_scr (x := c.x) he.fn hi)
    | 1, hb => cases hb; exact .inl (ob (c.it, 72) (by simp [nextObjs]) hi)
    | 2, _ => exact absurd (by simp [baseRo]) hro
    | 3, _ => exact absurd (by simp [baseRo]) hro
    | 4, hb => cases hb; exact .inl (ob (c.a.map, 32) (by simp [nextObjs]) hi)
    | 5, hb => cases hb; exact .inl (ob (c.a.names, 24) (by simp [nextObjs]) hi)
    | 6, hb => cases hb; exact .inl (ob (c.a.pr, 1) (by simp [nextObjs]) hi)
    | _ + 7, hb => simp [baseList] at hb
  first := ⟨_, rfl⟩

/-- A byte off the stack is off the frame and the callees' stack. -/
theorem off_stack (he : c.Entry) {q : BitVec 64} (hq : ¬ scratchRet c.m0 (c.S + frameSize) q) :
    ¬ InRange c.base (frameSize + 8) q ∧ ¬ c.x.Low q := by
  refine ⟨fun h ↦ hq ?_, fun h ↦ hq ?_⟩
  · obtain ⟨i, hi, rfl⟩ := at_off h
    exact frame_scr (x := c.x) he.fn hi
  · have h : (q - (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize))).toNat < c.S := h
    unfold scratchRet InRange
    omega

/-- **The bytes that the state's facts read** are the function's or its blocks', off the frame, the iterator and the callees' stack. -/
theorem Seen.out (he : c.Entry) (hcur : c.x.Cur cur d) {q : BitVec 64} (hq : Seen c cur q) :
    (c.x.Own q ∨ InWords cur q) ∧ ¬ InRange c.base (frameSize + 8) q ∧ ¬ InRange c.it 72 q ∧ ¬ c.x.Low q := by
  have hit : ∀ {q}, InRange c.it 72 q → c.W q := fun h ↦ he.wr (c.it, 72) (by simp [nextObjs]) _ h
  rcases hq with (hq | hq) | ⟨b, hb, hq⟩ | ⟨b, hb, hq⟩
  · obtain ⟨h1, h2⟩ := off_stack he (he.fn.own q (.inl hq)).2
    exact ⟨.inl (.inl hq), h1, fun h ↦ (he.fn.sep q (hit h)).1 hq, h2⟩
  · obtain ⟨l, hl, hne, hin⟩ := id hq
    obtain ⟨h1, h2⟩ := off_stack he ((he.fn.got l hl hne).2.2 q hin)
    refine ⟨.inl (.inr (.inr (.inr (.inl hq)))), h1, fun h ↦ ?_, h2⟩
    obtain ⟨i, hi, rfl⟩ := at_off hin
    refine (he.fn.sep _ (hit h)).2 l hl i hi ?_
    unfold InRange
    rw [BitVec.sub_self]
    decide
  · have hb' : b ∈ nextObjs c.it c.a := List.mem_cons_of_mem _ hb
    have hw := he.wr b hb' q hq
    obtain ⟨h1, h2⟩ := off_stack he (he.fn.own q (.inr hw)).2
    refine ⟨.inl (.inr (.inl hw)), h1, fun h ↦ ?_, h2⟩
    have hap := (List.pairwise_cons.mp he.objs.2).1 b hb
    have n1 := he.objs.1 _ hb'
    have n2 := he.objs.1 (c.it, 72) (by simp [nextObjs])
    have h : c.it.toNat ≤ q.toNat ∧ q.toNat < c.it.toNat + 72 := (inRange_iff n2).mp h
    have hap : c.it.toNat + 72 ≤ b.1.toNat ∨ b.1.toNat + b.2 ≤ c.it.toNat := hap
    rw [inRange_iff n1] at hq
    omega
  · have hn := (hcur b hb).2.2 q hq
    have hs : ∀ {q}, scratchRet c.m0 (c.S + frameSize) q → c.x.Own q := fun h ↦ .inr (.inr (.inl h))
    obtain ⟨h1, h2⟩ := off_stack he fun h ↦ hn (hs h)
    exact ⟨.inr ⟨b, hb, hq⟩, h1, fun h ↦ hn (.inr (.inl (hit h))), h2⟩

theorem SameBut.seen (hs : SameBut c cur d d') (he : c.Entry) {d0 : DataMem} (hcur : c.x.Cur cur d0) :
    ∀ q, Seen c cur q → d'.get? q = d.get? q := fun q hq ↦ by
  obtain ⟨h1, h2, h3, h4⟩ := hq.out he hcur
  exact hs q h1 h2 h3 h4

theorem SameBut.trans {d2 : DataMem} (h : SameBut c cur d d') (h' : SameBut c cur d' d2) : SameBut c cur d d2 :=
  fun q h1 h2 h3 h4 ↦ (h' q h1 h2 h3 h4).trans (h q h1 h2 h3 h4)

/-! ## The state -/

/-- **The state in a memory that agrees** on what its facts read. -/
theorem St.agree {hn : VecHdr} {vn : List (String × Nat)} {ctrl : BitVec 64} {t : RawTable String Nat} {tm : String → Option Nat}
    (h : St c cur d hn vn ctrl t tm) (he : c.Entry) (hs : ∀ q, Seen c cur q → d'.get? q = d.get? q) (hh : Held c cur d') :
    St c cur d' hn vn ctrl t tm := by
  have hN : ∀ q, c.N q → d'.get? q = d.get? q := fun q hq ↦ hs q (.inl (.inl (he.names q hq)))
  have hob : ∀ b ∈ [(c.a.map, 32), (c.a.names, 24), (c.a.pr, 1)], ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q :=
    fun b hb q hq ↦ hs q (.inr (.inl ⟨b, hb, hq⟩))
  have hnw : ∀ b ∈ cur, NoWrap b.1 b.2 := fun b hb ↦ (h.held.own b hb).2.1
  have hbl : ∀ q, InWords cur q → d'.get? q = d.get? q := fun q hq ↦ hs q (.inr (.inr hq))
  rw [h.eq] at hnw hbl
  refine ⟨h.eq, hh, fun q hq ↦ (hs q (.inl hq)).trans (h.reads q hq), word_agree h.flag (hob (c.a.pr, 1) (by simp)),
    h.vec.agree (fun b hb ↦ hnw b (List.mem_append_left _ hb)) (hob (c.a.names, 24) (by simp)) hN fun q hq ↦ hbl q hq.left,
    tbl_agree h.tbl h.rep (fun b hb ↦ hnw b (List.mem_append_right _ hb)) (hob (c.a.map, 32) (by simp)) hN
      (fun q hq ↦ hbl q hq.right) fun h0 q hq ↦ ?_, h.rep, h.noDel, h.empty⟩
  obtain ⟨h1, h2⟩ := h.empty h0
  exact hs q (.inl (.inl ((he.empty h2).2 q (h1 ▸ hq))))

/-- The entry's state. -/
theorem NC.st (he : c.Entry) : St c c.blocks c.m0.dmem c.h.hn c.names c.h.ctrl c.h.t (nameMap c.names) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he.num
  have hh := he.fn.held.each
  exact ⟨rfl, ⟨fun b hb ↦ ⟨(hh b hb).2.2.1, (hh b hb).2.2.2.1, (hh b hb).2.2.2.2.2⟩,
    fun b hb ↦ ⟨(hh b hb).1, (hh b hb).2.1, (hh b hb).2.2.2.2.1⟩, he.apart⟩, fun _ _ ↦ rfl, h6, ⟨h1, h2, h3⟩, h4, h5, h7,
    fun h ↦ ⟨rfl, h⟩⟩

/-- **Before the insert, the state is the entry's.** -/
theorem PhA.st {g : Nat → BitVec 64} {m : MachineData} (h : PhA c cur g m) (he : c.Entry) :
    St c cur m.dmem c.h.hn c.names c.h.ctrl c.h.t (nameMap c.names) := by
  obtain ⟨-, rfl, hs, hh⟩ := h
  exact (NC.st he).agree he (hs.seen he hh.own) hh

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
