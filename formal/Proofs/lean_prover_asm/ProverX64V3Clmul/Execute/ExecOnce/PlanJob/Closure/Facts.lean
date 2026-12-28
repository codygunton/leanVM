module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Step

/-!
# `Plan::new::{closure#0}` (x86-64): what each cut carries

- `Cm`: in task `t`: the frame's ghosts, the blocks (the task's `own`, then the parts' done), what the closure reads, the parts done.
- `NumS`: the numbering's state in the frame, and the iterator. `Prog`: the hints done so far. `IdsAt`: the numbers stored.
- `Cm.agree`, `NumS.agree`, `IdsAt.agree`: they stay while their bytes do.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverX64V3Clmul.Shim (emptyTableLabel emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecutePlanClosure0 (code jumpTargets)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next (gOf_lt inRange_sub word_agree nameIn_agree load_word load_wordAt' toNat_of_ofNat
  wordAt_of_bytes bytes_of_wordAt iterAt_agree word_write eval_not eval_cmpEq eval_isZero edgeOk2_within callOk2_within)

@[expose] public section

/-- The numbering state's headers in the frame: the `FastMap` at 168, the names' `Vec` at 48, the flag at 15. -/
def hdr (c : CC) : NumHdr := ⟨c.base + BitVec.ofNat 64 168, c.base + BitVec.ofNat 64 48, c.base + BitVec.ofNat 64 15⟩

/-- The ids' block. -/
def idsBlk (ptr : BitVec 64) (cap : Nat) : List Region := [(ptr, 4 * cap)]

section
variable [Kraken.Labels]

/-- **In task `t`**, with the task's blocks `own`. -/
structure Cm (c : CC) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) (t : Nat) (hs : Nat → PartHdr) (own : List Region) :
    Prop where
  df : d.df = false
  bg : BaseG c g
  g22 : g 22 = c.e.cap
  g32 : g 32 = BitVec.ofNat 64 c.stop
  g33 : g 33 = BitVec.ofNat 64 t
  lo : c.start ≤ t
  hi : t < c.stop
  perm : cur.Perm (own ++ prevBlocks hs c.start t)
  held : c.x.Held cur d.dmem
  ro : ∀ q, c.R q ∨ HeapGot q → d.dmem.get? q = c.m0.dmem.get? q
  parts : ∀ t', c.start ≤ t' → t' < t → PartIn c.N d.dmem (c.e.slot t') (hs t') (numberTask (taskHints c.ls t'))

/-- **The numbering's state** in the frame, and the iterator at `o` in it at the place `p`. -/
structure NumS (c : CC) (d : DataMem) (o : Nat) (h : NumHeap) (names : List (String × Nat)) (pr : Bool) (p : IterPos) : Prop where
  num : NumAt c.N d (hdr c) h names pr
  empty : h.t.mask = 0 → h.ctrl = grpAddr
  iter : IterAt d (c.base + BitVec.ofNat 64 o) (hdr c) c.e c.ls c.hp p

/-- **The task's hints so far**: those done and those left are the task's; the numbering of those done. -/
def Prog (c : CC) (t : Nat) (p : IterPos) (names : List (String × Nat)) (ids : List Nat) (pr : Bool) : Prop :=
  ∃ dn, dn ++ p.rem c.ls = taskHints c.ls t ∧ numberTask dn = (names, ids, pr)

/-- **The numbers stored** at `ptr`, in a block of `cap` `u32`s. -/
structure IdsAt (d : DataMem) (ptr : BitVec 64) (cap : Nat) (ids : List Nat) : Prop where
  len : ids.length ≤ cap
  pos : 0 < cap
  small : cap < 2 ^ 35
  vals : ∀ i (h : i < ids.length), WordAt d (ptr + BitVec.ofNat 64 (4 * i)) 4 ids[i]

/-- **`next`'s result** in EAX (ghost 34) and EDX (35), after the numbers `ids`: no hint left; or one more number. -/
def Res (c : CC) (g : Nat → BitVec 64) (t : Nat) (p : IterPos) (names : List (String × Nat)) (ids : List Nat) (pr : Bool) : Prop :=
  ((g 34).setWidth 32 = 0#32 ∧ p.rem c.ls = [] ∧ Prog c t p names ids pr) ∨
    (g 34).setWidth 32 = 1#32 ∧ ∃ v, (g 35).setWidth 32 = BitVec.ofNat 32 v ∧ Prog c t p names (ids ++ [v]) pr

end

end

public section

section
variable [Kraken.Labels] {c : CC} {cur : List Region} {g g' : Nat → BitVec 64} {d d' : DataMem} {t : Nat} {hs : Nat → PartHdr} {own : List Region}

omit [Kraken.Labels] in
/-- **The numbering's state** in a memory that agrees on what it reads. -/
theorem numAt_agree {N : BitVec 64 → Prop} {a : NumHdr} {h : NumHeap} {names : List (String × Nat)} {pr : Bool} (hn : NumAt N d a h names pr)
    (hnw : ∀ b ∈ h.blocks, NoWrap b.1 b.2) (h1 : ∀ q, InRange a.map 32 q ∨ InRange a.names 24 q ∨ InRange a.pr 1 q → d'.get? q = d.get? q)
    (h2 : ∀ q, N q → d'.get? q = d.get? q) (h3 : ∀ q, InWords h.blocks q → d'.get? q = d.get? q)
    (h4 : h.t.mask = 0 → ∀ q, InRange h.ctrl 16 q → d'.get? q = d.get? q) : NumAt N d' a h names pr := by
  obtain ⟨⟨w0, w1, w2, hl⟩, n2, n3, n4, n5, n6, n7⟩ := hn
  have k : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt d (a.names + BitVec.ofNat 64 o) 8 v → WordAt d' (a.names + BitVec.ofNat 64 o) 8 v :=
    fun ho hw ↦ word_agree hw fun q hq ↦ h1 q (.inr (.inl (inRange_sub hq ho (by decide))))
  have hb : ∀ {i o n : Nat} {q : BitVec 64}, i < names.length → o + n ≤ 24 → InRange (h.hn.ptr + BitVec.ofNat 64 (24 * i + o)) n q →
      d'.get? q = d.get? q := fun hi ho hq ↦
    h3 _ (Next.elem_in (by omega) (fun b hb ↦ hnw b (List.mem_append_left _ hb)) hq ho).left
  refine ⟨⟨?_, k (o := 8) (by decide) w1, k (o := 16) (by decide) w2, hl⟩, n2, fun i hi ↦ ?_,
    Next.tbl_agree n4 n5 (fun b hb ↦ hnw b (List.mem_append_right _ hb)) (fun q hq ↦ h1 q (.inl hq)) h2 (fun q hq ↦ h3 q hq.right) h4, n5,
    word_agree n6 fun q hq ↦ h1 q (.inr (.inr hq)), n7⟩
  · have := k (o := 0) (by decide) (by rw [BitVec.add_zero]; exact w0)
    rwa [BitVec.add_zero] at this
  · obtain ⟨h5, h6⟩ := n3 i hi
    refine ⟨nameIn_agree h5 (fun q hq ↦ hb (o := 0) hi (by decide) hq) h2, word_agree h6 fun q hq ↦ hb (o := 16) (n := 8) hi (by decide) ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hq

omit [Kraken.Labels] in
/-- **A part stays** while its slot, its blocks and its names' bytes do. -/
theorem PartIn.agree {N : BitVec 64 → Prop} {a : BitVec 64} {h : PartHdr} {part : List (String × Nat) × List Nat × Bool}
    (hp : PartIn N d a h part) (hnw : ∀ b ∈ h.blocks, NoWrap b.1 b.2) (h1 : ∀ q, InRange a 56 q → d'.get? q = d.get? q)
    (h2 : ∀ q, N q → d'.get? q = d.get? q) (h3 : ∀ q, InWords h.blocks q → d'.get? q = d.get? q) : PartIn N d' a h part := by
  obtain ⟨⟨⟨v0, v1, v2, vl⟩, p2, p3, ⟨i0, i1, i2, il⟩, p5, p6, p7⟩, hN⟩ := hp
  have k : ∀ {o n v : Nat}, o + n ≤ 56 → WordAt d (a + BitVec.ofNat 64 o) n v → WordAt d' (a + BitVec.ofNat 64 o) n v :=
    fun ho hw ↦ word_agree hw fun q hq ↦ h1 q (inRange_sub hq ho (by decide))
  have k24 : ∀ {o n v : Nat}, 24 + o + n ≤ 56 → WordAt d (a + 24#64 + BitVec.ofNat 64 o) n v →
      WordAt d' (a + 24#64 + BitVec.ofNat 64 o) n v := fun {o n v} ho hw ↦ by
    have e : a + 24#64 + BitVec.ofNat 64 o = a + BitVec.ofNat 64 (24 + o) := addr_add a 24 o
    rw [e] at hw ⊢
    exact k ho hw
  have nb : ∀ {i o n : Nat} {q : BitVec 64}, i < part.1.length → o + n ≤ 24 → InRange (h.names.ptr + BitVec.ofNat 64 (24 * i + o)) n q →
      d'.get? q = d.get? q := fun hi ho hq ↦
    h3 _ (Next.elem_in (by omega) (fun b hb ↦ hnw b (List.mem_append_left _ hb)) hq ho).left
  have ib : ∀ {i : Nat} {q : BitVec 64}, i < part.2.1.length → InRange (h.ids.ptr + BitVec.ofNat 64 (4 * i)) 4 q → d'.get? q = d.get? q :=
    fun {i q} hi hq ↦ by
    have h0 : h.ids.cap ≠ 0 := fun h ↦ by rw [h] at il; exact absurd (Nat.lt_of_lt_of_le hi il) (Nat.not_lt_zero _)
    have hb : (h.ids.ptr, 4 * h.ids.cap.toNat) ∈ h.ids.block 4 := by
      simp only [VecHdr.block, h0, ↓reduceIte]
      exact List.mem_singleton_self _
    have hw := hnw _ (List.mem_append_right _ hb)
    unfold NoWrap at hw
    simp only at hw
    exact h3 q ⟨_, List.mem_append_right _ hb, inRange_sub (N := 4 * h.ids.cap.toNat) hq (by omega) (by omega)⟩
  have hname : ∀ i (hi : i < part.1.length), NameIn N d' (h.names.ptr + BitVec.ofNat 64 (24 * i)) part.1[i].1 := fun i hi ↦
    nameIn_agree ⟨(p3 i hi).1, hN i hi⟩ (fun q hq ↦ nb (o := 0) hi (by decide) hq) h2
  refine ⟨⟨⟨?_, k (o := 8) (by decide) v1, k (o := 16) (by decide) v2, vl⟩, p2, fun i hi ↦ ⟨(hname i hi).1, word_agree (p3 i hi).2 fun q hq ↦
    nb (o := 16) (n := 8) hi (by decide) ?_⟩, ⟨k (o := 24) (by decide) i0, k24 (o := 8) (by decide) i1, k24 (o := 16) (by decide) i2, il⟩, p5,
    fun i hi ↦ word_agree (p6 i hi) fun q hq ↦ ib hi hq, k (o := 48) (by decide) p7⟩, fun i hi ↦ (hname i hi).2⟩
  · have := k (o := 0) (n := 8) (by decide) (by rw [BitVec.add_zero]; exact v0)
    rwa [BitVec.add_zero] at this
  · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hq

omit [Kraken.Labels] in
/-- **The numbers stored stay** while their block does. -/
theorem IdsAt.agree {ptr : BitVec 64} {cap : Nat} {ids : List Nat} (h : IdsAt d ptr cap ids) (hnw : NoWrap ptr (4 * cap))
    (hd : ∀ q, InRange ptr (4 * cap) q → d'.get? q = d.get? q) : IdsAt d' ptr cap ids :=
  ⟨h.len, h.pos, h.small, fun i hi ↦ word_agree (h.vals i hi) fun q hq ↦ hd q (by
    have := h.len
    unfold NoWrap at hnw
    exact inRange_sub hq (by omega) (by omega))⟩

/-! ## The bytes that the facts read -/

/-- A slot of the claim's. -/
theorem slot_num (he : c.Entry) (h1 : c.start ≤ t) (h2 : t < c.stop) : NoWrap (c.e.slot t) 56 ∧
    (c.e.slot t).toNat = (c.e.slot c.start).toNat + 56 * (t - c.start) ∧ (∀ q, InRange (c.e.slot t) 56 q → c.W q) := by
  have hnw := he.slotsNW
  unfold NoWrap at hnw
  have hst : c.e.slot t = c.e.slot c.start + BitVec.ofNat 64 (56 * (t - c.start)) := by
    simp only [PlanEnv.slot]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have ht : (c.e.slot t).toNat = (c.e.slot c.start).toNat + 56 * (t - c.start) := by rw [hst, toNat_add_ofNat _ _ (by omega)]
  refine ⟨by unfold NoWrap; omega, ht, fun q hq ↦ he.wr q ?_⟩
  show InRange _ _ _
  rw [inRange_iff (by omega)] at hq
  rw [inRange_iff (by omega)]
  omega

/-- What the closure reads or writes, and its blocks, are off the frame. -/
theorem off_frame (he : c.Entry) (hh : c.x.Held cur d) {q : BitVec 64} (hq : (c.R q ∨ HeapGot q) ∨ c.W q ∨ InWords cur q) :
    ¬ InRange c.base (frameSize + 8) q := fun h ↦ by
  obtain ⟨i, hi, rfl⟩ := at_off h
  have hs := frame_scr (x := c.x) he.fn hi
  rcases hq with hq | hq | ⟨b, hb, hq⟩
  · exact ((CC.ok he).rd hq).2.2 hs
  · exact (he.fn.own _ (.inr hq)).2 hs
  · exact (hh.own b hb).2.2 _ hq (.inr (.inr (.inl hs)))

/-- **The task's state stays** while its bytes do. -/
theorem Cm.agree {m m' : MachineData} (h : Cm c cur g m t hs own) (he : c.Entry) (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem)
    (hg : ∀ j < 22, g' j = g j) (h22 : g' 22 = g 22) (h32 : g' 32 = g 32) (h33 : g' 33 = g 33)
    (h1 : ∀ q, c.R q ∨ HeapGot q → m'.dmem.get? q = m.dmem.get? q)
    (h2 : ∀ t', c.start ≤ t' → t' < t → ∀ q, InRange (c.e.slot t') 56 q → m'.dmem.get? q = m.dmem.get? q)
    (h3 : ∀ q, InWords (prevBlocks hs c.start t) q → m'.dmem.get? q = m.dmem.get? q) : Cm c cur g' m' t hs own :=
  ⟨hdf, h.bg.keep hg, h22.trans h.g22, h32.trans h.g32, h33.trans h.g33, h.lo, h.hi, h.perm, h.held.kept hk,
    fun q hq ↦ (h1 q hq).trans (h.ro q hq), fun t' a b ↦ PartIn.agree (h.parts t' a b)
      (fun b' hb' ↦ (h.held.own b' (h.perm.mem_iff.mpr (List.mem_append_right _ (mem_prevBlocks.mpr ⟨t', a, b, hb'⟩)))).2.1) (h2 t' a b)
      (fun q hq ↦ h1 q (.inl (he.names q hq))) fun q ⟨b', hb', hq⟩ ↦ h3 q ⟨b', mem_prevBlocks.mpr ⟨t', a, b, hb'⟩, hq⟩⟩

/-- **After a leaf that writes in the frame alone.** -/
theorem Cm.frame {m m' : MachineData} (h : Cm c cur g m t hs own) (he : c.Entry) (hdf : m'.df = m.df) (hk : Kept m.dmem m'.dmem)
    (hg : ∀ j < 22, g' j = g j) (h22 : g' 22 = g 22) (h32 : g' 32 = g 32) (h33 : g' 33 = g 33)
    (hd : ∀ q, ¬ InRange c.base (frameSize + 8) q → m'.dmem.get? q = m.dmem.get? q) : Cm c cur g' m' t hs own :=
  h.agree he (hdf.trans h.df) hk hg h22 h32 h33 (fun q hq ↦ hd q (off_frame he h.held (.inl hq)))
    (fun _ a b q hq ↦ hd q (off_frame he h.held (.inr (.inl ((slot_num he a (Nat.lt_trans b h.hi)).2.2 q hq)))))
    fun q hq ↦ hd q (off_frame he h.held (.inr (.inr ((InWords.right hq).perm h.perm.symm))))

/-- **The numbering's state stays** while its bytes do. -/
theorem NumS.agree {o : Nat} {h : NumHeap} {names : List (String × Nat)} {pr : Bool} {p : IterPos} (hn : NumS c d o h names pr p) (he : c.Entry)
    (hnw : ∀ b ∈ h.blocks, NoWrap b.1 b.2)
    (h1 : ∀ a n, (a, n) ∈ [(15, 1), (48, 24), (168, 32), (o, 72)] → ∀ q, InRange (c.base + BitVec.ofNat 64 a) n q → d'.get? q = d.get? q)
    (h2 : ∀ q, c.R q → d'.get? q = d.get? q) (h3 : ∀ q, InWords h.blocks q → d'.get? q = d.get? q) : NumS c d' o h names pr p := by
  refine ⟨numAt_agree hn.num hnw (fun q hq ↦ ?_) (fun q hq ↦ h2 q (he.names q hq)) h3 (fun h0 q hq ↦ h2 q ?_), hn.empty,
    iterAt_agree hn.iter (h1 o 72 (by simp))⟩
  · rcases hq with hq | hq | hq
    · exact h1 168 32 (by simp) q hq
    · exact h1 48 24 (by simp) q hq
    · exact h1 15 1 (by simp) q hq
  · rw [hn.empty h0] at hq
    exact (he.constsR (grpAddr, 16) (by simp [planConstRegions])).2 q hq

end

/-! ## The numbers -/

section
variable {c : CC} {t : Nat} {p : IterPos} {names : List (String × Nat)} {ids : List Nat} {pr : Bool}

/-- **The bounds of the task's numbering.** -/
theorem Prog.inv [Kraken.Labels] (h : Prog c t p names ids pr) (he : c.Entry) : ids.length + (p.rem c.ls).length < 2 ^ 32 ∧
    NumInv (names, ids, pr) ids.length := by
  obtain ⟨dn, h1, h2⟩ := h
  have hi := numberTask_inv dn
  rw [h2] at hi
  have hl : ids.length = dn.length := hi.ids
  have h3 := taskHints_length_le c.ls t
  have h4 := he.few
  rw [← h1, List.length_append] at h3
  exact ⟨by omega, by rw [hl]; exact hi⟩

theorem Prog.val [Kraken.Labels] (h : Prog c t p names ids pr) (he : c.Entry) : ∀ v ∈ ids, v < 2 ^ 32 := fun v hv ↦ by
  obtain ⟨h1, h2⟩ := h.inv he
  have := h2.names
  rcases h2.vals v hv with h | h
  · simp only at h this; omega
  · rw [h]; decide

/-- **One hint more.** -/
theorem Prog.next {p' : IterPos} {x : RHint} {l : List RHint} (h : Prog c t p names ids pr) (hx : p.rem c.ls = x :: l) (hp : p'.rem c.ls = l) :
    Prog c t p' (numberOne names pr x).1.1 (ids ++ [(numberOne names pr x).2]) (numberOne names pr x).1.2 := by
  obtain ⟨dn, h1, h2⟩ := h
  refine ⟨dn ++ [x], ?_, ?_⟩
  · rw [hp, List.append_assoc, List.singleton_append, ← hx, h1]
  · rw [numberTask_concat, h2, numberStep_eq]

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
