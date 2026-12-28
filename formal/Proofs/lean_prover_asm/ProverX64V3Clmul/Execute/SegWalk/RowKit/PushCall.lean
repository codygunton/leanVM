module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushSt

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the push across a call

- `Push.call`: the push after a call into the runtime from RSP `R - 8`, its `RtPost`;
- `Push.malloc`: after `malloc`'s block, appended to the table's blocks;
- `Push.grow`: after `grow_one` on the chunks' `Vec`, its block swapped;
- `Push.stable`: table `t`'s frame bytes and its blocks are no byte such a call changes on its
  own.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {r : DC} {b : PB} {σc σ' : RtState} {nb : List Region} {dc d' : MachineData}

omit [Host] in
/-- A `Vec`'s block: none, or one non-empty. -/
theorem block_cases (h : VecHdr) {sz : Nat} (hs : 0 < sz) :
    h.block sz = [] ∨ (h.block sz = [(h.ptr, sz * h.cap.toNat)] ∧ 0 < sz * h.cap.toNat) := by
  unfold VecHdr.block
  split
  · exact .inl rfl
  · next hc =>
    have : h.cap.toNat ≠ 0 := fun h0 ↦ hc (BitVec.eq_of_toNat_eq h0)
    exact .inr ⟨rfl, Nat.mul_pos hs (by omega)⟩

namespace DC

/-- A frame byte is not the callees' outer memory. -/
theorem frame_not_O (P : r.Loc) {p : BitVec 64}
    (hp : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p) : ¬ r.O p := by
  have := RC.out_frame P (p - (r.c.R - 8#64)).toNat hp
  rwa [base_off] at this

/-- A byte of a callee's stack (RSP `R - 8`) is the callees' outer memory. -/
theorem scratch_O {d : MachineData} (hr : rspOf d = r.c.R - 8#64) {p : BitVec 64}
    (h : scratch d r.c.S p) : r.O p := by
  refine .inl (.inr (.inl ?_))
  show InRange (r.c.R - 8#64 - BitVec.ofNat 64 r.c.S) r.c.S p
  unfold scratch at h
  rwa [hr] at h

/-- The chunks' `Vec`'s block and an old chunk's are apart, neither wrapping. -/
theorem outer_cBk (P : r.Loc) {y z : Region} (hy : y ∈ r.xT.outer.block 24) (hz : z ∈ r.cBk) :
    Apart y.1 y.2 z.1 z.2 ∧ NoWrap y.1 y.2 ∧ NoWrap z.1 z.2 :=
  ⟨(List.pairwise_append.1 (List.pairwise_append.1 (oth_disj P).2).2.1).2.2 y hy z hz,
    (P.rows.live y (mem_ob (List.mem_append_left _ hy))).2.2,
    (P.rows.live z (mem_ob (List.mem_append_right _ hz))).2.2⟩

namespace Push

/-- A frame byte is not the runtime's, a callee's stack's (RSP `R - 8`) or unmapped. -/
theorem frame_stable (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb dc)
    (hr : rspOf dc = r.c.R - 8#64) {p : BitVec 64}
    (hp : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p) :
    ¬ σc.own p ∧ ¬ scratch dc r.c.S p ∧ (dc.dmem.get? p).isSome := by
  have F := hb.frameOk P
  have hm := mapped_byte F.mapped hp
  refine ⟨fun ho ↦ ?_, fun hs ↦ frame_not_O P hp (scratch_O hr hs), H.kept _ hm⟩
  rcases H.own0 ho with h | h | ⟨y, hy, hin⟩
  · exact F.notOwned p ⟨_, List.mem_singleton_self _, hp⟩ h
  · exact not_isNone_of_isSome hm h
  · exact BaseOk.rb_not_frame P (mem_ob hy) hin hp

/-- A block of another table is live under the push's runtime. -/
theorem oth_live (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb dc) {y : Region}
    (hy : y ∈ r.oth) : y ∈ σc.live :=
  (H.live y).2 (.inl ⟨((hb.rows P).1.live y (oth_rows hy)).1, oth_not_ob P hy⟩)

/-- **Table `t`'s frame bytes and its blocks** are not the runtime's, not a callee's stack (RSP
`R - 8`), and data memory. -/
theorem stable (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb dc)
    (hr : rspOf dc = r.c.R - 8#64) {p : BitVec 64} (hp : InRange r.tA 32 p ∨ InRegions nb p) :
    ¬ σc.own p ∧ ¬ scratch dc r.c.S p ∧ (dc.dmem.get? p).isSome := by
  rcases hp with hp | ⟨y, hy, hin⟩
  · have hf := BaseOk.tA_frame P hp
    refine ⟨H.pw_not_own P hb (pw_tA P hp), fun hs ↦ frame_not_O P hf (scratch_O hr hs), ?_⟩
    exact H.kept _ (hb.pw P (pw_tA P hp)).2.1
  · obtain ⟨hm, -, hno⟩ := H.blk hy
    refine ⟨hno p hin, fun hs ↦ ?_, mapped_byte hm hin⟩
    have hsr := RC.scratch_ret P hr hs
    rcases H.handed y hy with h | h
    · exact BaseOk.rb_not_scratch P (mem_ob h) hin hsr
    · exact (handed_byte h hin).2.2 ((hb.scratch_eq P).1 hsr)

/-- **`grow_one`'s gifts are no old chunk's bytes**: table `t`'s frame bytes, the chunks' `Vec`'s
block. -/
theorem gift_cBk (P : r.Loc) {a : BitVec 64} {n : Nat}
    (ha : ∀ q, InRange a n q → InRange r.tA 32 q) (q : BitVec 64)
    (hq : InRange a n q ∨ InRegions (r.xT.outer.block 24) q) : ¬ InRegions r.cBk q := by
  rintro ⟨z, hz, hin⟩
  rcases hq with hq | ⟨y, hy, hin'⟩
  · exact BaseOk.rb_not_frame P (mem_ob (List.mem_append_right _ hz)) hin (BaseOk.tA_frame P (ha q hq))
  · obtain ⟨h1, h2, h3⟩ := outer_cBk P hy hz
    exact not_inRange_of_apart' h2 h3 h1 hin' hin

/-- **The push after a call into the runtime** from `dc` (RSP `R - 8`) to `d'`: its `RtPost` with
gifts `G` (table `t`'s frame bytes, which it does not take, or `ob`'s), the live blocks `A`
swapped for `B`, each of `B` old or handed out; `nb'` the push's blocks after. -/
theorem call (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb dc) (hr : rspOf dc = r.c.R - 8#64)
    {G Gr : BitVec 64 → Prop} (hrt : RtPostRel r.c.rt r.c.S σc σ' G Gr dc d') (hGr : ∀ p, Gr p → G p) (hk : Kept dc.dmem d'.dmem)
    (hG : ∀ p, G p → InRange r.tA 32 p ∨ InRegions r.ob p)
    (hGo : ∀ p, σ'.own p → G p → InRange r.tA 32 p → False)
    {A B nb' : List Region} (hls : LiveSwap σc σ' A B)
    (hA : ∀ y ∈ b.σ1.live, y ∉ r.ob → y ∉ A)
    (hnb : ∀ y, y ∈ nb' ↔ (y ∈ nb ∧ y ∉ A) ∨ y ∈ B)
    (hB : ∀ y ∈ B, y ∈ r.ob ∨ Handed r.c.S σc σ' (InRegions r.ob) dc d' y.1 y.2)
    (hdisj : Disjoint (r.oth ++ nb')) (hpos : ∀ y ∈ nb', 0 < y.2) (hhk : HoleKept dc d')
    (hGc : ∀ p, G p → ¬ InRegions r.cBk p) (hAc : ∀ y ∈ r.cBk, y ∉ A) :
    r.Push b σ' nb' d' := by
  have hla : LiveApart σ' d'.dmem := hrt.2.2.1
  have hlive : ∀ y, y ∈ σ'.live ↔ (y ∈ b.σ1.live ∧ y ∉ r.ob) ∨ y ∈ nb' := fun y ↦ by
    rw [hls y, H.live y, hnb y]
    constructor
    · rintro (⟨(⟨h1, h2⟩ | h1), h3⟩ | h4)
      · exact .inl ⟨h1, h2⟩
      · exact .inr (.inl ⟨h1, h3⟩)
      · exact .inr (.inr h4)
    · rintro (⟨h1, h2⟩ | ⟨h1, h3⟩ | h4)
      · exact .inl ⟨.inl ⟨h1, h2⟩, hA y h1 h2⟩
      · exact .inl ⟨.inr h1, h3⟩
      · exact .inr h4
  refine ⟨((ProverX64V3Clmul.KeccakGkr.Frame.trans H.frame
    (ProverX64V3Clmul.KeccakGkr.Frame.of_postRel hrt hGr)).mono (fun p hp ↦ ?_) fun _ h ↦ h).giftW (H.kept.trans hk)
    (fun p hp ↦ ?_) (fun p ho hp ↦ ?_), H.kept.trans hk, hlive, fun y hy ↦ ?_, hdisj, hpos, H.hole.trans hhk,
    fun y hy ↦ (hnb y).2 (.inl ⟨H.chunks y hy, hAc y hy⟩), fun p hp hn ↦ ?old, fun p hp hn ↦ ?fr⟩
  case old =>
    obtain ⟨n1, n2, n3⟩ := H.stable P hb hr (p := p)
      (.inr (let ⟨y, hy, hin⟩ := hp; ⟨y, H.chunks y hy, hin⟩))
    refine (hrt.2.2.2.1 p fun hc ↦ ?_).trans (H.old p hp hn)
    rcases hc with h | h | h | h
    · exact n1 h
    · exact n2 h
    · exact hGc p h hp
    · exact not_isNone_of_isSome n3 h
  case fr =>
    obtain ⟨n1, n2, n3⟩ := H.frame_stable P hb hr hp
    refine (hrt.2.2.2.1 p fun hc ↦ ?_).trans (H.fr p hp hn)
    rcases hc with h | h | h | h
    · exact n1 h
    · exact n2 h
    · rcases hG p h with h | ⟨y, hy, hin⟩
      · exact hn (.inr (.inl h))
      · exact BaseOk.rb_not_frame P (mem_ob hy) hin hp
    · exact not_isNone_of_isSome n3 h
  · rcases hp with h | h
    · exact h
    · exact .inl (.inl (RC.scratch_ret P hr h))
  · rcases hG p hp with h | h
    · exact .inl (pw_tA P h)
    · exact .inr h
  · rcases hG p hp with h | h
    · exact (hGo p ho hp h).elim
    · exact .inl h
  · rcases (hnb y).1 hy with ⟨hy1, -⟩ | hy1
    · exact (H.handed y hy1).imp_right fun hd ↦ handed_later hd (fun i hi ↦ hk _ (hd.1 i hi)) fun p hp ↦
        not_own_of_live hla ((hlive y).2 (.inr hy)) hp
    · refine (hB y hy1).imp_right fun hd ↦ ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
      obtain ⟨hsrc, hno, -⟩ := hd.2.2 i hi
      have hsrc' : b.σ1.own (y.1 + BitVec.ofNat 64 i) ∨
          (b.m1.dmem.get? (y.1 + BitVec.ofNat 64 i)).isNone ∨
          InRegions r.ob (y.1 + BitVec.ofNat 64 i) := by
        rcases hsrc with h | h | h
        · exact H.own0 h
        · exact .inr (.inl (isNone_of_kept H.kept h))
        · exact .inr (.inr h)
      refine ⟨hsrc', hno, fun hs ↦ ?_⟩
      obtain ⟨n1, n2, n3, -⟩ := hb.pw P (.inl ((hb.scratch_eq P).2 hs))
      rcases hsrc' with h | h | ⟨z, hz, hin⟩
      · exact n1 h
      · exact not_isNone_of_isSome n2 h
      · exact n3 ⟨z, mem_ob hz, hin⟩

/-- **The push after `malloc`'s block** `(p, n)`, appended to the table's blocks. -/
theorem malloc (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb dc)
    (hr : rspOf dc = r.c.R - 8#64) {p : BitVec 64} {n : Nat}
    (hrt : RtPost r.c.rt r.c.S σc σ' (fun _ ↦ False) dc d') (hk : Kept dc.dmem d'.dmem)
    (hd : Handed r.c.S σc σ' (fun _ ↦ False) dc d' p n) (hl : σ'.live = (p, n) :: σc.live)
    (hn : 0 < n) (hhk : HoleKept dc d') : r.Push b σ' (nb ++ [(p, n)]) d' := by
  have hla : LiveApart σ' d'.dmem := hrt.2.2.1
  have hpw : σ'.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := hla.2.1
  rw [hl, List.pairwise_cons] at hpw
  refine H.call P hb hr hrt (fun _ h ↦ h) hk (fun _ h ↦ h.elim) (fun _ _ h ↦ h.elim) (A := []) (B := [(p, n)])
    (fun y ↦ by rw [hl]; simp [or_comm]) (fun _ _ _ h ↦ by cases h) (fun y ↦ by simp)
    (fun y hy ↦ .inr (by
      rw [List.mem_singleton.1 hy]
      exact ⟨hd.1, hd.2.1, fun i hi ↦ ⟨(hd.2.2 i hi).1.imp_right (·.imp_right False.elim),
        (hd.2.2 i hi).2⟩⟩)) ⟨fun y hy ↦ ?_, ?_⟩ (fun y hy ↦ ?_) hhk (fun _ h ↦ h.elim)
    (fun _ _ h ↦ by cases h)
  · rw [← List.append_assoc] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact H.disj.1 y hy
    · rw [List.mem_singleton.1 hy]
      exact (hla.2.2 (p, n) (by rw [hl]; exact List.mem_cons_self)).2.1
  · rw [← List.append_assoc, List.pairwise_append]
    refine ⟨H.disj.2, List.pairwise_singleton _ _, fun a ha z hz ↦ ?_⟩
    rw [List.mem_singleton.1 hz]
    have hal : a ∈ σc.live := by
      rcases List.mem_append.1 ha with h | h
      · exact H.oth_live P hb h
      · exact H.mem_live h
    exact Hints.apart_symm (hpw.1 a hal)
  · rcases List.mem_append.1 hy with h | h
    · exact H.pos y h
    · rw [List.mem_singleton.1 h]; exact hn

/-- **The push after `grow_one` on the chunks' `Vec`** `o` (table `t`'s at the entry, its frame
bytes the `RawVec`): its block swapped for `h'`'s. -/
theorem grow (P : r.Loc) (hb : r.BaseOk b) {rest : List Region}
    (H : r.Push b σc (r.xT.outer.block 24 ++ rest) dc) (hr : rspOf dc = r.c.R - 8#64)
    {h' : VecHdr} {a : BitVec 64} {n : Nat} (ha : ∀ q, InRange a n q → InRange r.tA 32 q)
    (hrt : RtPostRel r.c.rt r.c.S σc σ' (fun q ↦ InRange a n q ∨ InRegions (r.xT.outer.block 24) q)
      (InRegions (r.xT.outer.block 24)) dc d') (hk : Kept dc.dmem d'.dmem)
    (hno : NotOwned σ' [(a, n)])
    (hl : σ'.live = h'.block 24 ++ (r.xT.outer.block 24).foldl List.erase σc.live)
    (hmv : Moved r.c.S σc σ' dc d' (r.xT.outer.block 24) (h'.block 24)) (hhk : HoleKept dc d') :
    r.Push b σ' (h'.block 24 ++ rest) d' := by
  have hla : LiveApart σ' d'.dmem := hrt.2.2.1
  have hob : ∀ y ∈ r.xT.outer.block 24, y ∈ r.ob := fun y hy ↦ List.mem_append_left _ hy
  have hnbP := (List.pairwise_append.1 H.disj.2).2.1
  have hsep : ∀ x ∈ r.xT.outer.block 24, ∀ y ∈ rest, x ≠ y := fun x hx y hy he ↦ by
    subst he
    have := apart_self_pos ((List.pairwise_append.1 hnbP).2.2 x hx x hy)
    have := H.pos x (List.mem_append_left _ hx)
    omega
  -- the live blocks after
  have hls : LiveSwap σc σ' (r.xT.outer.block 24) (h'.block 24) := fun y ↦ by
    rw [hl, List.mem_append]
    rcases block_cases r.xT.outer (by decide : 0 < 24) with he | ⟨he, hpos⟩ <;> rw [he]
    · simp only [List.foldl_nil, List.not_mem_nil]
      tauto
    · simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton]
      rw [mem_erase_iff H.liveApart.2.1 hpos]
      tauto
  have hpw : σ'.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := hla.2.1
  rw [hl, List.pairwise_append] at hpw
  have hmemL : ∀ z ∈ σc.live, z ∉ r.xT.outer.block 24 →
      z ∈ (r.xT.outer.block 24).foldl List.erase σc.live := fun z hz hn ↦ by
    rcases block_cases r.xT.outer (by decide : 0 < 24) with he | ⟨he, -⟩ <;> rw [he] at hn ⊢
    · exact hz
    · simp only [List.foldl_cons, List.foldl_nil]
      exact (List.mem_erase_of_ne fun h ↦ hn (by rw [h]; exact List.mem_singleton_self _)).2 hz
  have hold := List.pairwise_append.1 H.disj.2
  have hold2 := List.pairwise_append.1 hold.2.1
  have hpos' : ∀ y ∈ h'.block 24, 0 < y.2 := fun y hy ↦ by
    rcases block_cases h' (by decide : 0 < 24) with he | ⟨he, hpos⟩ <;> rw [he] at hy
    · cases hy
    · rw [List.mem_singleton.1 hy]; exact hpos
  refine H.call P hb hr hrt (fun _ h ↦ .inr h) hk (fun q hq ↦ hq.imp (ha q) fun ⟨y, hy, hin⟩ ↦ ⟨y, hob y hy, hin⟩)
    (fun q ho hq htA ↦ ?_) hls (fun y _ hy h ↦ hy (hob y h)) (fun y ↦ ?_) (fun y hy ↦ ?_)
    ⟨fun y hy ↦ ?_, ?_⟩ (fun y hy ↦ ?_) hhk
    (gift_cBk P ha) (fun y hy h ↦ by
      have h1 := apart_self_pos (outer_cBk P h hy).1
      have h2 := rb_pos (mem_ob (r := r) (List.mem_append_right _ hy))
      omega)
  · rcases hq with hq | ⟨y, hy, hin⟩
    · exact hno q ⟨_, List.mem_singleton_self _, hq⟩ ho
    · exact BaseOk.rb_not_frame P (mem_ob (hob y hy)) hin (BaseOk.tA_frame P htA)
  · simp only [List.mem_append]
    constructor
    · rintro (h | h)
      · exact .inr h
      · exact .inl ⟨.inr h, fun h' ↦ hsep y h' y h rfl⟩
    · rintro (⟨h | h, h2⟩ | h)
      · exact absurd h h2
      · exact .inr h
      · exact .inl h
  · rcases hmv with he | hall
    · exact .inl (hob y (he ▸ hy))
    · have hd := hall y hy
      exact .inr ⟨hd.1, hd.2.1, fun i hi ↦ ⟨(hd.2.2 i hi).1.imp_right
        (·.imp_right fun ⟨z, hz, hin⟩ ↦ ⟨z, hob z hz, hin⟩), (hd.2.2 i hi).2⟩⟩
  · rcases List.mem_append.1 hy with h | h
    · exact H.disj.1 y (List.mem_append_left _ h)
    · rcases List.mem_append.1 h with h | h
      · exact (hla.2.2 y (by rw [hl]; exact List.mem_append_left _ h)).2.1
      · exact H.disj.1 y (List.mem_append_right _ (List.mem_append_right _ h))
  · have hrestL : ∀ z ∈ rest, z ∈ (r.xT.outer.block 24).foldl List.erase σc.live :=
      fun z hz ↦ hmemL z (H.mem_live (List.mem_append_right _ hz)) fun h ↦ hsep z h z hz rfl
    have hothL : ∀ z ∈ r.oth, z ∈ (r.xT.outer.block 24).foldl List.erase σc.live :=
      fun z hz ↦ hmemL z (H.oth_live P hb hz) fun h ↦ oth_not_ob P hz (hob z h)
    refine List.pairwise_append.2 ⟨hold.1, List.pairwise_append.2 ⟨hpw.1, hold2.2.1,
      fun x hx z hz ↦ hpw.2.2 x hx z (hrestL z hz)⟩, fun x hx z hz ↦ ?_⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact Hints.apart_symm (hpw.2.2 z hz x (hothL x hx))
    · exact hold.2.2 x hx z (List.mem_append_right _ hz)
  · rcases List.mem_append.1 hy with h | h
    · exact hpos' y h
    · exact H.pos y (List.mem_append_right _ h)

end Push

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
