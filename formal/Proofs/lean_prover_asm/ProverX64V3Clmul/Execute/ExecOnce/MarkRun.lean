module

public import ProverX64V3Clmul.Execute.ExecOnce.PartsRun
public import ProverX64V3Clmul.Execute.ExecOnce.LoopFrees
public import ProverX64V3Clmul.Execute.ExecOnce.MarkModel
import ProverX64V3Clmul.Execute.ExecOnce.Steps3
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the streams numbered (931) to `pops` and `stream_of` dropped (1026)

- `ListsAt`, `ListsH`: the lists as the dispatch leaves them: their block, each its hints' pointer and count and its
  first id;
- `markP`: the marks' data at 931;
- `MarkedM`: the memory with `l` lists marked;
- `markH_931`: what `marks_all` asks, from the state at 931;
- `At1026`, `marks_1026`: every list marked, the loop's own buffers given back.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (noMark)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- The lists' block: `L` of 32 bytes. -/
def lsBlk (L : Nat) (lp : BitVec 64) : List Region := if L = 0 then [] else [(lp, 32 * L)]

/-- **The lists** at `lp`: list `l`'s hints at `lq l`, `ln l` of them, the first with id `fs l`. -/
def ListsAt (d : DataMem) (lp : BitVec 64) (L : Nat) (lq : Nat → BitVec 64) (ln fs : Nat → Nat) : Prop :=
  ∀ l < L, WordAt d (lp + BitVec.ofNat 64 (32 * l)) 8 (lq l).toNat ∧
    WordAt d (lp + BitVec.ofNat 64 (32 * l + 8)) 8 (ln l) ∧ WordAt d (lp + BitVec.ofNat 64 (32 * l + 16)) 8 (fs l)

/-- **The lists among the dispatch's other blocks** `E` with their fact `F`: the block, the lists' words, and the rest
`E'` with `G`. -/
structure ListsH (c : Call) (E : List Region) (F : DataMem → Prop) (lp : BitVec 64) (L : Nat) (lq : Nat → BitVec 64)
    (ln fs : Nat → Nat) (E' : List Region) (G : DataMem → Prop) : Prop where
  perm : E.Perm (lsBlk L lp ++ E')
  held : HeldM c E' G
  mem : ∀ d, F d → G d ∧ ListsAt d lp L lq ln fs
  lt : 32 * L < 2 ^ 64

/-- **The marks' data at 931.** An absent entry's count is not in memory: `0` here. -/
def markP (x : PCx) (H : StrHdr) (ss : List StrE) (ps hsv : List Nat) (lp : BitVec 64) (L : Nat) (ln fs : Nat → Nat) :
    MarkP where
  lp := lp
  hp := x.hp
  pp := H.p.ptr
  sp := H.s.ptr
  L := L
  n := hsv.length
  S := ss.length
  lcap := L
  hcap := x.K
  pcap := H.p.cap.toNat
  scap := H.s.cap.toNat
  ln := ln
  fs := fs
  y := fun j ↦ hsv.getD j 0
  ps := fun s ↦ ps.getD s 0
  ep := fun s ↦ (ss.getD s ("", 0, 0)).2.1
  el := fun s ↦ if (ss.getD s ("", 0, 0)).2.1 = 0 then 0 else (ss.getD s ("", 0, 0)).2.2

/-- The marks of the first `l` lists. -/
def MarksAt (q : MarkP) (l : Nat) (d : DataMem) : Prop :=
  ∀ j < l, j < q.L → ∃ v, MarkIs q j v ∧ WordAt d (q.lp + BitVec.ofNat 64 (32 * j + 24)) 4 v

/-- **The memory with `l` lists marked**: `M0`, the lists, their marks. -/
def MarkedM (M0 : DataMem → Prop) (q : MarkP) (lq : Nat → BitVec 64) (l : Nat) (d : DataMem) : Prop :=
  M0 d ∧ ListsAt d q.lp q.L lq q.ln q.fs ∧ MarksAt q l d

/-- What stays past the drops: the ids beside the rest `G`, the streams. -/
def KeptM [Kraken.Labels] (c : Call) (x : PCx) (H : StrHdr) (ss : List StrE) (hsv : List Nat)
    (G : DataMem → Prop) (d : DataMem) : Prop :=
  MIds (fun d ↦ SrcAt c d ∧ G d) x.hp hsv d ∧ StrsAt c d H.s.ptr ss

/-- **At 1026**: every list marked, `pops` and `stream_of` given back. -/
def At1026 [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 : Nat → BitVec 64) (x : PCx) (lp : BitVec 64)
    (L : Nat) (lq : Nat → BitVec 64) (ln fs : Nat → Nat) (E' : List Region) (G : DataMem → Prop)
      (st : MachineState) : Prop :=
  ∃ (H : StrHdr) (ss : List StrE) (ps : List Nat) (tm : String → Option Nat) (hsv : List Nat) (g : Nat → BitVec 64),
    StrOk c H ss ps tm ∧ PSt c x x.T H ss ps hsv ∧ hsv.length = x.K ∧ StrG H ss.length g ∧ HsG x x.T hsv.length g ∧
    (H.s.block 40 ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E'))).Nodup ∧
    HeldM c (H.s.block 40 ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E')))
      (MarkedM (KeptM c x H ss hsv G) (markP x H ss ps hsv lp L ln fs) lq L) ∧
    AtD k c D c1026 (PAft c g0 (H.s.block 40 ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E')))
      (MarkedM (KeptM c x H ss hsv G) (markP x H ss ps hsv lp L ln fs) lq L)) g st

end

public section

theorem lsBlk_pos {L : Nat} (h : 0 < L) (lp : BitVec 64) : lsBlk L lp = [(lp, 32 * L)] := by
  unfold lsBlk
  rw [ite_eq_right (Nat.ne_of_gt h)]

theorem mem_lsBlk {L : Nat} (h : 0 < L) (lp : BitVec 64) : (lp, 32 * L) ∈ lsBlk L lp := by
  rw [lsBlk_pos h]
  exact List.mem_singleton_self _

/-- A word is below `2 ^ 64`. -/
theorem word_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]
  exact wordOf_lt_pow _ _ 8

/-- **A held byte is off a block of the function's** that the held blocks do not have. -/
theorem held_off_fresh [Kraken.Labels] {c : Call} {bl B : List Region} {σ' : RtState} {d : MachineData}
    (hrt : c.fr.RtNow σ' bl d) {X : Region} (hX : X ∈ bl) (hB : ∀ Y ∈ B, Y ∈ bl ∧ X ≠ Y) {a : BitVec 64}
    (ha : Held c B a) : ¬ InRange X.1 X.2 a := fun hin ↦ by
  obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
  rcases ha with ⟨Y, hY, hy⟩ | ⟨b, n, hb, hy⟩
  · obtain ⟨h1, h2⟩ := hB Y hY
    exact Apart.not_inRange (rtNow_apart hrt hX h1 h2) (hrt.handed X hX).2.1 (hrt.handed Y h1).2.1 hi hy
  · obtain ⟨j, hj, e⟩ := SegRun.inRange_addr hy
    rcases hrt.heapish hX i hi with h | h
    · exact hb.2.2.2 j hj (e ▸ h)
    · have h1 := hb.1 j hj
      have h' : (c.m0.dmem.get? (X.1 + BitVec.ofNat 64 i)).isNone = true := h
      rw [← e, Option.isNone_iff_eq_none.mp h'] at h1
      exact absurd h1 (by decide)

/-- `stream_of`'s mask is a word. -/
theorem mask_lt [Kraken.Labels] {c : Call} {H : StrHdr} {bl0 : List Region} {σ' : RtState} {d : MachineData}
    (hrt : c.fr.RtNow σ' (H.blocks ++ bl0) d) : H.t.mask < 2 ^ 64 := by
  by_cases hm0 : H.t.mask = 0
  · omega
  · have hnw := (hrt.handed _ (mem_t (bl0 := bl0) (tab_block (ctrl := H.ctrl) hm0))).2.1
    unfold NoWrap HashTable.ctrlOff at hnw
    dsimp only at hnw
    omega

section
variable {q : MarkP} {l : Nat} {lq : Nat → BitVec 64} {d d' : DataMem} {c : Call} {bl : List Region}

/-- A word of a list, off list `l`'s mark, is kept. -/
theorem list_word (hL : 32 * q.L < 2 ^ 64) (hb : 0 < q.L → (q.lp, 32 * q.L) ∈ bl) (hl : l < q.L) {j o n v : Nat}
    (hj : j < q.L) (hon : o + n ≤ 32) (hoff : j ≠ l ∨ o + n ≤ 24)
    (hs : ∀ a, Held c bl a → ¬ InRange (q.lp + BitVec.ofNat 64 (32 * l + 24)) 4 a → d'.get? a = d.get? a)
    (hw : WordAt d (q.lp + BitVec.ofNat 64 (32 * j + o)) n v) :
    WordAt d' (q.lp + BitVec.ofNat 64 (32 * j + o)) n v :=
  word_same hw fun i hi ↦ hs _ (held_blk (X := (q.lp, 32 * q.L)) (hb (Nat.zero_lt_of_lt hj)) (o := 32 * j + o) (n := n)
    (by show _ ≤ 32 * q.L; omega) i hi) fun hin ↦ by
      obtain ⟨i', hi', e⟩ := SegRun.inRange_addr hin
      rw [addr_add, addr_add, BitVec.add_right_inj] at e
      have e' := ofNat_eq (by omega) (by omega) e
      clear e
      omega

/-- **The lists and their marks across list `l`'s mark.** -/
theorem lists_mark (hL : 32 * q.L < 2 ^ 64) (hb : 0 < q.L → (q.lp, 32 * q.L) ∈ bl) (hl : l < q.L) {v : Nat}
    (hv : MarkIs q l v) (h : ListsAt d q.lp q.L lq q.ln q.fs) (hm : MarksAt q l d)
    (hs : ∀ a, Held c bl a → ¬ InRange (q.lp + BitVec.ofNat 64 (32 * l + 24)) 4 a → d'.get? a = d.get? a)
    (hw : WordAt d' (q.lp + BitVec.ofNat 64 (32 * l + 24)) 4 v) :
    ListsAt d' q.lp q.L lq q.ln q.fs ∧ MarksAt q (l + 1) d' := by
  refine ⟨fun j hj ↦ ?_, fun j hj hjL ↦ ?_⟩
  · obtain ⟨h0, h8, h16⟩ := h j hj
    exact ⟨list_word (o := 0) hL hb hl hj (by decide) (.inr (by decide)) hs h0,
      list_word hL hb hl hj (by decide) (.inr (by decide)) hs h8,
      list_word hL hb hl hj (by decide) (.inr (by decide)) hs h16⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | rfl
    · obtain ⟨w, hw1, hw2⟩ := hm j h' hjL
      exact ⟨w, hw1, list_word hL hb hl (Nat.lt_trans h' hl) (by decide) (.inl (Nat.ne_of_lt h')) hs hw2⟩
    · exact ⟨v, hv, hw⟩

/-- The lists and their marks read only the lists' block. -/
theorem lists_held (hb : 0 < q.L → (q.lp, 32 * q.L) ∈ bl) :
    HeldM c bl fun d ↦ ListsAt d q.lp q.L lq q.ln q.fs ∧ MarksAt q l d := fun d d' hs h ↦ by
  have key : ∀ j < q.L, ∀ o n v, o + n ≤ 32 → WordAt d (q.lp + BitVec.ofNat 64 (32 * j + o)) n v →
      WordAt d' (q.lp + BitVec.ofNat 64 (32 * j + o)) n v := fun j hj o n v ho hw ↦
    word_same hw fun i hi ↦ hs _ (held_blk (X := (q.lp, 32 * q.L)) (hb (Nat.zero_lt_of_lt hj)) (o := 32 * j + o)
      (n := n) (by show _ ≤ 32 * q.L; omega) i hi)
  refine ⟨fun j hj ↦ ?_, fun j hj hjL ↦ ?_⟩
  · obtain ⟨h0, h8, h16⟩ := h.1 j hj
    exact ⟨key j hj 0 8 _ (by decide) h0, key j hj 8 8 _ (by decide) h8, key j hj 16 8 _ (by decide) h16⟩
  · obtain ⟨w, hw1, hw2⟩ := h.2 j hj hjL
    exact ⟨w, hw1, key j hjL 24 4 _ (by decide) hw2⟩

end

section
variable [Kraken.Labels] {c : Call} {x : PCx} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat}
  {tm : String → Option Nat} {lp : BitVec 64} {L : Nat} {lq : Nat → BitVec 64} {ln fs : Nat → Nat} {E' : List Region}
  {G : DataMem → Prop} {d : MachineData} {σ' : RtState}

/-- **What the marks' loop asks**, from the state at 931. -/
theorem markH_931 (he : Entry c) (hro : LoopRo c) (hO : StrOk c H ss ps tm) (hG : HeldM c E' G)
    (hnd : (H.blocks ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E'))).Nodup)
    (hrt : c.fr.RtNow σ' (H.blocks ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E'))) d) (hL : 32 * L < 2 ^ 64)
    (hK : 4 * x.K < 2 ^ 64) (hlen : hsv.length = x.K) (hids : ∀ v ∈ hsv, v = noMark ∨ v < ss.length)
    (hroom : ∀ l < L, fs l + ln l ≤ x.K)
    (hM : MarkedM (StrM c (MIds (fun d ↦ SrcAt c d ∧ G d) x.hp hsv) H ss ps) (markP x H ss ps hsv lp L ln fs) lq 0
      d.dmem) :
    MarkH c (H.blocks ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E'))) (markP x H ss ps hsv lp L ln fs)
      (MarkedM (StrM c (MIds (fun d ↦ SrcAt c d ∧ G d) x.hp hsv) H ss ps) (markP x H ss ps hsv lp L ln fs) lq) := by
  have hb : 0 < L → (lp, 32 * L) ∈ H.blocks ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E')) := fun h ↦
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (mem_lsBlk h lp)))
  have hh : 0 < hsv.length → (x.hp, 4 * x.K) ∈ hsBlk x.K x.hp := fun h ↦ mem_hsBlk (by omega)
  have hp : 0 < ss.length → (H.p.ptr, 8 * H.p.cap.toNat) ∈ H.p.block 8 := fun h ↦ by
    rw [vec_block h hO.pLe]
    exact List.mem_singleton_self _
  have hs : 0 < ss.length → (H.s.ptr, 40 * H.s.cap.toNat) ∈ H.s.block 40 := fun h ↦ by
    rw [vec_block h hO.sLe]
    exact List.mem_singleton_self _
  obtain ⟨-, nd2, dis1⟩ := List.nodup_append.mp hnd
  obtain ⟨-, nd3, dis2⟩ := List.nodup_append.mp nd2
  obtain ⟨-, -, dis3⟩ := List.nodup_append.mp nd3
  -- The fact beside the lists reads the other blocks only.
  have hM0 : HeldM c (H.blocks ++ (hsBlk x.K x.hp ++ E')) (StrM c (MIds (fun d ↦ SrcAt c d ∧ G d) x.hp hsv) H ss ps) :=
    fun d d' hs hd ↦ ⟨(held_and (held_and (srcAt_held he hro)
      (hG.mono fun _ hX ↦ List.mem_append_right _ (List.mem_append_right _ hX))) (idsAt_held (n := x.K)
        (fun h0 ↦ List.mem_append_right _ (List.mem_append_left _ (hh (List.length_pos_iff.mpr h0))))
        (Nat.le_of_eq hlen))) d d' hs hd.1, strAt_held hO d d' hs hd.2⟩
  have hsub : ∀ Y ∈ H.blocks ++ (hsBlk x.K x.hp ++ E'), Y ∈ H.blocks ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E')) :=
    fun Y hY ↦ (List.mem_append.mp hY).elim (List.mem_append_left _) fun hY ↦ List.mem_append_right _
      ((List.mem_append.mp hY).elim (List.mem_append_left _) fun hY ↦
        List.mem_append_right _ (List.mem_append_right _ hY))
  have hne : 0 < L → ∀ Y ∈ H.blocks ++ (hsBlk x.K x.hp ++ E'), (lp, 32 * L) ≠ Y := fun h0 Y hY e ↦ by
    have hm := mem_lsBlk h0 lp
    rcases List.mem_append.mp hY with hY | hY
    · exact dis1 Y hY _ (List.mem_append_right _ (List.mem_append_left _ hm)) e.symm
    · rcases List.mem_append.mp hY with hY | hY
      · exact dis2 Y hY _ (List.mem_append_left _ hm) e.symm
      · exact dis3 _ hm Y hY e
  have gps : ∀ s (h : s < ss.length), ps.getD s 0 = ps[s]'(by rw [hO.len]; exact h) := fun s h ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hO.len]; exact h), Option.getD_some]
  have gss : ∀ s (h : s < ss.length), ss.getD s ("", 0, 0) = ss[s] := fun s h ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  have gy : ∀ j (h : j < hsv.length), hsv.getD j 0 = hsv[j] := fun j h ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  have pw : ∀ s < ss.length, ∀ d, StrAt c d H ss ps →
      WordAt d (H.p.ptr + BitVec.ofNat 64 (8 * s)) 8 (ps.getD s 0) := fun s h d hd ↦ by
    rw [gps s h]
    exact hd.pop s (by rw [hO.len]; exact h)
  have ew : ∀ s < ss.length, ∀ d, StrAt c d H ss ps → (ss.getD s ("", 0, 0)).2.1 ≠ 0 →
      WordAt d (H.s.ptr + BitVec.ofNat 64 (40 * s + 24)) 8 (ss.getD s ("", 0, 0)).2.2 := fun s h d hd ↦ by
    rw [gss s h]
    exact (hd.str s h).2.2.1
  exact
    { lpB := hb
      hpB := fun h ↦ List.mem_append_right _ (List.mem_append_left _ (hh h))
      ppB := fun h ↦ mem_p (hp h)
      spB := fun h ↦ mem_s (hs h)
      hpNe := fun h e ↦ by
        by_cases h0 : 0 < L
        · exact hne h0 _ (List.mem_append_right _ (List.mem_append_left _ (hh h))) e
        · have h1 : hsv.length = x.K := hlen
          have h2 : 0 < hsv.length := h
          have h3 : 32 * L = 4 * x.K := congrArg Prod.snd e
          omega
      ppNe := fun h e ↦ by
        have h1 : 0 < ss.length := h
        have h2 := hO.pLe
        have h3 : 32 * L = 8 * H.p.cap.toNat := congrArg Prod.snd e
        exact hne (by omega) _ (mem_p (hp h)) e
      spNe := fun h e ↦ by
        have h1 : 0 < ss.length := h
        have h2 := hO.sLe
        have h3 : 32 * L = 40 * H.s.cap.toNat := congrArg Prod.snd e
        exact hne (by omega) _ (mem_s (hs h)) e
      lLe := Nat.le_refl _
      nLe := Nat.le_of_eq hlen
      pLe := hO.pLe
      sLe := hO.sLe
      lLt := hL
      hLt := hK
      SLt := hO.lt32
      room := fun l hl ↦ by
        show fs l + ln l ≤ hsv.length
        rw [hlen]
        exact hroom l hl
      held := fun l ↦ fun d d' hs hd ↦
        ⟨hM0 d d' (fun a ha ↦ hs a (ha.mono hsub)) hd.1,
          lists_held (q := markP x H ss ps hsv lp L ln fs) hb d d' hs hd.2⟩
      lst := fun l hl i d hd ↦ (hd.2.1 l hl).2
      ids := fun j hj i d hd ↦ by
        show WordAt d (x.hp + BitVec.ofNat 64 (4 * j)) 4 (hsv.getD j 0) ∧
          (hsv.getD j 0 = 4294967295 ∨ hsv.getD j 0 < ss.length)
        rw [gy j hj]
        exact ⟨hd.1.1.2 j hj, hids _ (List.getElem_mem _)⟩
      pop := fun s hs ↦ ⟨word_lt (pw s hs _ hM.1.2), fun i d hd ↦ pw s hs d hd.1.2⟩
      ent := fun s hs ↦ by
        refine ⟨?_, fun i d hd ↦ ⟨?_, fun hne ↦ ?_⟩⟩
        · show (if (ss.getD s ("", 0, 0)).2.1 = 0 then 0 else (ss.getD s ("", 0, 0)).2.2) < 2 ^ 64
          split
          · decide
          · rename_i h
            exact word_lt (ew s hs _ hM.1.2 h)
        · show WordAt d (H.s.ptr + BitVec.ofNat 64 (40 * s + 16)) 8 (ss.getD s ("", 0, 0)).2.1.toNat
          rw [gss s hs]
          exact (hd.1.2.str s hs).2.1
        · show WordAt d (H.s.ptr + BitVec.ofNat 64 (40 * s + 24)) 8
            (if (ss.getD s ("", 0, 0)).2.1 = 0 then 0 else (ss.getD s ("", 0, 0)).2.2)
          rw [ite_eq_right (show ¬ (ss.getD s ("", 0, 0)).2.1 = 0 from hne)]
          exact ew s hs d hd.1.2 hne
      mark := fun l hl v d d' hv hd hs hw ↦ by
        obtain ⟨h1, h2⟩ := lists_mark (q := markP x H ss ps hsv lp L ln fs) hL hb hl hv hd.2.1 hd.2.2 hs hw
        have h0 : 0 < L := Nat.zero_lt_of_lt hl
        refine ⟨hM0 d d' (fun a ha ↦ hs a (ha.mono hsub) fun hin ↦ ?_) hd.1, h1, h2⟩
        refine held_off_fresh hrt (hb h0) (fun Y hY ↦ ⟨hsub Y hY, hne h0 Y hY⟩) ha ?_
        obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
        have hl' : l < L := hl
        show InRange lp (32 * L) (lp + BitVec.ofNat 64 (32 * l + 24) + BitVec.ofNat 64 i)
        rw [addr_add]
        exact ProverX64V3Clmul.Hints.inRange_off0 (by omega) }

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {g0 : Nat → BitVec 64} {x : PCx} {E E' : List Region}
  {F G : DataMem → Prop} {lp : BitVec 64} {L : Nat} {lq : Nat → BitVec 64} {ln fs : Nat → Nat} {st : MachineState}

/-- **From 931 to 1026**: every list marked, `pops` and `stream_of` given back. -/
theorem marks_1026 (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hro : LoopRo c) (hfree : FreeSpec c.rt c.S)
    (hG0 : x.G0 = fun d ↦ SrcAt c d ∧ F d)
    (hids : ∀ q < x.T, ∀ s ∈ (x.part q).2.1, s = noMark ∨ s < (x.part q).1.length)
    (hlen : ((List.range x.T).map fun q ↦ (x.part q).2.1.length).sum = x.K) (hK : 4 * x.K < 2 ^ 64)
    (hL : ListsH c E F lp L lq ln fs E' G) (hroom : ∀ l < L, fs l + ln l ≤ x.K) (h34 : g0 34 = lp)
    (h45 : g0 45 = BitVec.ofNat 64 L) (h : At931 k c D g0 x E st) :
    Eventually (step1 Host.exe) (At1026 k c D g0 x lp L lq ln fs E' G) st := by
  obtain ⟨H, ss, ps, tm, hsv, g, hS, hst, hSG, hHs, hA⟩ := h
  have hP : PAft c g0 _ _ g st.data := hA.p
  obtain ⟨strs, pr, hm⟩ := hst.mod
  obtain ⟨m1, m2⟩ := model_ids hids x.T (Nat.le_refl _)
  rw [← hm] at m1 m2
  have m1 : hsv.length = x.K := m1.trans hlen
  have m2 : ∀ v ∈ hsv, v = noMark ∨ v < ss.length := fun v hv ↦ by
    have := m2 v hv
    rwa [List.length_map] at this
  have hper : (H.blocks ++ (hsBlk x.K x.hp ++ E)).Perm (H.blocks ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E'))) :=
    (hL.perm.append_left _).append_left _
  have hnd := hper.nodup_iff.mp hS.nd
  have hP1 := hP.perm (M' := MarkedM (StrM c (MIds (fun d ↦ SrcAt c d ∧ G d) x.hp hsv) H ss ps)
    (markP x H ss ps hsv lp L ln fs) lq 0) (fun _ ↦ hper.symm.mem_iff) fun d hd ↦ by
      obtain ⟨⟨hd1, hd2⟩, hd3⟩ := hd
      rw [hG0] at hd1
      obtain ⟨hF1, hF2⟩ := hL.mem d hd1.2
      exact ⟨⟨⟨⟨hd1.1, hF1⟩, hd2⟩, hd3⟩, hF2, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  obtain ⟨σ', hrt⟩ := hP1.rt
  have hMH := markH_931 he hro hS.ok hL.held hnd hrt hL.lt hK m1 m2 hroom hP1.mem
  refine (marks_all hp he hl hMH
    { g34 := (hP.ghosts 34 (by decide)).trans h34
      g45 := (hP.ghosts 45 (by decide)).trans h45
      g57 := hSG.g57
      g58 := hSG.g58
      g60 := hSG.g60
      g61 := hSG.g61
      g66 := hHs.g66
      g70 := hHs.g70 } { hA with p := hP1 }).bind fun s1 ⟨g1, k1, h1⟩ ↦ ?_
  have hO := hS.ok
  have hper2 : (H.blocks ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E'))).Perm (H.p.block 8 ++
      (HashTable.block 24 H.ctrl H.t.mask ++ (H.s.block 40 ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E'))))) :=
    List.perm_iff_count.mpr fun a ↦ by
      show (H.s.block 40 ++ (H.p.block 8 ++ HashTable.block 24 H.ctrl H.t.mask) ++ _).count a = _
      simp only [List.count_append]
      omega
  have hnd2 := hper2.nodup_iff.mp hnd
  obtain ⟨-, n2, d1⟩ := List.nodup_append.mp hnd2
  obtain ⟨-, n3, d2⟩ := List.nodup_append.mp n2
  have hP2 : PAft c g0 _ _ g1 s1.data := h1.p
  have hP3 := hP2.perm (fun _ ↦ hper2.symm.mem_iff) fun _ hd ↦ hd
  have hE' : ∀ X ∈ E', X ∈ H.s.block 40 ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E')) := fun X hX ↦
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hX))
  have hKept : HeldM c (H.s.block 40 ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E')))
      (MarkedM (KeptM c x H ss hsv G) (markP x H ss ps hsv lp L ln fs) lq L) := fun d d' hs hd ↦
    ⟨⟨(held_and (held_and (srcAt_held he hro) (hL.held.mono hE')) (idsAt_held (n := x.K)
        (fun h0 ↦ List.mem_append_right _ (List.mem_append_left _ (mem_hsBlk (by
          have := List.length_pos_iff.mpr h0
          omega)))) (Nat.le_of_eq m1))) d d' hs hd.1.1,
      (strs_held hO.sLe).mono (fun _ hX ↦ List.mem_append_left _ hX) d d' hs hd.1.2⟩,
      lists_held (q := markP x H ss ps hsv lp L ln fs) (fun h ↦ List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (mem_lsBlk h lp)))) d d' hs hd.2⟩
  refine (frees_step (v := H.p) hp he hl hfree ((k1 59 (by decide)).trans hSG.g59) ((k1 60 (by decide)).trans hSG.g60)
    ((k1 62 (by decide)).trans hSG.g62) ((k1 63 (by decide)).trans hSG.g63) (mask_lt hrt)
    (fun b hb hb' ↦ d1 b hb b hb' rfl) (fun b hb hb' ↦ d2 b hb b hb' rfl)
    ((hMH.held L).mono fun _ hX ↦ hper2.mem_iff.mp hX) (hKept.mono fun _ hX ↦ List.mem_append_right _ hX) hKept
    (fun _ hd ↦ ⟨⟨hd.1.1, hd.1.2.str⟩, hd.2⟩) (fun _ hd ↦ hd) { h1 with p := hP3 } hP3).mono fun s2 ⟨g2, k2, h2⟩ ↦ ?_
  have k' : ∀ j < 101, g2 j = g j := fun j hj ↦ (k2 j).trans (k1 j hj)
  exact ⟨H, ss, ps, tm, hsv, g2, hO, hst, m1, hSG.of fun q _ h ↦ k' q (Nat.lt_of_le_of_lt h (by decide)),
    hHs.of ((k' 67 (by decide)).trans hHs.g67) fun j _ h _ _ ↦ k' j (Nat.lt_of_le_of_lt h (by decide)), n3, hKept, h2⟩

#guard_axioms marks_1026

end

end ProverX64V3Clmul.Execute.ExecOnce
