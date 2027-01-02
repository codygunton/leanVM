module

public import ProverAsm.Whir.Rec.OpenFirst.PathKit
public import ProverAsm.Whir.Rec.OpenFirst.RowList
public import ProverAsm.Whir.Rec.OpenFirst.LocalZero
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: the list of the tokens, and the state in the loop over the levels

- `TokL`: the list, each token in a block of its own (`tokBs`). `TokL.keep`, `TokL.snoc`.
- `PathN`: the numbers and addresses of the loop over the levels. `PathAt`: the state in it, with the tokens `ts` so far and the known nodes `ks`. `PathAt.still`: after code that writes neither.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The tokens in the list at `tp`**: each has its block and its bytes. -/
def TokL (d : DataMem) (tp : BitVec 64) (ts : List (BitVec 64 × List UInt8)) : Prop := ∀ t (h : t < ts.length), TokAt d tp t ts[t].1 ts[t].2

/-- The tokens' blocks, the last one first. -/
def tokBs (ts : List (BitVec 64 × List UInt8)) : List (BitVec 64 × Nat) := (ts.map fun t ↦ (t.1, t.2.length)).reverse

/-- **The numbers of the loop over the levels.** The known nodes are in the block `sp` of `cS` bytes, the tree's `nl` kept nodes at `np`, the local tree's `fl` nodes at `lp`, and the `g` groups `gs` at `wp`. The tree has
`2 ^ h` leaves and is cut at level `c`; `n` leaves are opened with their groups. `pv` and `tag` are the words 7824 and 72. -/
structure PathN where
  (sp np lp wp pv tag : BitVec 64)
  (c h n g nl fl cS cN cL cG : Nat)
  gs : Nat → Nat

/-- The words of the frame that stay over the levels. -/
def PathN.words (P : PathN) : List (Nat × Nat) :=
  [(48, P.c), (72, P.tag.toNat), (120, P.fl), (168, P.lp.toNat), (192, (0 - 8#64 - P.sp).toNat), (200, P.wp.toNat), (208, P.np.toNat), (216, P.nl), (248, P.g), (440, 2 * P.n), (520, 2 * 2 ^ P.h), (528, P.h),
    (872, 2 * 2 ^ P.h / 2 ^ P.c), (7824, P.pv.toNat)]

def pathO : List Nat := [48, 72, 120, 168, 192, 200, 208, 216, 248, 440, 520, 528, 872, 7824]

/-- The ranges of the frame that the loop writes. -/
def pathL : List (Nat × Nat) := [(0, 8), (16, 24), (40, 48), (96, 104), (128, 136), (176, 184), (192, 200), (216, 232), (360, 368), (440, 448), (520, 536), (560, 568), (872, 880), (1168, 1192)]

/-- **The state in the loop over the levels.** The held blocks are the tokens', the list's, the known nodes' and `own1`, which stay as they are in the state `mS`; `ex` are blocks that are not in the list yet. RSP is `f` below the entry's. -/
structure PathAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (own1 : List (BitVec 64 × Nat)) (P : PathN) (mS : MachineData) (f : Nat) (ex : List (BitVec 64 × Nat)) (σ' : RtState) (tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (ks : List Nat) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines (ex ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)) m
  frame : FrSame m0 recFrame (recFrame + 8 + 8) pathL mS.dmem m.dmem
  same : OwnSame ((ps, proverStateBytes) :: own1) mS.dmem m.dmem
  words : ∀ p ∈ P.words, FrWord m0 p.1 p.2 m
  toks : TokL m.dmem tp ts
  cap : FrWord m0 1168 tc m
  ptr : FrWord m0 1176 tp.toNat m
  len : FrWord m0 1184 ts.length m
  le : ts.length ≤ tc
  nums : Has ks.length (fun i ↦ ks.getD i 0) P.sp m
  r14 : reg m .r14 = reg mS .r14

end

public section

theorem mem_tokBs {ts : List (BitVec 64 × List UInt8)} {x : BitVec 64 × Nat} : x ∈ tokBs ts ↔ ∃ t ∈ ts, x = (t.1, t.2.length) := by simp [tokBs, eq_comm]

theorem tokBs_snoc (ts : List (BitVec 64 × List UInt8)) (t : BitVec 64 × List UInt8) : tokBs (ts ++ [t]) = (t.1, t.2.length) :: tokBs ts := by simp [tokBs]

theorem PathN.mem {P : PathN} {p : Nat × Nat} (h : p ∈ P.words) : p.1 ∈ pathO := by
  have : P.words.map (·.1) = pathO := rfl
  exact this ▸ List.mem_map_of_mem h

/-- The list in a later memory. -/
theorem TokL.keep {d d' : DataMem} {tp tp' : BitVec 64} {ts : List (BitVec 64 × List UInt8)} (h : TokL d tp ts) (h1 : ∀ i < 24 * ts.length, d'.get? (tp' + BitVec.ofNat 64 i) = d.get? (tp + BitVec.ofNat 64 i))
    (h2 : ∀ x ∈ tokBs ts, ∀ q, InRange x.1 x.2 q → d'.get? q = d.get? q) : TokL d' tp' ts := fun t ht ↦ by
  obtain ⟨w1, w2, w3, w4⟩ := h t ht
  have e : ∀ {o v : Nat}, o + 8 ≤ 24 * ts.length → ProverAsm.Runtime.WordAt d (tp + BitVec.ofNat 64 o) 8 v → ProverAsm.Runtime.WordAt d' (tp' + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ by
    have hb : ∀ j < 8, d'.get? (tp' + BitVec.ofNat 64 o + BitVec.ofNat 64 j) = d.get? (tp + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [HeapWalk.shift_add, HeapWalk.shift_add]
      exact h1 _ (by omega)
    exact ⟨fun j hj ↦ by rw [hb j hj]; exact hw.1 j hj, (word_moved hb).trans hw.2⟩
  refine ⟨e (by omega) w1, e (by omega) w2, e (by omega) w3, fun i hi ↦ ?_⟩
  rw [← w4 i hi]
  exact h2 _ (mem_tokBs.mpr ⟨_, List.getElem_mem ht, rfl⟩) _ (inRange_lt' hi)

/-- One more token. -/
theorem TokL.snoc {d : DataMem} {tp : BitVec 64} {ts : List (BitVec 64 × List UInt8)} {t : BitVec 64 × List UInt8} (h : TokL d tp ts) (ht : TokAt d tp ts.length t.1 t.2) : TokL d tp (ts ++ [t]) := fun j hj ↦ by
  rw [List.length_append, List.length_singleton] at hj
  by_cases e : j < ts.length
  · rw [List.getElem_append_left e]
    exact h j e
  · obtain rfl : j = ts.length := by omega
    simpa using ht

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mS m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {P : PathN} {tp : BitVec 64} {tc : Nat} {ts : List (BitVec 64 × List UInt8)} {ks : List Nat} {L : List (Nat × Nat)} {ex ex' : List (BitVec 64 × Nat)} {f f' : Nat}

local notation "Path'" => PathAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS

theorem PathAt.word (h : Path' f ex σ' tp tc ts ks m) {p : Nat × Nat} (i : Nat) (hi : P.words[i]? = some p) : FrWord m0 p.1 p.2 m := h.words p (List.mem_of_getElem? hi)

/-- The blocks that the state holds. -/
theorem PathAt.mem (h : Path' f ex σ' tp tc ts ks m) : (tp, 24 * tc) ∈ ex ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1) ∧ (P.sp, P.cS) ∈ ex ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1) ∧
    (∀ b ∈ own1, b ∈ ex ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)) ∧ (ex ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)).Nodup :=
  ⟨by simp, by simp, fun b hb ↦ by simp [hb], own_nodup h.kept.own h.kept.la⟩

/-- **After code that writes no block that is held**, and of the frame only the ranges `L`. -/
theorem PathAt.still (h : Path' f ex σ' tp tc ts ks m) (hk : CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ2 lines (ex' ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)) m')
    (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem) (hs : OwnSame ((ps, proverStateBytes) :: (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)) m.dmem m'.dmem)
    (hL : (within L pathL && ((1168 :: 1176 :: 1184 :: pathO).all fun o ↦ clear L o && Nat.ble (o + 8) 7832)) = true) (hc : 8 * ks.length ≤ P.cS) (h14 : reg m' .r14 = reg m .r14) : Path' f' ex' σ2 tp tc ts ks m' := by
  rw [Bool.and_eq_true] at hL
  have m1 : (tp, 24 * tc) ∈ tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1 := by simp
  have m2 : (P.sp, P.cS) ∈ tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1 := by simp
  have m3 : ∀ b ∈ own1, b ∈ tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1 := fun b hb ↦ by simp [hb]
  have w : ∀ {o v : Nat}, o ∈ 1168 :: 1176 :: 1184 :: pathO → FrWord m0 o v m → FrWord m0 o v m' := fun ho hw ↦ by
    have := List.all_eq_true.mp hL.2 _ ho
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact hf.frWord hw this.1 this.2
  have hle := h.le
  exact {
    kept := hk
    frame := (h.frame.trans hf).mono (List.all_eq_true.mpr fun r hr ↦ (List.mem_append.mp hr).elim (fun hr ↦ Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, hr, by simp⟩))) fun hr ↦ List.all_eq_true.mp hL.1 r hr)
    same := h.same.trans (hs.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (m3 b hb))
    words := fun p hp ↦ w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (PathN.mem hp)))) (h.words p hp)
    toks := h.toks.keep (fun i hi ↦ hs _ (List.mem_cons_of_mem _ m1) _ (inRange_lt' (by show i < 24 * tc; omega))) fun x hx q hq ↦ hs x (List.mem_cons_of_mem _ (List.mem_append_left _ hx)) q hq
    cap := w (by simp) h.cap
    ptr := w (by simp) h.ptr
    len := w (by simp) h.len
    le := h.le
    nums := h.nums.same fun i hi ↦ hs _ (List.mem_cons_of_mem _ m2) _ (inRange_lt (by show i < P.cS; omega))
    r14 := h14.trans h.r14 }

/-- **The leaf of a walk that writes only the frame's ranges `lim`.** -/
theorem PathAt.leaf {es : List (BitVec 64 × Nat)} {A : Cut2} {g : Nat → BitVec 64} {k : Nat} {st st' : MachineState} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8)
    (h : Path' recFrame ex σ' tp tc ts ks st.data) (hS : recFrame + 8 ≤ S) (hc : 8 * ks.length ≤ P.cS) (hA : Mid8At m0 es A g) (hE : Extra S m0 st.data es)
    (hO : InOwn (ex ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)) es) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = recFrame + 8)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true) (hL : (within (frOf lim) pathL && ((1168 :: 1176 :: 1184 :: pathO).all fun o ↦ clear (frOf lim) o && Nat.ble (o + 8) 7832)) = true)
    (hL' : within (frOf lim) (frOf lim) = true) (hlim : AllOf (fun p ↦ p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) lim) (h14 : lf.S.reg .r14 = some (.reg .r14) := by rfl) :
    Path' f' ex σ' tp tc ts ks st'.data ∧ FrSame m0 recFrame (recFrame + 8 + 8) (frOf lim) st.data.dmem st'.data.dmem ∧
      OwnSame ((ps, proverStateBytes) :: (ex ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1))) st.data.dmem st'.data.dmem := by
  obtain ⟨hM, -⟩ := mid_leaf8 (f' := f') (o := o) (lim := lim) (L := frOf lim) (R := (ps, proverStateBytes) :: (ex ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1))) H hAr (Mid.start h.kept) hS hA hE hO (fun b hb ↦ List.mem_cons.mp hb) hl hsp ho hw hL'
    (allOf_of_forall fun p hp ↦ .inl (mem_of_allOf hlim hp)) h14
  exact ⟨h.still hM.kept hM.frame (hM.same.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hb)) hL hc hM.r14, hM.frame, hM.same⟩

end

end

end ProverAsm.Whir.Rec.OpenFirst
