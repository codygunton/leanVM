module

public import ProverX64V3Clmul.Runtime.Witness.Joint.WriterStart
public import ProverAsm.Layout.X64.Build.S3.PadRun
import ProverAsm.Runtime.LibcWitness.HeapAlloc
import ProverAsm.Layout.X64.Build.Start
import ProverAsm.Heavy

/-!
# The memory of a state at the committed writer's start (x86-64)

The machine of a state at directive 1856 of `prove_execution` (`mU`), made from the start at 118 in `WriterStart.lean`, with a pool of two threads.

- `blks`: the blocks that `build` has there, handed out by the model allocator from the start's bump on: `g_powers`' word, the two arrays of `Vec`s, the windows, the stack of `2 ^ 15` words, the 36 output and 27 input words' buffers, the padding lanes.
- `gU`: the cut's ghosts. `frameE`: the frame's words, those of `c1856`, at their values under `gU`.
- `dU`: the data memory. The bytes that differ from the start's were the runtime's at the start, or are the frame's (`changedU`).
- `pastU`: the runtime and the pool, from the start. `bufU`: the model's buffers and windows.

**What it does not show**: that a run from the start comes to this state.
-/

namespace ProverAsm.Witness.WriterCut

open NativeRustcX64 NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE own2)
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll get?_storeAll_out mapped_of w z noWrap_of)
open ProverAsm.Witness.LayoutBuild (rsp length_ws usz_ws wordAt_ws wordOf_ws inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.LaterCall (σL dL bufs own_sub HeapOk heapL dL_some dL_get)
open ProverAsm.Witness.ColdFill
open ProverAsm.Witness.WriterStart
open ProverAsm.Model.Witness.Columns
open XmssAsm.Witness (HoldsAt)
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.S3

set_option maxRecDepth 100000

@[expose] public section

/-! ## The blocks that `build` has -/

/-- The blocks' sizes in the order of their allocation: `g_powers`' one word, the arrays of the output and the input words' `Vec`s, the
windows, the stack, the 36 output and 27 input words' buffers, the padding lanes. -/
def sizes : List Nat := [8, 864, 648, 3360, 262144] ++ List.replicate 63 4096 ++ [204800]

/-- The blocks that the allocator hands out from the bump `h`, each with its start. -/
def places : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | h, n :: l => (h, n) :: places (bumpNext h n) l

/-- The bump after them. -/
def after : Nat → List Nat → Nat
  | h, [] => h
  | h, n :: l => after (bumpNext h n) l

/-- The blocks. -/
def blks : List (Nat × Nat) := places 0x10100750 sizes

/-- The address of block `i`. -/
def adr (i : Nat) : Nat := (blks.getD i (0, 0)).1 + 16

/-- The bump at the cut. -/
def hU : Nat := after 0x10100750 sizes

/-- The runtime's state at the cut: `σL` with the blocks handed out. -/
def grants : Nat → RtState → List Nat → RtState
  | _, σ, [] => σ
  | h, σ, n :: l => grants (bumpNext h n) (grant σ (BitVec.ofNat 64 (h + 16)) n) l

/-- The runtime's state at the cut. -/
def σU : RtState := grants 0x10100750 σL sizes

/-- The model's buffers' addresses. -/
def baU : BufAddrs := ⟨BitVec.ofNat 64 (adr 4), fun i ↦ BitVec.ofNat 64 (adr (5 + i)), fun i ↦ BitVec.ofNat 64 (adr (41 + i))⟩

/-- The windows at the cut. -/
def winsU : Array Win := spareWindows (winsV 512 winsK) (winsK.getD 5 Win.empty) 512

/-- A window's two words. -/
def winWs (W : Win) : List Nat := [(baU.at W.buf + BitVec.ofNat 64 (8 * W.off)).toNat, W.len]

/-- The padding block's lanes. -/
def lane (i : Nat) : Nat := ((ProverAsm.Model.KeccakGkr.Witness.blockLanesInto 12 #[] none ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col i).toNat

/-- What the blocks hold. -/
def contents : List Ent :=
  [(BitVec.ofNat 64 (adr 0), 8, [1].flatMap w),
    (BitVec.ofNat 64 (adr 1), 864, ((List.range 36).flatMap fun i ↦ [512, adr (5 + i), 512]).flatMap w),
    (BitVec.ofNat 64 (adr 2), 648, ((List.range 27).flatMap fun i ↦ [512, adr (41 + i), 512]).flatMap w),
    (BitVec.ofNat 64 (adr 3), 3360, (winsU.toList.flatMap winWs).flatMap w),
    (BitVec.ofNat 64 (adr 68), 204800, ((List.range 25600).map lane).flatMap w)]

/-- The heap's words with the bump `b`. -/
def heapE (b : Nat) : List Ent := (bumpW, 8, [b].flatMap w) :: blks.map (fun b ↦ (BitVec.ofNat 64 (b.1 + 8), 8, [b.2].flatMap w)) ++ contents

theorem win_ok : winsU.size = 210 ∧ ∀ c, (winsU.getD c Win.empty).len ≤ 32768 := by
  have h0 : winsK.size = 210 := by decide +kernel
  have h5 : (winsK.getD 5 Win.empty).len = 32768 ∧ ∀ c, (winsK.getD c Win.empty).len ≤ 32768 := by
    refine ⟨by decide +kernel, fun c ↦ ?_⟩
    by_cases hc : c < 210
    · exact (by decide +kernel : ∀ c < 210, (winsK.getD c Win.empty).len ≤ 32768) c hc
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      exact Nat.zero_le _
  have hV : (winsV 512 winsK).size = 210 ∧ ∀ c, ((winsV 512 winsK).getD c Win.empty).len ≤ 32768 := by
    refine ⟨(winsV_size _ _).trans h0, fun c ↦ ?_⟩
    rw [winsV_getD _ _ h0]
    split_ifs
    · exact Nat.zero_le _
    · exact (by decide : 512 ≤ 32768)
    · exact (by decide : 512 ≤ 32768)
    · exact h5.2 c
  have hK : ∀ k, (S3.winsK 512 (winsK.getD 5 Win.empty) (winsV 512 winsK) k).size = 210 ∧
      ∀ c, ((S3.winsK 512 (winsK.getD 5 Win.empty) (winsV 512 winsK) k).getD c Win.empty).len ≤ 32768 := fun k ↦ by
    induction k with
    | zero => unfold S3.winsK; rw [Nat.fold_zero]; exact hV
    | succ k ih =>
      rw [winsK_succ]
      refine ⟨by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact ih.1, fun c ↦ ?_⟩
      have := ih.2 c
      rw [Array.getD_eq_getD_getElem?] at this ⊢
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      split_ifs
      · exact (by decide : 512 ≤ 32768)
      · exact Nat.zero_le _
      · exact this
  have := hK (nSp 512 (winsK.getD 5 Win.empty))
  rw [winsK_all] at this
  exact this

theorem winWs_len : (winsU.toList.flatMap winWs).length = 420 := by
  rw [List.length_flatMap, show (fun W ↦ (winWs W).length) = fun _ ↦ 2 from rfl, List.map_const', List.sum_replicate, Array.length_toList, win_ok.1]
  rfl

theorem contents_len : ∀ e ∈ contents, e.2.2.length = e.2.1 := by
  simp only [contents, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, length_ws, List.length_map, List.length_range, winWs_len]
  decide +kernel

theorem heapE_len (b : Nat) : ∀ e ∈ heapE b, e.2.2.length = e.2.1 := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_cons.1 he with rfl | he
    · simp only [length_ws]; rfl
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
      simp only [length_ws]; rfl
  · exact contents_len e he

theorem grants_own {q : BitVec 64} : ∀ (l : List Nat) (h : Nat) (σ : RtState), (grants h σ l).own q → σ.own q
  | [], _, _, h => h
  | _ :: l, _, _, h => (grants_own l _ _ h).1

theorem grants_live : ∀ (l : List Nat) (h : Nat) (σ : RtState) (x : BitVec 64 × Nat),
    x ∈ (grants h σ l).live ↔ x ∈ σ.live ∨ ∃ y ∈ places h l, x = (BitVec.ofNat 64 (y.1 + 16), y.2)
  | [], _, _, _ => by simp [grants, places]
  | n :: l, h, σ, x => by
    rw [show grants h σ (n :: l) = grants (bumpNext h n) (grant σ (BitVec.ofNat 64 (h + 16)) n) l from rfl, grants_live l]
    simp only [grant, places, List.mem_cons, exists_eq_or_imp]
    tauto

theorem grants_threads : ∀ (l : List Nat) (h : Nat) (σ : RtState), (grants h σ l).tls = σ.tls ∧ (grants h σ l).thr = σ.thr
  | [], _, _ => ⟨rfl, rfl⟩
  | _ :: l, _, _ => grants_threads l _ _

theorem blks_at : ∀ x ∈ blks, 0x10100750 ≤ x.1 ∧ x.1 + 16 + x.2 ≤ hU ∧ 0 < x.2 ∧ (x.1 + 16) % 16 = 0 := by decide +kernel

theorem hU_le : hU ≤ 0x1fffffe0 := by decide +kernel

/-! ## The frame -/

/-- The cut's words in the frame. -/
def frameWr : List NativeRustcX64.Write := c1856.words.filter fun x ↦ x.r == 0

variable [Host] [End] (G C : Label → Nat) (k : Nat)

/-- `IN_TASK`'s byte. -/
def itW : BitVec 64 := tbP + addrOf inTaskDtpoffLabel

/-- The ghosts of the cut. -/
noncomputable def gU (j : Nat) : BitVec 64 :=
  if j = 21 ∨ 24 ≤ j ∧ j < 56 then (sv ProverAsm.Layout.X64.Build.σ0 j).eval (c0.envAt k (startG itW (mK G C)) (mK G C))
  else if 101 ≤ j ∧ j < 137 then baU.words (j - 101)
  else if 137 ≤ j ∧ j < 164 then baU.inputs (j - 137)
  else match j with
  | 22 => BitVec.ofNat 64 (adr 0)
  | 23 => tbP
  | 84 => BitVec.ofNat 64 (wordOf (dK G C) (addrOf topologyLabel) 8)
  | 85 => BitVec.ofNat 64 (wordOf (dK G C) (addrOf topologyLabel + 8#64) 8)
  | 87 => addrOf ".LCPI325_0"
  | 91 => pubW (mK G C)
  | 93 => 9
  | 94 => 32768
  | 95 => baU.q
  | 96 => 512
  | 98 => BitVec.ofNat 64 (adr 1)
  | 99 => BitVec.ofNat 64 (adr 2)
  | 100 => NativeRustcX64.UnOp.apply .ctz .W64 ((sv ProverAsm.Layout.X64.Build.σ0 24).eval (c0.envAt k (startG itW (mK G C)) (mK G C)))
  | 165 => addrOf ".LCPI325_1"
  | 173 => BitVec.ofNat 64 (adr 3)
  | 204 => baU.q
  | 205 => (sv ProverAsm.Layout.X64.Build.σ0 29).eval (c0.envAt k (startG itW (mK G C)) (mK G C))
  | 206 => 25600
  | 207 => BitVec.ofNat 64 (adr 68)
  | 208 => 25600
  | 209 => BitVec.ofNat 64 (adr 68)
  | 211 => BitVec.ofNat 64 (adr 68)
  | 212 => 512
  | 213 => 1
  | 214 => 9
  | _ => startG itW (mK G C) j

/-- The frame's words. -/
noncomputable def frameE : List Ent := frameWr.map fun x ↦ (BitVec.ofNat 64 (0xFFFF8 + x.off), 8, [(x.v.eval (c1856.envAt k (gU G C k) (mK G C))).toNat].flatMap w)

/-- What is stored. -/
noncomputable def entsU (b : Nat) : List Ent := heapE b ++ frameE G C k

/-- The data memory with the bump `b`. -/
@[irreducible] noncomputable def dU (b : Nat) : DataMem := storeAll (dK G C) (entsU G C k b)

theorem entsU_len (b : Nat) : ∀ e ∈ entsU G C k b, e.2.2.length = e.2.1 := fun e he ↦ by
  rcases List.mem_append.1 he with he | he
  · exact heapE_len b e he
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
    simp only [length_ws]; rfl

/-- The entries' places. -/
def layU : List (BitVec 64 × Nat) := (bumpW, 8) :: blks.map (fun b ↦ (BitVec.ofNat 64 (b.1 + 8), 8)) ++
  [(BitVec.ofNat 64 (adr 0), 8), (BitVec.ofNat 64 (adr 1), 864), (BitVec.ofNat 64 (adr 2), 648), (BitVec.ofNat 64 (adr 3), 3360), (BitVec.ofNat 64 (adr 68), 204800)] ++
  frameWr.map fun x ↦ (BitVec.ofNat 64 (0xFFFF8 + x.off), 8)

theorem layU_eq (b : Nat) : (entsU G C k b).map (fun e ↦ (e.1, e.2.1)) = layU := by
  simp only [entsU, heapE, frameE, layU, contents, List.map_append, List.map_cons, List.map_map, List.map_nil]
  rfl

omit [Host] [End] in
theorem layOkU : LayOk layU := by decide +kernel

omit [Host] [End] in
theorem layU_at : ∀ r ∈ layU, r.1 = bumpW ∧ r.2 = 8 ∨ 0x10100750 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ hU ∨ 0xFFFF8 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x100B48 := by decide +kernel

/-! ## The memory -/

section
variable {G C : Label → Nat} {k : Nat} {q : BitVec 64} {b : Nat}

theorem holdU {e : Ent} (he : e ∈ entsU G C k b) : HoldsAt (dU G C k b) e.1 e.2.2 := by
  unfold dU
  exact holdsAt_storeAll _ _ (entsU_len G C k b) (layU_eq G C k b ▸ layOkU) e he

/-- **Outside the stored bytes the memory is the start's.** -/
theorem outU (h : ∀ r ∈ layU, ¬ InRange r.1 r.2 q) : (dU G C k b).get? q = (dK G C).get? q := by
  unfold dU
  refine get?_storeAll_out q _ _ fun e he i hi hq ↦ ?_
  rw [entsU_len G C k b e he] at hi
  exact h (e.1, e.2.1) (layU_eq G C k b ▸ List.mem_map.2 ⟨e, he, rfl⟩) (hq ▸ ProverAsm.Runtime.inRange_add hi)

omit [Host] [End] in
/-- A stored byte is in the bump's word, in the heap past the start's bump or in the frame. -/
theorem layU_where {r : BitVec 64 × Nat} (hr : r ∈ layU) (hq : InRange r.1 r.2 q) :
    0x10000000 ≤ q.toNat ∧ q.toNat < 0x10000008 ∨ 0x10100750 ≤ q.toNat ∧ q.toNat < hU ∨ 0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48 := by
  have hb := inRange_bound rfl hq (layOkU.1 r hr)
  rcases layU_at r hr with ⟨h1, h2⟩ | h | h
  · rw [h1, h2, show bumpW.toNat = 0x10000000 from rfl] at hb
    exact .inl ⟨hb.1, hb.2⟩
  · exact .inr (.inl ⟨by omega, by omega⟩)
  · exact .inr (.inr ⟨by omega, by omega⟩)

theorem sameU (h1 : ¬ (0x10000000 ≤ q.toNat ∧ q.toNat < 0x10000008)) (h2 : ¬ (0x10100750 ≤ q.toNat ∧ q.toNat < hU)) (h3 : ¬ (0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48)) :
    (dU G C k b).get? q = (dK G C).get? q :=
  outU fun _ hr hq ↦ (layU_where hr hq).elim h1 fun h ↦ h.elim h2 h3

/-- A byte of an entry is mapped. -/
theorem layU_some {r : BitVec 64 × Nat} (hr : r ∈ layU) (hq : InRange r.1 r.2 q) : ((dU G C k b).get? q).isSome := by
  rw [← layU_eq G C k b] at hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Layout.X64.Build.inRange_eq hq
  have hl := entsU_len G C k b e he
  rw [holdU he i (by omega)]
  rfl

theorem keptU : Kept (dK G C) (dU G C k b) := fun q hq ↦ by
  by_cases h : ∃ r ∈ layU, InRange r.1 r.2 q
  · obtain ⟨r, hr, hq⟩ := h
    exact layU_some hr hq
  · rw [outU fun r hr hx ↦ h ⟨r, hr, hx⟩]
    exact hq

/-- **The bump's word is all that the bump changes.** -/
theorem same_bumpU {b' : Nat} (h : ¬ (0x10000000 ≤ q.toNat ∧ q.toNat < 0x10000008)) : (dU G C k b).get? q = (dU G C k b').get? q := by
  by_cases hr : ∃ r ∈ layU, InRange r.1 r.2 q
  · obtain ⟨r, hr, hq⟩ := hr
    have hr' := hr
    rw [← layU_eq G C k b] at hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    have he' : e ∈ entsU G C k b' := by
      rcases List.mem_append.1 he with h1 | h1
      · rcases List.mem_append.1 h1 with h1 | h1
        · rcases List.mem_cons.1 h1 with rfl | h1
          · have := inRange_bound rfl hq (layOkU.1 _ hr')
            exact absurd this h
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ h1))
        · exact List.mem_append_left _ (List.mem_append_right _ h1)
      · exact List.mem_append_right _ h1
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Layout.X64.Build.inRange_eq hq
    have hl := entsU_len G C k b e he
    rw [holdU he i (by omega), holdU he' i (by omega)]
  · rw [outU fun r hr' hx ↦ hr ⟨r, hr', hx⟩, outU fun r hr' hx ↦ hr ⟨r, hr', hx⟩]

theorem someU (h : q.toNat < 0x40001000) : ((dU G C k b).get? q).isSome := keptU q (someK h)

theorem bumpU (hb : b < 2 ^ 64) : WordAt (dU G C k b) bumpW 8 b :=
  wordAt_ws (holdU (e := (bumpW, 8, [b].flatMap w)) (List.mem_append_left _ List.mem_cons_self)) 0 b (by exact Nat.zero_lt_one) (by exact (by decide : bumpW = bumpW + BitVec.ofNat 64 (8 * 0))) rfl hb

theorem sizeU {x : Nat × Nat} (hx : x ∈ blks) (hb : x.2 < 2 ^ 64) : WordAt (dU G C k b) (BitVec.ofNat 64 (x.1 + 8)) 8 x.2 :=
  wordAt_ws (holdU (e := (BitVec.ofNat 64 (x.1 + 8), 8, [x.2].flatMap w)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hx, rfl⟩))))) 0 x.2
    (by exact Nat.zero_lt_one) (by exact (BitVec.add_zero _).symm) rfl hb

end

/-! ## The runtime -/

section
variable {G C : Label → Nat} {k : Nat} {q : BitVec 64}

/-- The allocator's invariant in the cut's memory with the bump `b`. -/
def HeapU (G C : Label → Nat) (k : Nat) (σ : RtState) (b : Nat) : Prop := HeapInv σ (dU G C k b) b ∧ LiveApart σ (dU G C k b) ∧ GotSlots σ (dU G C k b)

theorem dK_heap (h : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000) : (dK G C).get? q = (dL G C).get? q :=
  (sameK (.inr (by omega))).trans (dT_heap h)

theorem heapU0 (hF : HostFacts G C) : HeapU G C k σL 0x10100750 := by
  have hL := (heapL hF).1
  have hT := rtK (B := 0) hF
  refine ⟨ProverAsm.Witness.LaterCall.heapInv_above hL (bumpU (by decide)) (fun p h1 h2 ↦ ?_) fun p h1 h2 ↦ someU (by have h3 : heapEnd = 0x20000000 := rfl; omega),
    ⟨hT.2.1.1, hT.2.1.2.1, fun b hb ↦ ⟨fun i hi ↦ keptU _ ((hT.2.1.2.2 b hb).1 i hi), (hT.2.1.2.2 b hb).2⟩⟩, fun l hl ↦ ⟨?_, (hT.2.2.1 l hl).2⟩, hT.2.2.2⟩
  · rw [sameU (by omega) (by omega) (by omega)]
    exact dK_heap (by have h3 : heapStart = 0x10000010 := rfl; omega)
  · obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    refine (hT.2.2.1 l hl).1.of_agree fun i hi ↦ sameU ?_ ?_ ?_ <;>
      (rw [e, nat_add (by omega)]; omega)

theorem heapU_run : ∀ (l : List Nat) (h : Nat) (σ : RtState), HeapU G C k σ h → 0x10100750 ≤ h → (∀ n ∈ l, 0 < n) → (∀ x ∈ places h l, x ∈ blks) → after h l ≤ 0x1fffffe0 →
    (∀ x ∈ places h l, x.1 + x.2 ≤ 0x1fffffe0 ∧ bumpNext x.1 x.2 ≤ 0x1fffffe0) → HeapU G C k (grants h σ l) (after h l)
  | [], _, _, H, _, _, _, _, _ => H
  | n :: l, h, σ, H, hl, h0, hx, ha, hp => by
    have hm : (h, n) ∈ places h (n :: l) := List.mem_cons_self
    have hb := hp _ hm
    have A := HeapInv.alloc (m := { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, regs := {}, dmem := dU G C k h }) (d := dU G C k (bumpNext h n)) H.1 H.2.1 H.2.2 (h0 n List.mem_cons_self) hb.1 (bumpU (Nat.lt_of_le_of_lt hb.2 (by decide)))
      (sizeU (hx _ hm) (show n < 2 ^ 64 by have := hb.1; dsimp only at this; omega)) (fun p h1 _ ↦ same_bumpU h1) fun p hp ↦ by
        by_cases hc : 0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008
        · exact someU (by omega)
        · rw [same_bumpU (b' := h) hc]; exact hp
    refine heapU_run l _ _ ⟨A.2, A.1.apart, A.1.got⟩ ?_ (fun x hx ↦ h0 x (List.mem_cons_of_mem _ hx)) (fun x hx' ↦ hx x (List.mem_cons_of_mem _ hx')) ha
      fun x hx' ↦ hp x (List.mem_cons_of_mem _ hx')
    unfold bumpNext
    omega

theorem heapU (hF : HostFacts G C) : HeapU G C k σU hU :=
  heapU_run sizes _ _ (heapU0 hF) (Nat.le_refl _) (by decide +kernel) (fun _ h ↦ h) (by decide +kernel) (by decide +kernel)

/-- A byte of the heap past the start's bump is the runtime's at the start. -/
theorem freeL (hF : HostFacts G C) (h1 : 0x10100750 ≤ q.toNat) (h2 : q.toNat < hU) : σL.own q :=
  ((heapL hF).1.free q h1 (by have h3 : heapEnd = 0x20000000 := rfl; have := hU_le; omega)).1

/-- **A block that `build` has**: live at the cut and not at the start, mapped, of bytes that were the runtime's. -/
theorem freshU (hF : HostFacts G C) {x : Nat × Nat} (hx : x ∈ blks) (regs : Reg64s) :
    ProverAsm.Commit.X64.Keep.FreshK σL σU (mK G C) (BitVec.ofNat 64 (x.1 + 16), x.2) { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, regs := regs, dmem := dU G C k hU } := by
  have hb := blks_at x hx
  have hh := hU_le
  have ht : (BitVec.ofNat 64 (x.1 + 16)).toNat = x.1 + 16 := nat_ofNat (by omega)
  refine ⟨(grants_live _ _ _ _).2 (.inr ⟨x, hx, rfl⟩), fun hl ↦ ?_, fun i hi ↦ someU ?_, ?_, fun i hi ↦ .inl (freeL hF ?_ ?_)⟩
  · have := ((heapL hF).1.live _ hl).2.1
    dsimp only at this
    omega
  · dsimp only at hi ⊢
    rw [nat_add (by omega)]; omega
  · unfold NoWrap; dsimp only; omega
  · dsimp only at hi ⊢
    rw [nat_add (by omega)]; omega
  · dsimp only at hi ⊢
    rw [nat_add (by omega)]; omega


/-! ## The pool -/

/-- **A byte that the cut changed** is the runtime's at the start or one of the frame's. -/
theorem changedU (hF : HostFacts G C) (h : (dU G C k hU).get? q ≠ (dK G C).get? q) :
    (σL.own q ∧ 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 ∧ ¬ (0x10000008 ≤ q.toNat ∧ q.toNat < 0x10100750)) ∨ 0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48 := by
  have hh := hU_le
  by_cases h1 : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x10000008
  · refine .inl ⟨?_, by omega⟩
    have := (heapL hF).1.ownBump (q.toNat - 0x10000000) (by omega)
    rwa [show bumpW + BitVec.ofNat 64 (q.toNat - 0x10000000) = q from BitVec.eq_of_toNat_eq (by
      rw [show bumpW = BitVec.ofNat 64 0x10000000 from rfl, nat_add (by omega)]; omega)] at this
  by_cases h2 : 0x10100750 ≤ q.toNat ∧ q.toNat < hU
  · exact .inl ⟨freeL hF h2.1 h2.2, by omega⟩
  by_cases h3 : 0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48
  · exact .inr h3
  · exact absurd (sameU h1 h2 h3) h

theorem placeU (h : q.toNat < 0xFFFF8 ∨ 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 ∨ 0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000428 ∨ 0x30000000 ≤ q.toNat) :
    (dU G C k hU).get? q = (dK G C).get? q := by
  have hh := hU_le
  exact sameU (by omega) (by omega) (by omega)

theorem rtU (hF : HostFacts G C) {B : Nat} : RtAt (wrt B) σU (dU G C k hU) := ⟨⟨_, (heapU hF).1⟩, (heapU hF).2.1, (heapU hF).2.2⟩

theorem readsU (hF : HostFacts G C) (hT : ThreadFacts C) (h : PoolReads pE wE 2 cellW (scW C).tbs (scW C).off (dK G C) q) : (dU G C k hU).get? q = (dK G C).get? q := by
  refine placeU ?_
  rcases h with h | ⟨i, hi, h⟩
  · have := work_low hF hT (reads_back hF (.inl h))
    omega
  · have := regs_low hT ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩
    omega

theorem wordsU (hT : ThreadFacts C) {i : Nat} (hi : i < 2) (h : ThreadWord tbE i q) : (dU G C k hU).get? q = (dK G C).get? q :=
  placeU (by have := word_at hT hi h; omega)

theorem arrU : ∀ q, InRange wE (workerBytes * 2) q → (dU G C k hU).get? q = (dK G C).get? q := fun q hq ↦ by
  have := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le hq (by decide)) (by decide)
  exact placeU (by omega)

omit [Host] [End] in
theorem ownU (h : σU.own q) : σL.own q := grants_own _ _ _ h

omit [Host] [End] in
/-- A block live at the cut: one of the start's, or one of `blks`. -/
theorem liveU {b : BitVec 64 × Nat} (h : b ∈ σU.live) : b ∈ σL.live ∨ ∃ x ∈ blks, b = (BitVec.ofNat 64 (x.1 + 16), x.2) := (grants_live _ _ _ _).1 h

omit [Host] [End] in
theorem block_at {x : Nat × Nat} (hx : x ∈ blks) (h : InRange (BitVec.ofNat 64 (x.1 + 16)) x.2 q) : 0x10100750 ≤ q.toNat ∧ q.toNat < hU := by
  have hb := blks_at x hx
  have hh := hU_le
  have := rgN h (by omega)
  omega

theorem newU (hF : HostFacts G C) {b : BitVec 64 × Nat} (h : b ∈ σU.live) (hn : b ∉ σL.live) (hq : InRange b.1 b.2 q) : σL.own q := by
  rcases liveU h with h | ⟨x, hx, rfl⟩
  · exact absurd h hn
  · have := block_at hx hq
    exact freeL hF this.1 this.2

theorem readyU (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady σU 2 pE wE cellW (scW C) (dU G C k hU) := by
  refine PoolReady.of_agree_lines (readyK hF hT) ⟨(grants_threads _ _ _).1, (grants_threads _ _ _).2⟩ (rtU (B := 0) hF).2.1 (fun i hi q hq ↦ ?_)
    (fun q hq _ ↦ readsU hF hT hq) (fun _ _ _ h ↦ (grants_live _ _ _ _).2 (.inl h)) (fun _ h _ ↦ (grants_live _ _ _ _).2 (.inl h)) (fun _ _ h ↦ .inl (ownU h)) (fun b hb ↦ ?_)
    fun q ⟨i, _, hi, hx⟩ ↦ wordsU hT hi (.inl hx)
  · exact someU (by have := word_at hT hi hq; omega)
  · refine (liveU hb).imp id fun ⟨x, hx, e⟩ i hi q hq hin ↦ ?_
    subst e
    have := block_at hx hin
    have := tls_where hT hq hi
    have := hU_le
    omega

theorem not_started (hF : HostFacts G C) {i : Nat} (hi : i < 2) : ¬ WordAt (dK G C) (onceAddr wE i) 4 0 := fun hw ↦ by
  have ha : ∀ i < 2, ∀ j < 4, 0x10000310 ≤ (onceAddr wE i + BitVec.ofNat 64 j).toNat ∧ (onceAddr wE i + BitVec.ofNat 64 j).toNat < 0x10000340 := by decide
  refine absurd (hw.of_agree fun j hj ↦ ?_) (WarmProve.not_started (G := G) (C := C) hi)
  have := ha i hi j hj
  rw [sameK (.inr (by omega)), dT_heap (by omega)]
  exact (LaterCall.dL_high hF (by omega) (by omega)).symm


/-! ## The state -/

/-- The machine at the cut. -/
noncomputable def mU (G C : Label → Nat) (k : Nat) : MachineData :=
  { fsBase := ProverAsm.Runtime.LibcWitness.modelTp
    regs := { rsp := 0x100000, rax := 0x100130, rbx := UInt64.ofBitVec (gU G C k 213), rbp := UInt64.ofBitVec (gU G C k 212), r12 := UInt64.ofBitVec (gU G C k 29),
              r13 := UInt64.ofBitVec (gU G C k 211), r15 := UInt64.ofBitVec (nBlk.eval (c1856.envAt k (gU G C k) (mK G C))) }
    dmem := dU G C k hU }

/-- The state at the cut, directive 1856 of code placed at `k`. -/
noncomputable def sU (G C : Label → Nat) (k : Nat) : MachineState := ⟨mU G C k, Host.addrOf (k + 1856)⟩

theorem preU (hF : HostFacts G C) (hT : ThreadFacts C) : BuildPreAt none (wrt 0) 8 σL 2 pE wE cellW tbP (scW C) proveBuildLoc argsK (mK G C) :=
  (build_start_two hF hT (Nat.le_refl _) (by decide)).1.1

theorem notStatic (h : 0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48) : Fragment.InFrag (mK G C) 2888 q := by
  show InRange (rspOf (mK G C) - BitVec.ofNat 64 8) (2888 + 8) q
  rw [rspK, show 0x100000#64 - BitVec.ofNat 64 8 = BitVec.ofNat 64 0xFFFF8 by decide]
  exact rgN' (by omega) (by decide)

omit [Host] [End] in
theorem once_in : ∀ i < 2, ∀ j < 4, InRange wE (workerBytes * 2) (onceAddr wE i + BitVec.ofNat 64 j) := by
  unfold InRange
  decide

/-- **The runtime and the pool at the cut**, from the start. -/
theorem pastU (hF : HostFacts G C) (hT : ThreadFacts C) {B S : Nat} {it : BitVec 64} :
    PastLAt none (wrt B) S σL 2 pE wE cellW (scW C) argsK it (mK G C) (scW C).lines [] (fun _ ↦ False) σU (mU G C k) where
  rt := ⟨rtU hF, fun _ h _ _ ↦ (grants_live _ _ _ _).2 (.inl h), readyU hF hT, fun q hq ↦ .inl ((ProverX64V3Clmul.Runtime.poolMem_congr_of (fun _ ↦ arrU) q).mp hq),
    fun i hi p hp ↦ .inl (.inr (.inr ⟨i, hi, hp⟩)), fun b hb hn p hp ↦ .inl (.inl (newU hF hb hn hp)), fun p hp ↦ .inl (ownU hp), grants_threads _ _ _⟩
  live _ h _ _ := (grants_live _ _ _ _).2 (.inl h)
  own q h := .inl (.inl (ownU h))
  lines i hi q hq := .inl (.inr (.inr ⟨i, hi, hq⟩))
  new b hb hn q hq := .inl (.inl (newU hF hb hn hq))
  hole q hq hn := by
    unfold InHole at hq
    show ((dU G C k hU).get? q).isNone
    rw [placeU (by omega)]
    exact hn
  kept q _ h := keptU q h
  since _ := {
    kept := fun q _ h ↦ keptU q h
    own := fun q h ↦ .inl (.inl (ownU h))
    lines := fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩))
    threads := grants_threads _ _ _
    workers := ProverAsm.Runtime.wordOf_congr fun i hi ↦ placeU (.inr (.inr (.inl
      ((by decide : ∀ i < 8, 0x10000080 ≤ (pE + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i).toNat ∧ (pE + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i).toNat < 0x10000428) i hi))))
    started := fun i hi hw ↦ absurd (hw.of_agree fun j hj ↦ (arrU _ (once_in i hi j hj)).symm) (not_started hF hi)
    ids := fun h i h0 hi hw ↦ (h i h0 hi (hw.of_agree fun j hj ↦ (arrU _ (once_in i hi j hj)).symm)).of_agree
      fun j hj ↦ wordsU hT hi (.inl (ProverAsm.Runtime.inRange_add hj)) }
  same q h := Classical.byContradiction fun hx ↦ h ((changedU hF hx).imp (fun h ↦ .inr (.inl h.1)) fun h ↦ .inl (notStatic h))
  sub b h := absurd h List.not_mem_nil
  tab q h := h.elim


/-! ## The model's buffers -/

omit [Host] [End] in
/-- Entry `k` of the words at `a`. -/
theorem uszAt {d : DataMem} {a b : BitVec 64} {l : List Nat} (h : HoldsAt d a (l.flatMap w)) (k n : Nat) (hn : l[k]? = some n) (hb : b = a + BitVec.ofNat 64 (8 * k)) (hn' : n < 2 ^ 64) :
    UsizeAt d b n := by
  obtain ⟨hk, hn⟩ := List.getElem?_eq_some_iff.1 hn
  exact usz_ws h k n hk hb hn hn'

theorem holdC {e : Ent} (he : e ∈ contents) : HoldsAt (dU G C k hU) e.1 e.2.2 := holdU (List.mem_append_left _ (List.mem_append_right _ he))

theorem gU26 (hF : HostFacts G C) (hT : ThreadFacts C) : (gU G C k 26).toNat = 1 := by
  have := nS_span (preU hF hT) (cd := k) (it := itW)
  exact this

/-- The model's buffers before `split_stack` and after it. -/
abbrev bU : Bufs := bufs0 32768 512

omit [Host] [End] in
theorem splitU : splitStack bU pls = some (bU, WriterStart.winsK) := by
  have hq : bU.q.size = 32768 := Array.size_replicate
  have hz : zeroTail bU 32768 = bU := by
    unfold zeroTail
    rw [hq]
    simp only [Nat.sub_self]
    exact Nat.fold_zero _ _
  unfold splitStack
  rw [hq, show pls.length = 210 by decide, carveK]
  show some (zeroTail bU 32768, WriterStart.winsK) = _
  rw [hz]

/-- A block of `blks` as the runtime has it. -/
def blkOf (x : Nat × Nat) : BitVec 64 × Nat := (BitVec.ofNat 64 (x.1 + 16), x.2)

theorem blocksU (hF : HostFacts G C) (hT : ThreadFacts C) : blocksE (gU G C k) baU bU = (blks.take 68).map blkOf := by
  have h : baU.blocks bU = ((blks.take 68).drop 4).map blkOf := by decide +kernel
  unfold blocksE gbOf
  rw [h, gU26 hF hT]
  show (BitVec.ofNat 64 (adr 0), 8 * 1) :: (BitVec.ofNat 64 (adr 1), 864) :: (BitVec.ofNat 64 (adr 2), 648) :: (BitVec.ofNat 64 (adr 3), 16 * nCols) :: _ = _
  rfl

omit [Host] [End] in
theorem blks_apart : blks.Pairwise fun x y ↦ x.1 + 16 + x.2 ≤ y.1 + 16 := by decide +kernel

omit [Host] [End] in
theorem blocks_apart : (blks.map blkOf).Pairwise BlockApart := by
  rw [List.pairwise_map]
  refine blks_apart.imp_of_mem fun {x y} hx hy h q h1 h2 ↦ ?_
  have hh := hU_le
  have h3 := blks_at x hx
  have h4 := blks_at y hy
  have h1 := rgN (A := x.1 + 16) (n := x.2) h1 (by omega)
  have h2 := rgN (A := y.1 + 16) (n := y.2) h2 (by omega)
  omega

omit [Host] [End] in
theorem winWs_at : ∀ (l : List Win) (c : Nat) (W : Win), l[c]? = some W →
    (l.flatMap winWs)[2 * c]? = some (baU.at W.buf + BitVec.ofNat 64 (8 * W.off)).toNat ∧ (l.flatMap winWs)[2 * c + 1]? = some W.len
  | [], c, W, h => by simp at h
  | V :: l, 0, W, h => by
    obtain rfl : V = W := by simpa using h
    exact ⟨rfl, rfl⟩
  | V :: l, c + 1, W, h => by
    have := winWs_at l c W (by simpa using h)
    rw [List.flatMap_cons, show 2 * (c + 1) = 2 * c + 2 by omega, show 2 * c + 2 + 1 = 2 * c + 1 + 2 by omega, List.getElem?_append_right (by show 2 ≤ _; omega),
      List.getElem?_append_right (by show 2 ≤ _; omega)]
    exact this

theorem bufU (hF : HostFacts G C) (hT : ThreadFacts C) :
    BufMem σL (mK G C) argsK (gU G C k) baU bU winsU σU (mU G C k) where
  q := rfl
  words i hi := by
    have h := holdC (G := G) (C := C) (k := k) (List.mem_of_getElem? (i := 1) rfl)
    have e := (by decide +kernel : ∀ i < 36, ((List.range 36).flatMap fun i ↦ [512, adr (5 + i), 512])[3 * i]? = some 512 ∧
      ((List.range 36).flatMap fun i ↦ [512, adr (5 + i), 512])[3 * i + 1]? = some (baU.words i).toNat ∧ ((List.range 36).flatMap fun i ↦ [512, adr (5 + i), 512])[3 * i + 2]? = some 512 ∧
      baU.words i ≠ 0 ∧ (baU.words i).toNat % 8 = 0) i hi
    have h0 : UsizeAt (dU G C k hU) (off (gU G C k 98) (24 * i)) 512 := uszAt h (3 * i) 512 e.1 (by rw [← Nat.mul_assoc]; rfl) (by decide)
    refine ⟨⟨512, h0, uszAt h (3 * i + 1) _ e.2.1 ?_ (BitVec.isLt _), uszAt h (3 * i + 2) 512 e.2.2.1 ?_ (by decide), Nat.le_refl _, by decide, e.2.2.2⟩, h0⟩ <;>
    · show BitVec.ofNat 64 (adr 1) + BitVec.ofNat 64 (24 * i) + _ = BitVec.ofNat 64 (adr 1) + _
      rw [add_ofNat_add]
      congr 2
      omega
  inputs i hi := by
    have h := holdC (G := G) (C := C) (k := k) (List.mem_of_getElem? (i := 2) rfl)
    have e := (by decide +kernel : ∀ i < 27, ((List.range 27).flatMap fun i ↦ [512, adr (41 + i), 512])[3 * i]? = some 512 ∧
      ((List.range 27).flatMap fun i ↦ [512, adr (41 + i), 512])[3 * i + 1]? = some (baU.inputs i).toNat ∧ ((List.range 27).flatMap fun i ↦ [512, adr (41 + i), 512])[3 * i + 2]? = some 512 ∧
      baU.inputs i ≠ 0 ∧ (baU.inputs i).toNat % 8 = 0) i hi
    have h0 : UsizeAt (dU G C k hU) (off (gU G C k 99) (24 * i)) 512 := uszAt h (3 * i) 512 e.1 (by rw [← Nat.mul_assoc]; rfl) (by decide)
    refine ⟨⟨512, h0, uszAt h (3 * i + 1) _ e.2.1 ?_ (BitVec.isLt _), uszAt h (3 * i + 2) 512 e.2.2.1 ?_ (by decide), Nat.le_refl _, by decide, e.2.2.2⟩, h0⟩ <;>
    · show BitVec.ofNat 64 (adr 2) + BitVec.ofNat 64 (24 * i) + _ = BitVec.ofNat 64 (adr 2) + _
      rw [add_ofNat_add]
      congr 2
      omega
  fresh x hx _ := by
    rw [blocksU hF hT] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact freshU hF (List.mem_of_mem_take hy) _
  apart := by
    rw [blocksU hF hT, List.map_take]
    exact blocks_apart.sublist (List.take_sublist _ _)
  wins := by
    have h := holdC (G := G) (C := C) (k := k) (List.mem_of_getElem? (i := 3) rfl)
    refine ⟨win_ok.1, fun c hc ↦ ?_⟩
    have e := winWs_at winsU.toList c winsU[c] (by rw [Array.getElem?_toList, Array.getElem?_eq_getElem hc])
    have hl := win_ok.2 c
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc] at hl
    exact ⟨uszAt h (2 * c + 1) _ e.2 (by show _ + BitVec.ofNat 64 (16 * c + 8) = _; congr 2; omega) (Nat.lt_of_le_of_lt hl (by decide)),
      fun _ ↦ uszAt h (2 * c) _ e.1 (by show _ + BitVec.ofNat 64 (16 * c) = _; congr 2; omega) (BitVec.isLt _)⟩
  bufs := by
    have flat : ∀ (n j : Nat) (v : K), (Array.replicate n (none : Option K))[j]? ≠ some (some v) := fun n j v h ↦ by
      rw [Array.getElem?_replicate] at h
      split at h <;> simp at h
    have nest : ∀ (m i j : Nat) (v : K), ((Array.replicate m (Array.replicate 512 (none : Option K))).getD i #[])[j]? ≠ some (some v) := fun m i j v h ↦ by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
      split at h
      · exact flat _ _ _ h
      · simp at h
    exact ⟨fun j v h ↦ absurd h (flat _ _ _), fun i j v h ↦ absurd h (nest _ _ _ _), fun i j v h ↦ absurd h (nest _ _ _ _)⟩

end

end

end ProverAsm.Witness.WriterCut
