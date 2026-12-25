module

public import ProverX64V3Clmul.Execute.ExecOnce.DropKit
public import ProverX64V3Clmul.Execute.WalkMem.EndsExit
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held

/-!
# `execute_once` (x86-64): the run's drops as calls

The three kinds of call among the drops, each a contract at the call as `drop_call` takes it:

- `free_gives`: `free` of a block of the function's;
- `rowSet_gives`: `drop_glue::<RowSet>` on the `RowSet` in the frame, its blocks `rowSetDrop rh` (a `RowSet`'s
  blocks `rowSetBlocks rh`, each table's chunks before its chunks' `Vec`, as the drop frees them);
- `mem_gives`: `drop_glue::<Mem>` on the `Mem` in the frame.

A `RowSet` as a run holds it (`RowSetAt`) meets the drop's contract: `rowSet_free`, `rowSet_ok`, `rowSet_reads`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.Execute.SegRun (Fr inRange_addr)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt RowSetAt rowSetBlocks rowBytes MemHdrs MemFullAt)
open ProverX64V3Clmul.Execute.WalkMem.Glue
open ProverX64V3Clmul.KeccakGkr (eraseAll InBlocks)

@[expose] public section

/-- The blocks of one table's `Rows`, as its drop frees them: the chunks, then the chunks' `Vec`. -/
def rowsDrop (h : RowsHdr) (size : Nat) : List Region := h.chunks.flatMap (·.block size) ++ h.outer.block 24

/-- The blocks of a `RowSet`, as its drop frees them. -/
def rowSetDrop (rh : List RowsHdr) : List Region := (rh.zip rowBytes).flatMap fun p ↦ rowsDrop p.1 p.2

/-- The block `b` a `Vec` of capacity `z` owns: none without capacity. -/
def capBlock (z : BitVec 64) (b : Region) : List Region := if z = 0 then [] else [b]

/-- **What `drop_call` asks of a callee** entered in `d`, the runtime at `σ'`: a contract that holds there and
gives back the blocks `fb`. -/
def Gives [Host] (c : Call) (l : Label) (σ' : RtState) (fb : List Region) (d : MachineData) : Prop :=
  ∃ (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop),
    Spec (Kraken.label! l) Pc Qc ∧ Pc d ∧ ∀ m', Qc d m' → m'.df = false ∧
      HoleKept d m' ∧ ∃ σ'', RtPost c.rt c.S σ' σ'' (InBlocks fb) d m' ∧ σ''.live = eraseAll fb σ'.live

end

public section

/-! ## A `RowSet`'s blocks -/

/-- A `flatMap` over a list's indices as one over the list. -/
theorem flatMap_index {α β : Type} {f : Nat → List β} {g : α → List β} : ∀ {l : List α},
    (∀ i (hi : i < l.length), f i = g l[i]) → (List.range l.length).flatMap f = l.flatMap g := by
  intro l
  induction l generalizing f with
  | nil => exact fun _ ↦ rfl
  | cons x l ih =>
    intro h
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    exact congrArg₂ (· ++ ·) (h 0 (Nat.succ_pos _))
      (ih (f := fun i ↦ f (i + 1)) fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))

/-- A `Vec`'s fields, as its header holds them. -/
theorem vec_fields {d : DataMem} {a : BitVec 64} {v : VecHdr} {n : Nat} (h : VecHdrAt d a v n) :
    fieldOf d a 0 = v.cap.toNat ∧ ptrOf d a 1 = v.ptr ∧ fieldOf d a 2 = n := by
  have h0 : fieldOf d a 0 = v.cap.toNat := by
    unfold fieldOf
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    exact h.1.2
  have h1 : fieldOf d a 1 = v.ptr.toNat := h.2.1.2
  refine ⟨h0, ?_, h.2.2.1.2⟩
  unfold ptrOf
  rw [h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- What a `Vec`'s drop frees: its block's address, whatever its elements' size. -/
theorem vec_free {d : DataMem} {a : BitVec 64} {v : VecHdr} {n : Nat} (h : VecHdrAt d a v n) (size : Nat) :
    vecFree d a = (v.block size).map (·.1) := by
  obtain ⟨h0, h1, -⟩ := vec_fields h
  unfold vecFree VecHdr.block
  rw [h0, h1]
  by_cases hc : v.cap = 0
  · rw [hc]
    rfl
  · have hn : v.cap.toNat ≠ 0 := fun h ↦ hc (BitVec.eq_of_toNat_eq h)
    simp only [hc, hn, ↓reduceIte, List.map_cons, List.map_nil]

/-- What one table's drop frees. -/
theorem rows_free {d : DataMem} {a : BitVec 64} {h : RowsHdr} {n : Nat} (H : RowsAt d a h n) (size : Nat) :
    rowsFree d a = (rowsDrop h size).map (·.1) := by
  obtain ⟨ho, -, -, hch⟩ := H
  obtain ⟨-, h1, h2⟩ := vec_fields ho
  unfold rowsFree vecVecFree arrayFree rowsDrop
  rw [h1, h2, List.map_append, List.map_flatMap, vec_free ho 24,
    flatMap_index (l := h.chunks) (f := fun j ↦ vecFree d (h.outer.ptr + BitVec.ofNat 64 (24 * j)))
      (g := fun v ↦ (v.block size).map (·.1)) fun i hi ↦ vec_free (hch i hi).2 size]

/-- The `RowSet`'s six tables with their rows' sizes. -/
theorem zip_len {rh : List RowsHdr} (hl : rh.length = 6) : (rh.zip rowBytes).length = 6 := by
  rw [List.length_zip, hl]
  rfl

/-- **What `drop_glue::<RowSet>` frees**: `rowSetDrop`'s addresses. -/
theorem rowSet_free {d : DataMem} {a : BitVec 64} {rh : List RowsHdr} (H : RowSetAt d a rh) :
    rowSetFree d a = (rowSetDrop rh).map (·.1) := by
  obtain ⟨hl, hr⟩ := H
  have h := flatMap_index (l := rh.zip rowBytes)
    (f := fun j ↦ rowsFree d (a + BitVec.ofNat 64 (32 * j)))
    (g := fun p ↦ (rowsDrop p.1 p.2).map (·.1)) fun j hj ↦ by
      obtain ⟨n, hn⟩ := hr j (by rw [zip_len hl] at hj; omega)
      rw [List.getElem_zip]
      exact rows_free hn _
  rw [zip_len hl] at h
  unfold rowSetDrop
  rw [List.map_flatMap]
  exact h

/-- Each table is within its chunks' capacity. -/
theorem rowSet_ok {d : DataMem} {a : BitVec 64} {rh : List RowsHdr} (H : RowSetAt d a rh) : RowSetOk d a :=
  fun j hj ↦ by
    obtain ⟨n, hn⟩ := H.2 j (by rw [H.1]; exact hj)
    obtain ⟨h0, -, h2⟩ := vec_fields hn.1
    unfold WalkMem.Glue.VecOk
    rw [h0, h2]
    exact hn.1.2.2.2

/-- **What the drop reads is in the blocks it frees**: the chunks' headers, in their `Vec`'s block. -/
theorem rowSet_reads {d : DataMem} {a : BitVec 64} {rh : List RowsHdr} (H : RowSetAt d a rh) :
    ∀ r ∈ rowSetReads d a, ∃ b ∈ rowSetDrop rh, Within r.1 r.2 b.1 b.2 := by
  intro r hr
  unfold rowSetReads fieldsReads at hr
  obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
  have hr : r ∈ vecVecReads d (a + BitVec.ofNat 64 (32 * j)) := hr
  have hj6 : j < 6 := List.mem_range.mp hj
  have hjl : j < rh.length := by rw [H.1]; exact hj6
  obtain ⟨n, hn⟩ := H.2 j hjl
  obtain ⟨-, h1, h2⟩ := vec_fields hn.1
  have hle := hn.1.2.2.2
  unfold vecVecReads at hr
  rw [h1, h2] at hr
  by_cases hz : rh[j].chunks.length = 0
  · rw [ite_eq_left hz] at hr
    cases hr
  · rw [ite_eq_right hz] at hr
    obtain rfl := List.mem_singleton.mp hr
    have hc : rh[j].outer.cap ≠ 0 := fun h ↦ by
      rw [h] at hle
      exact hz (Nat.le_zero.mp hle)
    have hzl : j < (rh.zip rowBytes).length := by rw [zip_len H.1]; exact hj6
    refine ⟨(rh[j].outer.ptr, 24 * rh[j].outer.cap.toNat), List.mem_flatMap.mpr
      ⟨(rh.zip rowBytes)[j], List.getElem_mem hzl, List.mem_append_right _ ?_⟩, Nat.le_refl _, ?_⟩
    · rw [List.getElem_zip]
      show _ ∈ rh[j].outer.block 24
      unfold VecHdr.block
      rw [ite_eq_right hc]
      exact List.mem_singleton_self _
    · show rh[j].outer.ptr.toNat + 24 * rh[j].chunks.length ≤
        rh[j].outer.ptr.toNat + 24 * rh[j].outer.cap.toNat
      omega

/-- The drop's blocks are the `RowSet`'s. -/
theorem rowSetDrop_perm (rh : List RowsHdr) : (rowSetDrop rh).Perm (rowSetBlocks rh) := by
  unfold rowSetDrop rowSetBlocks
  induction rh.zip rowBytes with
  | nil => exact .refl _
  | cons p l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.Perm.append List.perm_append_comm ih

/-! ## The calls -/

variable [Host] {c : Call} {X R : BitVec 64 → Prop} {Lr : List Region}

/-- A block the function holds: live, data memory, not wrapping, not null, not empty. -/
theorem RtX.block {σ' : RtState} {bl : List Region} {d : MachineData} (hrt : RtX c X Lr σ' bl d)
    {b : Region} (hb : b ∈ bl) :
    b ∈ σ'.live ∧ Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ 0 < b.2 := by
  have hl : b ∈ σ'.live := (hrt.live b).mpr (.inl hb)
  obtain ⟨h1, h2, h3, -, h5, -⟩ := hrt.at'.2.1.2.2 b hl
  exact ⟨hl, h1, h2, h3, h5⟩

/-- **`free` of a block of the function's**, at RDI. -/
theorem free_gives (hfree : FreeSpec c.rt c.S) {σ' : RtState} {b : Region} {bl' : List Region}
    {d : MachineData} (hrt : RtX c X Lr σ' ([b] ++ bl') d) (hpre : RtPre c.rt c.S σ' d)
    (hdf : d.df = false) (hrdi : reg d .rdi = b.1) : Gives c "free" σ' [b] d := by
  obtain ⟨hl, hm, hn, h0, -⟩ := hrt.block (List.mem_append_left _ List.mem_cons_self)
  refine ⟨_, _, hfree σ' b.2, ⟨⟨hpre, .inr ?_⟩, hdf⟩, fun m' hq ↦ ?_⟩
  · rw [hrdi]
    exact ⟨hl, hm, hn⟩
  · obtain ⟨⟨σ'', hcase, hh⟩, hdf'⟩ := hq
    rw [hrdi] at hcase
    have hG : InRange b.1 b.2 = InBlocks [b] := funext fun a ↦ propext
      ⟨fun h ↦ ⟨b, List.mem_singleton_self _, h⟩, fun ⟨_, hb, h⟩ ↦ by
        obtain rfl := List.mem_singleton.mp hb
        exact h⟩
    rcases hcase with ⟨h, -⟩ | ⟨-, hpost, hlive⟩
    · exact absurd h h0
    · rw [hG] at hpost
      exact ⟨hdf', hh, σ'', hpost, hlive⟩

/-- **A drop glue's precondition on a value in the frame**, `n` bytes from offset `o`, that frees the blocks
`fb`. -/
theorem glue_pre (he : Entry c) (hX : XOff c X R) {σ' : RtState} {fb bl' : List Region} {d : MachineData}
    (hrt : RtX c X Lr σ' (fb ++ bl') d) (hpre : RtPre c.rt c.S σ' d) (hdf : d.df = false)
    (hrsp : rspOf d = c.fr.base) (hk : Kept c.m0.dmem d.dmem) {o n : Nat} (ho : 8 ≤ o)
    (hon : o + n ≤ frameSize + 8) (hn : 0 < n) (hrdi : reg d .rdi = c.fr.base + BitVec.ofNat 64 o)
    {addrs : List (BitVec 64)} (ha : fb.map (·.1) = addrs) {reads : List Region}
    (hr : ∀ r ∈ reads, ∃ b ∈ fb, Within r.1 r.2 b.1 b.2) :
    GluePre c.rt c.S σ' [(reg d .rdi, n)] addrs reads fb d := by
  have hfc : c.fr.Clean c.fr.base (frameSize + 8) := he.ok.frame_clean
  have hc : c.fr.Clean (c.fr.base + BitVec.ofNat 64 o) n := hfc.sub hon hn
  -- a byte of the value is one the function needs
  have hK : ∀ i < n, KeptB c R (c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ .inl (by
    rw [show c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i =
      c.fr.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 (o - 8 + i) by
        rw [addr_add, addr_add]; congr 2; omega]
    exact SegWalk.inRange_of_lt _ (show o - 8 + i < frameSize by omega))
  have hobj : ∀ {P : Region → Prop}, P (c.fr.base + BitVec.ofNat 64 o, n) →
      ∀ q ∈ [(reg d .rdi, n)], P q := fun h q hq ↦ by
    rw [List.mem_singleton.mp hq, hrdi]
    exact h
  have hslot : ∀ i < n, ¬scratchRet d c.S (c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi hs ↦ by
      unfold scratchRet at hs
      by_cases h : InRange (rspOf d - BitVec.ofNat 64 c.S) c.S
          (c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
      · exact (keptB_facts he hX (hK i hi)).2.1 (he.ok.scratch_out hrsp h)
      · refine (keptB_facts he hX (hK i hi)).2.2.1 ?_
        obtain ⟨h1, h2, h4, h5⟩ := stack_facts he
        rw [hrsp] at hs h
        rw [inRange_iff (by rw [h5]; omega), h5] at hs h
        rw [inRange_iff (by omega)]
        omega
  have hin : ∀ b ∈ fb, b ∈ fb ++ bl' := fun b hb ↦ List.mem_append_left _ hb
  refine ⟨hpre, hdf, hobj ⟨fun i hi ↦ hk _ (hc.2.1 i hi), hc.1, fun i hi ↦
      ⟨fun h ↦ (keptB_facts he hX (hK i hi)).2.2.2 (hrt.own _ h), hslot i hi⟩⟩, hobj ?_, ha,
    hrt.nodup.of_append_left, fun b hb ↦ ⟨(hrt.block (hin b hb)).1, (hrt.block (hin b hb)).2.2.2.2⟩,
    fun b hb i hi ↦ ⟨hobj fun h ↦ ?_, fun h ↦ ?_⟩, hr⟩
  · intro l hl i hi h
    obtain ⟨j, hj, e⟩ : ∃ j < n, gotAddr l + BitVec.ofNat 64 i =
      c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 j := inRange_addr h
    refine he.ok.2.2.2.2.2 l hl i hi ?_
    rw [e, addr_add]
    exact he.ok.frame_scratch (SegWalk.inRange_of_lt _ (show o + j < frameSize + 8 by omega))
  · obtain ⟨j, hj, e⟩ : ∃ j < n, b.1 + BitVec.ofNat 64 i =
      c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 j := inRange_addr h
    have hs := hrt.src b (hin b hb) i hi
    rw [e] at hs
    exact (keptB_facts he hX (hK j hj)).2.2.2 hs
  · exact src_off_stack he hX (hrt.src b (hin b hb) i hi) (he.ok.scratch_sub hrsp h)

/-- **`drop_glue::<RowSet>`** on the `RowSet` at `856` of the frame's base. -/
theorem rowSet_gives (hdrop : RowSetDropSpecH c.rt c.S) (he : Entry c) (hX : XOff c X R) {σ' : RtState}
    {rh : List RowsHdr} {bl' : List Region} {d : MachineData}
    (hrt : RtX c X Lr σ' (rowSetDrop rh ++ bl') d) (hpre : RtPre c.rt c.S σ' d) (hdf : d.df = false)
    (hrsp : rspOf d = c.fr.base) (hk : Kept c.m0.dmem d.dmem)
    (hrdi : reg d .rdi = c.fr.base + BitVec.ofNat 64 856)
    (hR : RowSetAt d.dmem (c.fr.base + BitVec.ofNat 64 856) rh) :
    Gives c TraceRowSetRowSet.entryLabel σ' (rowSetDrop rh) d := by
  refine ⟨_, _, hdrop σ' (rowSetDrop rh), ⟨by rw [hrdi]; exact rowSet_ok hR, ?_⟩, fun m' hq ↦ ?_⟩
  · exact glue_pre he hX hrt hpre hdf hrsp hk (o := 856) (n := 184) (by decide) (by decide) (by decide)
      hrdi (by rw [hrdi]; exact (rowSet_free hR).symm) (by rw [hrdi]; exact rowSet_reads hR)
  · obtain ⟨⟨σ'', hpost, hlive, hdf'⟩, hh⟩ := hq
    exact ⟨hdf', hh, σ'', hpost, hlive⟩

/-- **`drop_glue::<Mem>`** on the `Mem` at `1496` of the frame's base. -/
theorem mem_gives (hdrop : MemDropSpec c.rt c.S) (he : Entry c) (hX : XOff c X R) {σ' : RtState}
    {hm : MemHdrs} {y : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow} {bl' : List Region}
    {d : MachineData} (hrt : RtX c X Lr σ' (hm.blocks y ++ bl') d) (hpre : RtPre c.rt c.S σ' d)
    (hdf : d.df = false) (hrsp : rspOf d = c.fr.base) (hk : Kept c.m0.dmem d.dmem)
    (hrdi : reg d .rdi = c.fr.base + BitVec.ofNat 64 1496)
    (hM : MemFullAt d.dmem (c.fr.base + BitVec.ofNat 64 1496) hm y) :
    Gives c ExecuteMemMem.entryLabel σ' (hm.blocks y) d := by
  refine ⟨_, _, hdrop σ' hm y (hm.blocks y), ⟨by rw [hrdi]; exact hM, rfl, ?_⟩, fun m' hq ↦ ?_⟩
  · exact glue_pre he hX hrt hpre hdf hrsp hk (o := 1496) (n := WalkMem.memBytes) (by decide) (by decide)
      (by decide) hrdi rfl fun r hr ↦ ⟨r, hr, Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨⟨σ'', hpost, hlive, hdf'⟩, hh⟩ := hq
    exact ⟨hdf', hh, σ'', hpost, hlive⟩

end

end ProverX64V3Clmul.Execute.ExecOnce
