module

public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Witness.Commit
public import ProverAsm.Contract.Bus.Callees
import all Kraken.Mem
import all ProverAsm.Contract.Bus.Lanes

/-!
# `leave_groups`' precondition holds

`LeaveGroupsPre` at a state with everything the contract speaks of (`leaveGroups_pre`): two old rows, two groups (the
first unwritten, under the identity run `0..16`; the second written), a spare buffer of one group, each a live heap
block; and at a state without groups whose three `Vec`s still have those blocks (`leaveGroups_pre_empty`). The memory is
the bytes of a list of apart regions (`storeAll`); the runtime is `ProverAsm.Witness.Commit`'s, with these blocks live.
-/

@[expose] public section

namespace ProverAsm.Witness.LeaveGroups

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Witness.Commit XmssAsm.Witness LeanVM.Parameters

set_option maxRecDepth 100000

/-- The state. -/
abbrev lp : BitVec 64 := 0x10000

/-- RSP at the entry. -/
abbrev rsp : BitVec 64 := 0x70000

/-- The regions, with `n` groups in the groups' `Vec`: the GOT slots, the stack and the return address, the state's
thirteen words, the rows', the groups' and the spare groups' buffers, the run `0..16`, the constant
`1`. -/
def ents (n : Nat) : List Ent := [
  (0, 104, (List.replicate 13 (w 0x401000)).flatten), (rsp - BitVec.ofNat 64 64, 72, z 72),
  (lp, 8, w 2), (off lp 8, 8, w 0x20000), (off lp 16, 8, w 2),
  (off lp 24, 8, w 2), (off (off lp 24) 8, 8, w 0x21000), (off (off lp 24) 16, 8, w n),
  (off lp 48, 8, w 1), (off (off lp 48) 8, 8, w 0x23000), (off (off lp 48) 16, 8, w 1),
  (off lp 72, 8, w 1), (off (off lp 72) 8, 8, w 0x24000), (off (off lp 72) 16, 8, w 1),
  (off lp 96, 8, w 32), (0x20000, 48, z 48), (0x21000, 3072, z 3072), (0x23000, 1536, z 1536),
  (0x24000, 8, w 0), (0x24008, 8, w 16), (0x80370, 24, w 1 ++ z 16)]

/-- The memory. -/
def dm (n : Nat) : DataMem := storeAll {} (ents n)

/-- The regions' places. -/
def lay : List (BitVec 64 × Nat) := [
  (0, 104), (rsp - BitVec.ofNat 64 64, 72), (lp, 8), (off lp 8, 8), (off lp 16, 8), (off lp 24, 8),
  (off (off lp 24) 8, 8), (off (off lp 24) 16, 8), (off lp 48, 8), (off (off lp 48) 8, 8), (off (off lp 48) 16, 8),
  (off lp 72, 8), (off (off lp 72) 8, 8), (off (off lp 72) 16, 8), (off lp 96, 8), (0x20000, 48), (0x21000, 3072),
  (0x23000, 1536), (0x24000, 8), (0x24008, 8), (0x80370, 24)]

theorem layOk : LayOk lay := by decide +kernel

theorem ents_len (n : Nat) : (ents n).length = 21 := rfl

/-- Region `i` of the memory holds its bytes. -/
theorem hold {n : Nat} (hn : n = 0 ∨ n = 2) (i : Nat) (h : i < 21) :
    HoldsAt (dm n) ((ents n)[i]'(by rw [ents_len]; exact h)).1 ((ents n)[i]'(by rw [ents_len]; exact h)).2.2 := by
  refine holdsAt_storeAll (ents n) {} ?_ (show LayOk lay from layOk) _ (List.getElem_mem _)
  rcases hn with rfl | rfl <;> decide +kernel

/-- The runtime owns nothing; the four buffers are live. -/
def σ : RtState := ⟨fun _ ↦ False, [(0x20000, 48), (0x21000, 3072), (0x23000, 1536), (0x24000, 16)],
  ProverAsm.Runtime.Witness.oneTls 0x37000, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The buffers. -/
def bufs : LayerBufs := ⟨⟨2, 0x20000⟩, ⟨2, 0x21000⟩, ⟨1, 0x23000⟩, ⟨1, 0x24000⟩⟩

/-- The layer: two zero rows' values, the groups, `32` rows of which `0..16` are the identity. -/
def layer (gs : Array (Option ProverAsm.Model.Gkr.Vertical.Group)) : Layer :=
  { values := #[0, 0], groups := gs, ones := [(0, 16)], logicalRows := 32 }

/-- The two groups: the first unwritten, the second zeros. -/
def gs : Array (Option ProverAsm.Model.Gkr.Vertical.Group) := #[none, some fun _ _ ↦ 0]

/-- The entry state. -/
def m (n : Nat) : MachineData := { regs := { rsp := UInt64.ofBitVec rsp, rdi := UInt64.ofBitVec lp }, dmem := dm n }

theorem word {n : Nat} (hn : n = 0 ∨ n = 2) (i : Nat) (h : i < 21) {k : Nat}
    (hb : ((ents n)[i]'(by rw [ents_len]; exact h)).2.2 = w k) (hk : k < 2 ^ 64) :
    UsizeAt (dm n) ((ents n)[i]'(by rw [ents_len]; exact h)).1 k :=
  ⟨hk, by have := hold hn i h; rw [hb] at this; exact this⟩

/-- `word`, as the headers state it. -/
theorem wordAt {n : Nat} (hn : n = 0 ∨ n = 2) (i : Nat) (h : i < 21) {k : Nat}
    (hb : ((ents n)[i]'(by rw [ents_len]; exact h)).2.2 = w k) (hk : k < 2 ^ 64) :
    ProverAsm.Runtime.WordAt (dm n) ((ents n)[i]'(by rw [ents_len]; exact h)).1 8 k :=
  ProverAsm.Bus.X64.wordAt_of_usizeAt (word hn i h hb hk)

theorem zeros {n : Nat} (hn : n = 0 ∨ n = 2) : HoldsAt (dm n) 0x21000 (z 3072) := hold hn 16 (by decide)

/-- Zero bytes are zero lanes. -/
theorem x4_zero {d : DataMem} {a : BitVec 64} (h : BytesAt d a (z 96)) :
    X4At d a fun _ ↦ 0 :=
  x4At_load (by
    rw [show regBytes (ProverAsm.FieldLanes.F192x4.load fun _ ↦ 0).regs = z 96 by
      decide +kernel]
    exact h)

/-- Bytes of a run of zeros. -/
theorem zeros_sub {d : DataMem} {a : BitVec 64} {n : Nat} (h : HoldsAt d a (z n)) (o k : Nat) (hk : o + k ≤ n) :
    BytesAt d (off a o) (z k) := fun i hi ↦ by
  rw [List.length_replicate] at hi
  have := h (o + i) (by rw [List.length_replicate]; omega)
  rw [List.getElem_replicate] at this ⊢
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact this

theorem group1 {n : Nat} (hn : n = 0 ∨ n = 2) : GroupAt (dm n) (off 0x21000 1536) (some fun _ _ ↦ 0) := by
  intro j
  have hj := j.isLt
  have hs := fun (o : Nat) (ho : o + 96 ≤ 1536) ↦ zeros_sub (zeros hn) (1536 + o) 96 (by omega)
  have hv : (fun p : Nat ↦ if h : p < 8 then (fun (_ : Fin 8) (_ : Fin 8) ↦ (0 : E)) j ⟨p, h⟩ else 0) = fun _ ↦ 0 :=
    funext fun p ↦ by split <;> rfl
  rw [hv]
  refine ⟨x4_zero ?_, x4_zero ?_⟩
  · have h := hs (192 * j.val) (by omega)
    rwa [show off (0x21000 : BitVec 64) (1536 + 192 * j.val) = off (off 0x21000 1536) (192 * j.val) by
      simp only [off, BitVec.add_assoc, BitVec.ofNat_add]] at h
  · have h := hs (192 * j.val + 96) (by omega)
    rwa [show off (0x21000 : BitVec 64) (1536 + (192 * j.val + 96)) = off (off (off 0x21000 1536) (192 * j.val)) 96 by
      simp only [off, BitVec.add_assoc, BitVec.ofNat_add]] at h

theorem gotSlots {n : Nat} (hn : n = 0 ∨ n = 2) : GotSlots σ (dm n) :=
  gotSlots_at (g := 0) (v := 0x401000) gotAddr_dm (by decide)
    (gotWords_of (bs := (List.replicate 13 (w 0x401000)).flatten) (hold hn 0 (by decide))
      (by decide) (by decide +kernel))
    (by decide) (fun _ h ↦ h) (by decide)

theorem addr_one : (Kraken.label! oneLabel).toBitVec = 0x80370 := by decide +kernel

/-- The constant `1` in place. -/
theorem constOne {n : Nat} (hn : n = 0 ∨ n = 2) :
    ProverAsm.Bus.X64.LayoutTables.ConstsAt σ 64 [] [(oneLabel, (1 : E))] (m n) := by
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  dsimp only
  rw [addr_one]
  have e : [(1 : E)].flatMap E.toBytes = w 1 ++ z 16 := by decide +kernel
  refine ⟨⟨noWrap_of (show 0x80370 + 24 * 1 ≤ 2 ^ 64 by decide), ?_⟩,
    ⟨noWrap_of (show 0x80370 + 24 ≤ 2 ^ 64 by decide), show 0x80370 + 24 ≤ (rsp - BitVec.ofNat 64 64).toNat ∨
      (rsp - BitVec.ofNat 64 64).toNat + (64 + 8) ≤ 0x80370 by decide⟩,
    fun _ h ↦ absurd h List.not_mem_nil, fun _ _ h ↦ h⟩
  rw [e]
  exact hold hn 20 (by decide)

/-- The four live blocks are data memory. -/
theorem blocks {n : Nat} (hn : n = 0 ∨ n = 2) :
    LiveMapped σ (dm n) := by
  intro b hb
  simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact ⟨mapped_of (bs := z 48) (hold hn 15 (by decide)) 48 (by decide), noWrap_of (by decide), by decide⟩
  · exact ⟨mapped_of (zeros hn) 3072 (by decide), noWrap_of (by decide), by decide⟩
  · exact ⟨mapped_of (bs := z 1536) (hold hn 17 (by decide)) 1536 (by decide), noWrap_of (by decide), by decide⟩
  · refine ⟨fun i hi ↦ ?_, noWrap_of (by decide), by decide⟩
    by_cases h : i < 8
    · exact mapped_of (bs := w 0) (hold hn 18 (by decide)) 8 (by decide) i h
    · have hi' : i < 16 := hi
      have := mapped_of (bs := w 16) (a := 0x24000#64 + BitVec.ofNat 64 8) (hold hn 19 (by decide)) 8 (by decide)
        (i - 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this

theorem rtPre {n : Nat} (hn : n = 0 ∨ n = 2) : RtPre rt 64 σ (m n) := by
  refine ⟨⟨show 64 ≤ rsp.toNat by decide, show rsp.toNat + 8 ≤ 2 ^ 64 by decide,
      mapped_of (bs := z 72) (hold hn 1 (by decide)) 72 (by decide)⟩, ProverAsm.Runtime.Witness.one_inv,
    ⟨fun _ _ _ _ h ↦ h, by unfold LiveDisjoint Apart; decide, blocks hn⟩, fun _ _ h ↦ h, gotSlots hn,
    fun l hl i hi h ↦ ?_⟩
  rw [gotAddr_dm l hl] at h
  have hj := runtimeSyms_idxOf_lt l hl
  revert h
  generalize runtimeSyms.idxOf l = j at hj ⊢
  have : i < 8 := hi
  show ¬((BitVec.ofNat 64 (0 + 8 * j) + BitVec.ofNat 64 i - (rsp - BitVec.ofNat 64 64)).toNat < 72)
  interval_cases j <;> interval_cases i <;> decide

/-- The layer in memory, with the groups `g`. -/
theorem layerAt {g : Array (Option ProverAsm.Model.Gkr.Vertical.Group)} (hn : g.size = 0 ∨ g.size = 2)
    (hg : ∀ i (h : i < g.size), GroupAt (dm g.size) (off 0x21000 (1536 * i)) g[i]) :
    LayerAt (dm g.size) lp bufs (layer g) := by
  have hr0 : UsizeAt (dm g.size) (off 0x24000 (16 * 0)) 0 := word hn 18 (by decide) rfl (by decide)
  have hr1 : UsizeAt (dm g.size) (off 0x24000 (16 * 0 + 8)) 16 := word hn 19 (by decide) rfl (by decide)
  have hsz : g.size < 2 ^ 64 := by omega
  refine ⟨⟨wordAt hn 2 (by decide) rfl (by decide), wordAt hn 3 (by decide) rfl (by decide),
      wordAt hn 4 (k := 2) (by decide) rfl (by decide), show 2 ≤ 2 from le_rfl⟩,
    ⟨noWrap_of (show 0x20000 + 24 * 2 ≤ 2 ^ 64 by decide), ?_⟩,
    ⟨wordAt hn 5 (by decide) rfl (by decide), wordAt hn 6 (by decide) rfl (by decide),
      wordAt hn 7 (by decide) rfl hsz, ?_⟩,
    hg, ⟨1, wordAt hn 8 (by decide) rfl (by decide), wordAt hn 9 (by decide) rfl (by decide),
      wordAt hn 10 (by decide) rfl (by decide), show 1 ≤ 1 from le_rfl⟩,
    ⟨wordAt hn 11 (by decide) rfl (by decide), wordAt hn 12 (by decide) rfl (by decide),
      wordAt hn 13 (k := 1) (by decide) rfl (by decide), show 1 ≤ 1 from le_rfl⟩,
    ⟨noWrap_of (show 0x24000 + 16 * 1 ≤ 2 ^ 64 by decide), fun i hi ↦ ?_⟩, word hn 14 (k := 32) (by decide) rfl (by decide)⟩
  · have e : (#[0, 0] : Array E).toList.flatMap E.toBytes = z 48 := by decide +kernel
    show BytesAt _ _ ((#[0, 0] : Array E).toList.flatMap E.toBytes)
    rw [e]
    exact hold hn 15 (by decide)
  · show g.size ≤ 2
    omega
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact ⟨hr0, hr1⟩

/-- The precondition, from the groups' part. -/
theorem pre {g : Array (Option ProverAsm.Model.Gkr.Vertical.Group)} (hn : g.size = 0 ∨ g.size = 2)
    (hg : ∀ i (h : i < g.size), GroupAt (dm g.size) (off 0x21000 (1536 * i)) g[i])
    (hw : ∀ i (h : i < g.size), ProverAsm.Model.Gkr.Vertical.covered [(0, 16)] (16 * i) (16 * i + 16) = false →
      g[i] ≠ none) : LeaveGroupsPre rt 64 σ (layer g) bufs (m g.size) := by
  refine ⟨rtPre hn, layerAt hn hg, fun b hb ↦ ?_, ⟨fun r hr ↦ ?_, ?_⟩, List.pairwise_singleton _ _, hw, rfl, constOne hn⟩
  · rw [show bufs.blocks = σ.live by decide] at hb
    exact ⟨hb, (blocks hn b hb).1, (blocks hn b hb).2.1⟩
  · rw [show ((reg (m g.size) .rdi, 104) :: bufs.blocks) = (lp, 104) :: σ.live by
      rw [show bufs.blocks = σ.live by decide]; rfl] at hr
    have ho : OffStackD (m g.size) 64 r.1 r.2 ∧ 104 ≤ r.1.toNat := by
      revert r
      show ∀ r ∈ (lp, 104) :: σ.live, (r.1.toNat + r.2 ≤ 2 ^ 64 ∧
        (r.1.toNat + r.2 ≤ (rsp - BitVec.ofNat 64 64).toNat ∨
          (rsp - BitVec.ofNat 64 64).toNat + (64 + 8) ≤ r.1.toNat)) ∧
        104 ≤ r.1.toNat
      decide
    exact ⟨ho.1, fun _ _ h ↦ h, gotApart_at gotAddr_dm ho.1.1 (by decide) (.inl ho.2)⟩
  · show List.Pairwise (fun r r' : BitVec 64 × Nat ↦ r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)
      ((lp, 104) :: bufs.blocks)
    decide

/-- **`leave_groups`' precondition holds** at a state with groups, old rows and a spare buffer. -/
theorem leaveGroups_pre : LeaveGroupsPre rt 64 σ (layer gs) bufs (m 2) := by
  refine pre (g := gs) (.inr rfl) (fun i hi ↦ ?_) fun i hi hc ↦ ?_
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by have : i < 2 := hi; omega
    · exact mapped_of (zeros (.inr rfl)) 1536 (by decide)
    · exact group1 (.inr rfl)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by have : i < 2 := hi; omega
    · exact absurd hc (by decide)
    · exact Option.some_ne_none _

/-- **It holds at a state without groups** whose `Vec`s still have their blocks. -/
theorem leaveGroups_pre_empty : LeaveGroupsPre rt 64 σ (layer #[]) bufs (m 0) :=
  pre (g := #[]) (.inl rfl) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) fun _ h ↦ absurd h (Nat.not_lt_zero _)

end ProverAsm.Witness.LeaveGroups

end
