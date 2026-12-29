module

public import ProverAsm.Layout.X64.Build.Sources.Cuts
public import ProverAsm.Runtime.X64.ReserveVerifier
public import ProverAsm.Bus.X64.LayoutTables.DropFlushes.Spec

/-!
# `block_kappa_sources` inlined into `cpu::prove_execution`: the state of the loop

`Sta` is the state at a cut of the loop: the machine is at the cut (`AtC`), the run holds the blocks of the three lists
and those of the tables that are left (`Run`), and the cut's ghosts have their values.

- `Run.grow`: `do_reserve_and_handle` on one list, which gives its block back for a larger one;
- `Lst`: a list by its capacity, its address and its words; `Lst.txt` its bytes.
-/

namespace ProverAsm.Layout.X64.Sources

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HeapRun
open ProverAsm.Statement.RawVec ProverAsm.Statement.TranscriptTier (VecHdr InRegions)
open ProverAsm.Bus.X64.LayoutTables (TablesShape TableShape)

@[expose] public section

/-- A block. -/
abbrev Blk := BitVec 64 × Nat

/-! ## The lists -/

/-- The bytes of the words `ws`. -/
def wBytes (ws : List (BitVec 64)) : List UInt8 := ws.flatMap fun w => (List.range 8).map (byteOf w)

/-- **A list**: its capacity and address, and the words of its entries, two for each. -/
structure Lst where
  h : VecHdr
  ws : List (BitVec 64)

/-- Its block, with its bytes. -/
def Lst.blk (l : Lst) : List Blk := l.h.block 16
@[inherit_doc Lst.blk] def Lst.txt (l : Lst) : List (BitVec 64 × List UInt8) :=
  l.blk.map fun b => (b.1, wBytes l.ws)

/-- The three lists: push, pull, count. -/
abbrev Lists := Fin 3 → Lst

/-- Their blocks, with their bytes. -/
def blks (L : Lists) : List Blk := (List.finRange 3).flatMap fun j => (L j).blk
@[inherit_doc blks] def txts (L : Lists) : List (BitVec 64 × List UInt8) := (List.finRange 3).flatMap fun j => (L j).txt

/-- The blocks `R` with their bytes in `dT`. -/
def txtR (dT : MachineData) (R : List Blk) : List (BitVec 64 × List UInt8) :=
  R.map fun b => (b.1, NativeRustcX64.bytesOf dT.dmem b.1 b.2)

/-- The blocks are different: of two lists, of a list and the others. -/
structure Differ (L : Lists) (R : List Blk) : Prop where
  two : ∀ i j, i ≠ j → ∀ b ∈ (L i).blk, b ∉ (L j).blk
  rest : ∀ j, ∀ b ∈ (L j).blk, b ∉ R
  nodup : R.Nodup

theorem mem_blks {L : Lists} {b : Blk} : b ∈ blks L ↔ ∃ j, b ∈ (L j).blk := by
  simp [blks]

theorem mem_txts {L : Lists} {t : BitVec 64 × List UInt8} : t ∈ txts L ↔ ∃ j, t ∈ (L j).txt := by
  simp [txts]

theorem wBytes_length (ws : List (BitVec 64)) : (wBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold wBytes at ih ⊢
    rw [List.flatMap_cons, List.length_append, ih]
    simp
    omega

theorem wBytes_append (a b : List (BitVec 64)) : wBytes (a ++ b) = wBytes a ++ wBytes b := by
  simp [wBytes]

theorem wBytes_get (ws : List (BitVec 64)) : ∀ i (h : i < (wBytes ws).length) (h' : i / 8 < ws.length),
    (wBytes ws)[i] = byteOf ws[i / 8] (i % 8) := by
  induction ws with
  | nil => intro i h; exact absurd h (Nat.not_lt_zero _)
  | cons w ws ih =>
    intro i h h'
    have e : wBytes (w :: ws) = (List.range 8).map (byteOf w) ++ wBytes ws := rfl
    simp only [e]
    rcases Nat.lt_or_ge i 8 with h8 | h8
    · rw [List.getElem_append_left (by simpa using h8)]
      simp only [List.getElem_map, List.getElem_range, Nat.div_eq_of_lt h8, List.getElem_cons_zero, Nat.mod_eq_of_lt h8]
    · rw [List.getElem_append_right (by simpa using h8)]
      simp only [List.length_map, List.length_range]
      have h1 : (i - 8) / 8 < ws.length := by simp only [List.length_cons] at h'; omega
      rw [ih (i - 8) (by rw [wBytes_length]; omega) h1]
      have h2 : i / 8 = (i - 8) / 8 + 1 := by omega
      simp only [h2, List.getElem_cons_succ]
      rw [show (i - 8) % 8 = i % 8 by omega]

/-! ## The heap across `do_reserve_and_handle` -/

section
variable [Kraken.Labels] {s : Site} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 d d' : MachineData}
  {old new : List Blk} {txt : List (BitVec 64 × List UInt8)}

theorem word_eq {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) : word d a = v :=
  Bus.X64.LayoutTables.word_of_bytes fun _ hi => word_byte h hi

/-- **The heap across a growth of the `Vec` whose block is `h.block 16`.** `N` are the run's other blocks, `T` their
bytes. The header's 16 bytes are the code's own. -/
theorem Run.grow (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d) (hc : CallAt s S Sr m0 d)
    {v : VecHdr} {P : Nat → Prop} {keep : Nat} (hp : GrownPost 16 8 rt Sr σ v P keep d d')
    (hdr : ∀ q, InRange (reg d .rdi) 16 q → s.Stk S m0 q) {N : List Blk} {T : List (BitVec 64 × List UInt8)}
    (hnew : ∀ b, b ∈ new ↔ b ∈ v.block 16 ∨ b ∈ N) (hdj : ∀ b ∈ v.block 16, b ∉ N)
    {ws : List (BitVec 64)} (hws : ws.length = 2 * keep) (hold : ∀ b ∈ v.block 16, (b.1, wBytes ws) ∈ txt)
    (hz : v.cap = 0 → keep = 0) (hkeep : ∀ c, P c → keep ≤ c) (hT : ∀ t ∈ T, t ∈ txt ∧ ∃ x ∈ N, TxtIn t x) :
    ∃ (σ' : RtState) (v' : VecHdr), P v'.cap.toNat ∧ 16 * v'.cap.toNat < 2 ^ 63 ∧ RawVecAt d'.dmem (reg d .rdi) v' ∧
      SameOutside d.dmem d'.dmem (CallCh σ Sr (v.block 16) (InRange (reg d .rdi) 16) d) ∧
      (∀ b ∈ v'.block 16, b ∉ N) ∧
      Run s rt S σ0 m0 old (v'.block 16 ++ N) ((Lst.mk v' ws).txt ++ T) σ' d' := by
  obtain ⟨σ', v', h1, h2, h3, h4, -, h6, h7, h8, h9, h10, -, h12, h13⟩ := hp
  have hla := h.heap.rtAt.2.1
  have hsub : ∀ b ∈ v.block 16, b ∈ new := fun b hb => (hnew b).mpr (.inl hb)
  have hnd := live_nodup hla
  -- the live blocks after the call
  have hmem : ∀ b, b ∈ σ'.live ↔ b ∈ v'.block 16 ∨ (b ∈ σ.live ∧ b ∉ v.block 16) := fun b => by
    rw [h8, List.mem_append]
    unfold VecHdr.block
    split <;> simp only [List.foldl_nil, List.foldl_cons, List.not_mem_nil, List.mem_singleton, not_false_eq_true,
      and_true, hnd.mem_erase_iff]
    exact or_congr_right and_comm
  -- a new block is no other one of the run
  have hnb : ∀ b ∈ v'.block 16, b ∉ N := fun b hb hbn => by
    have hbl := h.heap.mem_live ((hnew b).mpr (.inr hbn))
    rcases h9 with h9 | h9
    · exact hdj b (h9 ▸ hb) hbn
    · have hpos := (hla.2.2 b hbl).2.2.2.2.1
      have hx := ((h9 b hb).2.2 0 hpos).1
      have hin := h.heap.blk ((hnew b).mpr (.inr hbn)) (inRange_lt hpos)
      rcases hx with hx | hx | ⟨y, hy, hx⟩
      · exact hin.2 hx
      · exact not_none_of_some hin.1 hx
      · exact h.heap.off_block hbl (h.heap.mem_live (hsub y hy)) (fun he => hdj y hy (he ▸ hbn)) (inRange_lt hpos) hx
  refine ⟨σ', v', h3, h4, h2, ?_⟩
  have key := h.swap h0 hc h1 (bs := v.block 16) (new' := v'.block 16 ++ N) (W := InRange (reg d .rdi) 16)
    (txt' := (Lst.mk v' ws).txt ++ T) (fun q hq => hq.symm) (fun q hq => hq) hdr
    (fun q hq => h10 q ⟨_, List.mem_singleton_self _, hq⟩) hsub (fun b => ?_) (fun b hb => ?_) h12 h13 fun t ht => ?_
  · exact ⟨key.1, hnb, key.2⟩
  · rw [hmem, List.mem_append, hnew]
    constructor
    · rintro (hb | ⟨hb, hn⟩)
      · exact .inr (.inl hb)
      · exact (Classical.em (b ∈ N)).elim (fun hN => .inr (.inr hN)) fun hN => .inl ⟨hb, fun hx => hx.elim hn hN⟩
    · rintro (⟨hb, hn⟩ | hb | hb)
      · exact .inr ⟨hb, fun hx => hn (.inl hx)⟩
      · exact .inl hb
      · exact .inr ⟨h.heap.mem_live ((hnew b).mpr (.inr hb)), fun hx => hdj b hx hb⟩
  · rcases List.mem_append.mp hb with hb | hb
    · rcases h9 with h9 | h9
      · exact .inl (hsub b (h9 ▸ hb))
      · refine .inr ⟨fun q hq => ?_, ?_⟩
        · obtain ⟨i, hi, rfl⟩ := exists_off hq
          exact ((h9 b hb).2.2 i hi).1
        · exact (h1.2.2.1.2.2 b ((hmem b).mpr (.inl hb))).2.2.2.2.1
    · exact .inl ((hnew b).mpr (.inr hb))
  · rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
      have hb' : b ∈ v'.block 16 := hb
      have e : b = (v'.ptr, 16 * v'.cap.toNat) := by
        unfold VecHdr.block at hb'
        split at hb'
        · cases hb'
        · exact List.mem_singleton.mp hb'
      refine ⟨⟨b, List.mem_append_left _ hb, .self b _ ?_⟩, .inr ?_⟩
      · rw [wBytes_length, hws, e]
        simp only
        have := hkeep _ h3
        omega
      · intro i hi
        have hi' : i < 16 * keep := by rw [wBytes_length, hws] at hi; omega
        have hne : v.cap ≠ 0 := fun hz' => by rw [hz hz'] at hi'; omega
        have hbv : (v.ptr, 16 * v.cap.toNat) ∈ v.block 16 := by
          unfold VecHdr.block
          rw [ite_eq_right hne]
          exact List.mem_singleton_self _
        have h14 := (h.heap.txt _ (hold _ hbv)).2 i hi
        have h15 := h7 i (by simpa [NativeRustcX64.bytesOf] using hi')
        rw [e]
        rw [h15]
        simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
        rw [h14]
        rfl
    · obtain ⟨h14, x, hx, hin⟩ := hT t ht
      refine ⟨⟨x, List.mem_append_right _ hx, hin⟩, .inl ⟨h14, fun i hi ⟨y, hy, hq⟩ => ?_⟩⟩
      exact h.heap.off_block (h.heap.mem_live ((hnew x).mpr (.inr hx))) (h.heap.mem_live (hsub y hy))
        (fun he => hdj y hy (he ▸ hx)) (hin.byte hi) hq

end

end

end ProverAsm.Layout.X64.Sources
