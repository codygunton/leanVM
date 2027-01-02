module

public import ProverAsm.Witness.StopRun
public import ProverAsm.Contract.Prove.ColdStatics
public import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Heavy

/-!
# A cold process whose heap is full (x86-64)

\`heap_full\`: the rest of the model library's heap is given to one block that no one holds. The bump word is then the heap's end. \`cold_full\`: a process that has made no setup (\`ColdAt\`) is still one then, and its stack still has the clauses of a setup's call.

Each allocation fails in such a process. This is a state of the model library's heap, and a real process may be in one like it.
-/

namespace ProverAsm.Witness.StopRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

public section

/-- **The rest of the heap is given out**: the runtime owns less, the live blocks are the same, and only the bump word and the size of the last block, `8` bytes past the old bump value, are changed. -/
theorem heap_full_out {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) (h1 : σ.tls 1 = 0) (hh : h ≤ 0x1fffffe0) :
    ∃ own' d', HeapInv ⟨own', σ.live, σ.tls, σ.thr, σ.arg⟩ d' 536870912 ∧ Full d' ∧ (∀ p, own' p → σ.own p) ∧ SameOutside d d' σ.own ∧ Kept d d' ∧
      ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) → ¬ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) → d'.get? p = d.get? p := by
  have hlo := hi.lo
  have hS : heapStart = 0x10000010 := rfl
  have hE : heapEnd = 0x20000000 := rfl
  have hal := hi.al
  obtain ⟨hs, xs, v, hw, hv, ht, ho⟩ := hi.owns
  obtain ⟨rfl, rfl⟩ := ht.none (by omega) h1
  have hbw : bumpW.toNat = 0x10000000 := rfl
  let n := 0x20000000 - h - 16
  have hn : n + h + 16 = 0x20000000 := by omega
  have hb : bumpNext h n = 536870912 := by unfold bumpNext; omega
  let a : BitVec 64 := BitVec.ofNat 64 (h + 8)
  have ha : a.toNat = h + 8 := by simp only [a, BitVec.toNat_ofNat]; omega
  let v1 : BitVec 64 := BitVec.ofNat 64 536870912
  let v2 : BitVec 64 := BitVec.ofNat 64 n
  have hv2 : v2.toNat = n := by simp only [v2, BitVec.toNat_ofNat]; omega
  let d' := put (put d bumpW v1) a v2
  have inB : ∀ p : BitVec 64, InRange bumpW 8 p → 0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008 := fun p hp ↦ by
    unfold InRange at hp
    rw [BitVec.toNat_sub, hbw] at hp
    have := p.isLt
    omega
  have inA : ∀ p : BitVec 64, InRange a 8 p → h + 8 ≤ p.toNat ∧ p.toNat < h + 16 := fun p hp ↦ by
    unfold InRange at hp
    rw [BitVec.toNat_sub, ha] at hp
    have := p.isLt
    omega
  have out : ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) → ¬ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) → d'.get? p = d.get? p := fun p h1 h2 ↦
    (put_out fun hp ↦ h2 (inA p hp)).trans (put_out fun hp ↦ h1 (inB p hp))
  have off : ∀ x k : Nat, x + k < 2 ^ 64 → (BitVec.ofNat 64 x + BitVec.ofNat 64 k).toNat = x + k := fun x k hx ↦ by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have ownB : ∀ p : BitVec 64, 0x10000000 ≤ p.toNat → p.toNat < 0x10000010 → σ.own p := fun p h1 h2 ↦ by
    have := hi.ownBump (p.toNat - 0x10000000) (by omega)
    rwa [show bumpW + BitVec.ofNat 64 (p.toNat - 0x10000000) = p from BitVec.eq_of_toNat_eq ((off 0x10000000 _ (by omega)).trans (by omega))] at this
  have offB : ∀ k < 16, (bumpW + BitVec.ofNat 64 k).toNat = 0x10000000 + k := fun k hk ↦ off 0x10000000 k (by omega)
  have wb : WordAt d' bumpW 8 536870912 := by
    have h0 : WordAt (put d bumpW v1) bumpW 8 v1.toNat := put_word d bumpW v1
    refine h0.of_agree fun i h8 ↦ put_out fun hp ↦ ?_
    have := inA _ hp
    rw [offB i (by omega)] at this
    omega
  have wt : WordAt d' thrW 8 0 := hv.of_agree fun i h8 ↦ by
    have e : (thrW + BitVec.ofNat 64 i).toNat = 0x10000008 + i := off 0x10000008 i (by omega)
    exact out _ (by omega) (by omega)
  have bnd := hw.bounds
  have hdr : ∀ p, InHdr hs p → 0x10000018 ≤ p.toNat ∧ p.toNat < h := fun p ⟨b, hb', hp⟩ ↦ by
    have := bnd b hb'
    unfold InRange at hp
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hp
    have := p.isLt
    omega
  have keepH : ∀ p, InHdr hs p → d'.get? p = d.get? p := fun p hp ↦ by
    have := hdr p hp
    exact out p (by omega) (by omega)
  have kept : Kept d d' := fun p hp ↦ put_kept _ _ _ p (put_kept _ _ _ p hp)
  let own' : BitVec 64 → Prop := fun p ↦ InRange bumpW 16 p ∨ (536870912 ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr ([] ++ (hs ++ [h + 8])) p
  have sub : ∀ p, own' p → σ.own p := fun p hp ↦ by
    rw [ho]
    rcases hp with hp | hp | ⟨b, hb', hp⟩
    · exact .inl hp
    · omega
    · rw [List.nil_append, List.mem_append, List.mem_singleton] at hb'
      rcases hb' with hb' | rfl
      · exact .inr (.inr ⟨b, hb', hp⟩)
      · have := inA p hp
        exact .inr (.inl (by omega))
  refine ⟨own', d', ?_, ⟨wb, wt⟩, sub, fun p hp ↦ ?_, kept, out⟩
  · exact {
      bump := wb
      lo := by decide
      hi := by decide
      al := by decide
      ownBump := fun i hi' ↦ .inl (LibcWitness.inRange_ofNat hi' (by decide))
      free := fun p h1 h2 ↦ by omega
      live := fun b hb' ↦ by
        obtain ⟨l1, l2, l3, l4⟩ := hi.live b hb'
        have hb8 : ∀ i < 8, (b.1 - 8#64 + BitVec.ofNat 64 i).toNat = b.1.toNat - 8 + i := fun i h8 ↦ by
          have e : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_add, BitVec.toNat_sub, e]
          have := b.1.isLt
          have : (8#64).toNat = 8 := rfl
          omega
        refine ⟨l1, by omega, l3.of_agree fun i h8 ↦ ?_, fun i h8 ↦ ?_⟩
        · have := hb8 i h8
          exact out _ (by omega) (by omega)
        · rcases (ho _).1 (l4 i h8) with hp | hp | hp
          · exact .inl hp
          · have := hb8 i h8
            omega
          · obtain ⟨c, hc, hp⟩ := hp
            exact .inr (.inr ⟨c, List.mem_append_right _ (List.mem_append_left _ hc), hp⟩)
      owns := ⟨hs ++ [h + 8], [], 0, hb ▸ hw.snoc (n := n) keepH (hv2 ▸ put_word _ a v2), wt, ⟨ht.1, ht.2.1, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ Iff.rfl⟩ }
  · refine out p (fun h1 ↦ hp (ownB p h1.1 (by omega))) fun h1 ↦ hp ((hi.free p (by omega) (by omega)).1)

/-- **The heap is full where the bump value is its end**, if no thread has started. -/
theorem full_of_inv {σ : RtState} {d : DataMem} (hi : HeapInv σ d 536870912) (h1 : σ.tls 1 = 0) : Full d := by
  obtain ⟨_, _, _, -, hv, ht, -⟩ := hi.owns
  obtain ⟨rfl, rfl⟩ := ht.none (by decide) h1
  exact ⟨hi.bump, hv⟩

/-- The same, where only bytes that the runtime owned are changed. -/
theorem heap_full {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) (h1 : σ.tls 1 = 0) (hh : h ≤ 0x1fffffe0) :
    ∃ own' d', HeapInv ⟨own', σ.live, σ.tls, σ.thr, σ.arg⟩ d' 536870912 ∧ Full d' ∧ (∀ p, own' p → σ.own p) ∧ SameOutside d d' σ.own ∧ Kept d d' := by
  obtain ⟨own', d', a1, a2, a3, a4, a5, -⟩ := heap_full_out hi h1 hh
  exact ⟨own', d', a1, a2, a3, a4, a5⟩

variable [Kraken.Labels] {I : Image} {B S off : Nat} {σ : RtState} {tb : BitVec 64} {line : BitVec 64 × Nat} {m : MachineData}

omit [Kraken.Labels] in
private theorem cold_sub : coldObjs ⊆ setupObjs := by decide +kernel

/-- **A process that has made no setup is still one when its heap is full.** -/
theorem cold_full (h : ColdAt I (wrt B) σ tb off line m) (hI : setupImage.Sub I) (hs : SetupStack I S σ tb line m) {x : Nat} (hi : HeapInv σ m.dmem x) (hx : x ≤ 0x1fffffe0) :
    ∃ own' d', ColdAt I (wrt B) ⟨own', σ.live, σ.tls, σ.thr, σ.arg⟩ tb off line { m with dmem := d' } ∧
      SetupStack I S ⟨own', σ.live, σ.tls, σ.thr, σ.arg⟩ tb line { m with dmem := d' } ∧ Full d' ∧ SameOutside m.dmem d' σ.own ∧ (∀ p, (d'.get? p).isSome → (m.dmem.get? p).isSome) := by
  obtain ⟨own', d', hi', hf, sub, same, kept⟩ := heap_full hi (h.threads 1 Nat.one_pos) hx
  have ownm : ∀ p, σ.own p → p.toNat < 0x20000000 := fun p hp ↦ by
    obtain ⟨hs, xs, v, hw, -, ht, ho⟩ := hi.owns
    have hhi := hi.hi
    have hE : heapEnd = 0x20000000 := rfl
    have rg : ∀ {a k : Nat} {q : BitVec 64}, InRange (BitVec.ofNat 64 a) k q → a + k ≤ 0x20000000 → q.toNat < 0x20000000 := fun {a k q} hq hk ↦ by
      unfold InRange at hq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hq
      have := q.isLt
      omega
    rcases (ho p).1 hp with hp | hp | ⟨b, hb, hp⟩
    · exact rg (a := 0x10000000) hp (by decide)
    · omega
    · have := all_bounds hw ht b hb
      exact rg hp (by omega)
  have ag : ∀ r ∈ imageRegions I tb, ∀ q, InRange r.1 r.2 q → d'.get? q = m.dmem.get? q := fun r hr q hq ↦ same q ((h.image r hr).2 q hq).1
  obtain ⟨v1, v2, v3, v4, v5⟩ := cold_values (tb := tb) (d := m.dmem) (d' := d') fun o ho q hq ↦ ag _ (Obj.region (setupObj_in hI (cold_sub ho))) q hq
  have fx : ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → d'.get? q = m.dmem.get? q := fun r hr ↦ ag r (fixed_region hr)
  obtain ⟨-, ⟨a1, a2, a3⟩, g1, g2, g3⟩ := h.run
  refine ⟨own', d', {
    run := ⟨⟨_, hi'⟩, ⟨fun b hb i h8 ho ↦ a1 b hb i h8 (sub _ ho), a2, fun b hb ↦ ⟨fun i h8 ↦ kept _ ((a3 b hb).1 i h8), (a3 b hb).2⟩⟩,
      fun l hl ↦ ⟨(g1 l hl).1.of_agree fun i h8 ↦ same _ ((g1 l hl).2.2 i h8), (g1 l hl).2.1, fun i h8 ho ↦ (g1 l hl).2.2 i h8 (sub _ ho)⟩, g2, g3⟩
    once := v3 h.once
    std := v1 h.std
    worker := v5 h.worker
    threads := h.threads
    scratch := scratch_after h.scratch h.run.2.1 (fun q hq ↦ same q ((h.scratch 0 Nat.one_pos).2.2.2.1 q hq).1) (fun q hm _ ↦ kept q hm) (fun _ hb ↦ hb) rfl
      (fun q _ hn ho ↦ hn (sub q ho)) fun b hb hn ↦ absurd hb hn
    panic := v4 h.panic
    random := v2 h.random
    file := h.file.of_same fx
    loader := h.loader.of_same fx
    image := fun r hr ↦ ⟨fun i h8 ↦ kept _ ((h.image r hr).1 i h8), fun q hq ↦ ⟨fun ho ↦ ((h.image r hr).2 q hq).1 (sub q ho), ((h.image r hr).2 q hq).2⟩⟩
    hole := fun p hp ↦ by
      have h1 : 2 ^ 62 ≤ p.toNat := hp.1
      show (d'.get? p).isNone = true
      rw [same p fun ho ↦ by have := ownm p ho; omega]
      exact h.hole p hp }, ⟨⟨hs.stack.1, hs.stack.2.1, fun i h8 ↦ kept _ (hs.stack.2.2 i h8)⟩, fun q hq ↦ ⟨fun ho ↦ (hs.off q hq).1 (sub q ho), (hs.off q hq).2⟩, hs.got, hs.df, hs.align⟩, hf, same, fun p hp ↦ ?_⟩
  by_cases ho : σ.own p
  · obtain ⟨_, _, _, hw, hv, ht, hq⟩ := hi.owns
    rcases (hq p).1 ho with h1 | h1 | h1
    · obtain ⟨e, h16⟩ := LibcWitness.eq_add_of_inRange h1
      generalize (p - bumpW).toNat = i at e h16
      subst e
      by_cases h8 : i < 8
      · exact hi.bump.1 i h8
      · have := hv.1 (i - 8) (by omega)
        rwa [show thrW = bumpW + BitVec.ofNat 64 8 by decide, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
    · exact (hi.free p h1.1 h1.2).2
    · obtain ⟨rfl, rfl⟩ := ht.none (Nat.lt_of_le_of_lt hi.hi (by decide)) (h.threads 1 Nat.one_pos)
      exact Walk.mapped hw p h1
  · rwa [same p ho] at hp

end

#guard_axioms heap_full
#guard_axioms cold_full

end ProverAsm.Witness.StopRun
