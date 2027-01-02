module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecRead
public import ProverAsm.Whir.Rec.OpenFirst.Cx
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# Any cut in the middle of the openings of level 0, at a state with two threads

`MidData` is the plain data of a state after the one of `RecTwo.lean`: the sizes of the blocks that the library gave out since, the words of the frame, the words and the other data in the new blocks, and the blocks that
the call holds. `MidData.Ok` is what a kernel computation checks of it. Then:

- `mid_state`: the state is there, and the data is in its memory;
- `mid_kept`, `mid_word`, `mid_usize`, `mid_big`: what a cut says of the call, of the frame, of the words and of the data;
- `mid_cx`: `OpenCx` holds there, for the queries `5`, `3`, `5`.

The state at directive 3244 is taken to be this state too. The state is built, not reached by a run.
-/

namespace ProverAsm.Witness.RecTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (HeapInv)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Whir.Rec.OpenFirst
open ProverAsm.Witness.Commit (Ent w usizeAt_of noWrap_of LayOk)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

@[expose] public section

/-- **The plain data of a state in the middle.** `frame`: offset and value of each word of the frame. `words`: address and value of each word in a new block. `big`: where the other data is. -/
structure MidData where
  sizes : List Nat
  blocks : List (BitVec 64 × Nat)
  frame : List (Nat × Nat)
  words : List (BitVec 64 × Nat)
  big : List (BitVec 64 × Nat)
  held : List (BitVec 64 × Nat)

namespace MidData

def ws (K : MidData) : List (BitVec 64 × Nat) := K.frame.map (fun p ↦ (off rspB p.1, p.2)) ++ K.words
def lay (K : MidData) : List (BitVec 64 × Nat) := K.ws.map (fun p ↦ (p.1, 8)) ++ K.big
/-- The data written, with the bytes `bs` of `big`. -/
def es (K : MidData) (bs : List (List UInt8)) : List Ent := K.ws.map (fun p ↦ (p.1, 8, w p.2)) ++ List.zipWith (fun b c ↦ (b.1, b.2, c)) K.big bs

/-- What a kernel computation checks. -/
structure Ok (K : MidData) : Prop where
  blocks : blocksAt (nexts bump0 RecTwo.sizes) K.sizes = K.blocks
  sizes : (∀ n ∈ K.sizes, 0 < n) ∧ nexts (nexts bump0 RecTwo.sizes) K.sizes ≤ 0x1fffff00
  lay : LayOk K.lay
  lt : ∀ p ∈ K.ws, p.2 < 2 ^ 64
  place : ∀ r ∈ K.lay, (0x212FE180 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x21300008) ∨ ∃ b ∈ K.blocks, r.1.toNat ≥ b.1.toNat ∧ r.1.toNat + r.2 ≤ b.1.toNat + b.2
  low : ∀ b ∈ K.blocks ++ K.held, b.1.toNat + b.2 ≤ 0x20000000 ∧ 0 < b.2
  live : ∀ b ∈ K.held, b ∈ K.blocks ++ RecTwo.blocks
  apart : K.held.Pairwise fun b b' ↦ b.1.toNat + b.2 ≤ b'.1.toNat ∨ b'.1.toNat + b'.2 ≤ b.1.toNat
  old : ∀ b ∈ K.held, b ∈ K.blocks ∨ b ∈ (taken ++ ofBasis) ++ [(hProof, 64)]
  saved : ∀ o ∈ [7768, 7776, 7784, 7792, 7800, 7808], (o, 0) ∈ K.frame
  fixed : ∀ p ∈ fixedW ++ recWitnessWords.map (fun p ↦ (p.1, dataW.getD (p.2 / 8) 0)), p ∈ K.frame

end MidData

end

public section

section
variable [Kraken.Labels] [End] {G C : Label → Nat} {σ σ' : RtState} {d d' : DataMem} {S : Nat} {K : MidData} {bs : List (List UInt8)} {m : MachineData} {x : In}

omit [Kraken.Labels] [End] in
theorem MidData.es_lay (hb : bs.map List.length = K.big.map (·.2)) : (K.es bs).map (fun e ↦ (e.1, e.2.1)) = K.lay ∧ ∀ e ∈ K.es bs, e.2.2.length = e.2.1 := by
  have key : ∀ (big : List (BitVec 64 × Nat)) (bs : List (List UInt8)), bs.map List.length = big.map (·.2) →
      (List.zipWith (fun b c ↦ ((b.1, b.2, c) : Ent)) big bs).map (fun e ↦ (e.1, e.2.1)) = big ∧ ∀ e ∈ List.zipWith (fun b c ↦ ((b.1, b.2, c) : Ent)) big bs, e.2.2.length = e.2.1 := by
    intro big
    induction big with
    | nil => intro bs _; simp
    | cons b big ih =>
      intro bs h
      rcases bs with _ | ⟨c, bs⟩
      · cases h
      · simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := ih bs h.2
        rw [List.zipWith_cons_cons, List.map_cons, h1]
        refine ⟨rfl, fun e he ↦ ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact h.1
        · exact h2 e he
  obtain ⟨h1, h2⟩ := key K.big bs hb
  unfold MidData.es MidData.lay
  refine ⟨?_, fun e he ↦ ?_⟩
  · rw [List.map_append, h1, List.map_map]
    rfl
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
      exact NativeRustc.length_wordBytes _
    · exact h2 e he

/-- **The state in the middle.** -/
theorem mid_state (hK : K.Ok) (hb : bs.map List.length = K.big.map (·.2)) (hF : HostFacts G C) (H : Grown G C σ d blocks) (hi : HeapInv σ d (nexts bump0 sizes)) :
    ∃ σ' d', Grown G C σ' d' (K.blocks ++ blocks) ∧ HeapInv σ' d' (nexts (nexts bump0 sizes) K.sizes) ∧ Later σ σ' d d' K.blocks (K.es bs) ∧ ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2 := by
  obtain ⟨l1, l2⟩ := K.es_lay hb
  have h := H.more hF hi (ns := K.sizes) (es := K.es bs) hK.sizes.1 hK.sizes.2 l2 (by rw [l1]; exact hK.lay) fun e he ↦ by
    rcases hK.place (e.1, e.2.1) (l1 ▸ List.mem_map.mpr ⟨e, he, rfl⟩) with h | ⟨b, hb, h⟩
    · exact .inl ⟨Nat.le_trans (by decide) h.1, Nat.le_trans h.2 (by decide)⟩
    · exact .inr ⟨b, List.mem_append_left _ (hK.blocks ▸ hb), h⟩
  rw [hK.blocks] at h
  exact h

theorem mid_usize (hK : K.Ok) (hd' : ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2) {a : BitVec 64} {n : Nat} (h : (a, n) ∈ K.ws) : UsizeAt d' a n :=
  usizeAt_of (hd' (a, 8, w n) (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))) (hK.lt _ h)

theorem mid_fr (hK : K.Ok) (hd' : ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2) {o n : Nat} (h : (o, n) ∈ K.frame) : UsizeAt d' (off rspB o) n :=
  mid_usize hK hd' (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))

/-- A word of the frame. -/
theorem mid_word (hK : K.Ok) (hd' : ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2) (hm : m.dmem = d') {o n : Nat} (h : (o, n) ∈ K.frame) : FrWord (mR d) o n m := by
  unfold FrWord
  rw [fr_at, hm]
  exact ProverAsm.Bus.X64.wordAt_of_usizeAt (mid_fr hK hd' h)

/-- **The call, in the middle.** -/
theorem mid_kept {rt : Runtime} (hK : K.Ok) (hb : bs.map List.length = K.big.map (·.2)) (hF : HostFacts G C) (hT : ThreadFacts C) (H : Grown G C σ d blocks) (H' : Grown G C σ' d' (K.blocks ++ blocks))
    (L : Later σ σ' d d' K.blocks (K.es bs)) (hd' : ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2) (hi : rt.Inv σ' d') (hS : S ≤ 0xF0000) (hS' : recFrame ≤ S) (hm : m.dmem = d') (hsp : rspOf m = rspB) (hdf : m.df = false) :
    CallKept rt S σ 2 pE wE (tbE 0) cellW (scW C) recFrame ((ra x).owned ++ (ra x).psBufs.blocks) (ra x).ps (mR d) σ' (scW C).lines K.held m := by
  have hs : StackAt (mR d) S 0x21210008 0x21300008 := stack_at hS
  have hfr : recFrame = 7816 := rfl
  obtain ⟨l1, -⟩ := K.es_lay hb
  refine L.kept_call hF hT H H' hi rfl hm hs (fun e he ↦ ?_) (fun b hb ↦ ?_) (by rw [hsp, ← rsp_eq d]; rfl) hdf (fun r hr ↦ ?_) (fun b hb hl ↦ ?_) ⟨fun b hb ↦ ?_, ?_, fun b hb ↦ ?_⟩ fun b hb ↦ ?_
  · refine (hK.place (e.1, e.2.1) (l1 ▸ List.mem_map.mpr ⟨e, he, rfl⟩)).imp_left fun h q hq ↦ ?_
    dsimp only at h
    have h1 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    refine (NativeRustcX64.Sym.inRange_iff (by rw [hs.sub]; omega)).mpr ?_
    rw [hs.sub]
    omega
  · have := (hK.low b (List.mem_append_left _ hb)).1
    omega
  · have hw : ∀ {y : BitVec 64} (o : Nat), y = off rspB o → o ∈ [7768, 7776, 7784, 7792, 7800, 7808] → ProverAsm.Runtime.WordAt d' y 8 0 := fun o e h ↦ by
      rw [e]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt (mid_fr hK hd' (hK.saved o h))
    have key : ∀ r ∈ pushed (mR d), ProverAsm.Runtime.WordAt d' r.2 8 0 ∧ reg (mR d) r.1 = 0 := by
      have e : pushed (mR d) = [(.rbx, 0x21300008 - 48#64), (.r12, 0x21300008 - 40#64), (.r13, 0x21300008 - 32#64), (.r14, 0x21300008 - 24#64), (.r15, 0x21300008 - 16#64), (.rbp, 0x21300008 - 8#64)] := rfl
      rw [e]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨hw 7768 (by decide) (by decide), rfl⟩, ⟨hw 7776 (by decide) (by decide), rfl⟩, ⟨hw 7784 (by decide) (by decide), rfl⟩, ⟨hw 7792 (by decide) (by decide), rfl⟩,
        ⟨hw 7800 (by decide) (by decide), rfl⟩, ⟨hw 7808 (by decide) (by decide), rfl⟩⟩
    obtain ⟨k1, k2⟩ := key r hr
    rw [k2]
    exact k1
  · refine (hK.old b hb).resolve_left fun hn ↦ ?_
    have h2 := (hK.low b (List.mem_append_left _ hn)).2
    exact H.apart.1 b hl 0 h2 (L.from' b hn _ (ProverAsm.Runtime.inRange_add h2))
  · exact (H'.live b).2 (.inl (hK.live b hb))
  · exact hK.apart.imp fun h ↦ h
  · have h1 := (hK.low b (List.mem_append_right _ hb)).1
    exact hs.off (by unfold NoWrap; omega) (.inl (by omega))
  · exact (hK.low b (List.mem_append_right _ hb)).2

/-- **The kept words of the frame.** -/
theorem mid_fixed (hK : K.Ok) (hb : bs.map List.length = K.big.map (·.2)) (hF : HostFacts G C) (H : Grown G C σ d blocks) (L : Later σ σ' d d' K.blocks (K.es bs)) (hd : ∀ e ∈ esR x, HoldsAt d e.1 e.2.2)
    (hd' : ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2) (hm : m.dmem = d') (hsp : rspOf m = rspB) : RecFixed (ra x) (mR d) m := by
  obtain ⟨l1, -⟩ := K.es_lay hb
  have rW : ∀ p ∈ fixedW ++ recWitnessWords.map (fun p ↦ (p.1, dataW.getD (p.2 / 8) 0)), ProverAsm.Runtime.WordAt d' (off rspB p.1) 8 p.2 := fun p hp ↦
    ProverAsm.Bus.X64.wordAt_of_usizeAt (mid_fr hK hd' (hK.fixed p hp))
  have harg : ProverAsm.Runtime.WordAt d' (off rspB 7824) 8 aPs.toNat := by
    have h1 : ProverAsm.Runtime.WordAt d (off rspB 7824) 8 aPs.toNat := ProverAsm.Bus.X64.wordAt_of_usizeAt (uW hd (a := off rspR 8) (n := aPs.toNat) (by decide +kernel))
    refine h1.of_agree fun i hi ↦ ?_
    have e : (off rspB 7824 + BitVec.ofNat 64 i).toNat = 0x21300010 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (off rspB 7824).toNat = 0x21300010 by decide]
      omega
    refine L.same _ (fun ho ↦ free_own hF (.inl ⟨by omega, by omega⟩) (H.own (by omega) ho)) fun e' he hq ↦ ?_
    rcases hK.place (e'.1, e'.2.1) (l1 ▸ List.mem_map.mpr ⟨e', he, rfl⟩) with h | ⟨b, hb, h2, h3⟩
    · dsimp only at h
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      omega
    · have h4 := (hK.low b (List.mem_append_left _ hb)).1
      dsimp only at h2 h3
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      omega
  refine ⟨by rw [hsp, ← rsp_eq d]; rfl, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hm, hsp]
    exact (fixed_eq p hp).elim (fun h ↦ rW p (List.mem_append_left _ h)) fun h ↦ h ▸ harg
  · have h : wordOf (mR d).dmem (off (ra x).data p.2) 8 = dataW.getD (p.2 / 8) 0 := witness_words hd p hp
    rw [h, hm, hsp]
    exact rW (p.1, dataW.getD (p.2 / 8) 0) (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

/-- **What the opening reads of the state at directive 3244.** -/
theorem mid_cx (hK : K.Ok) (hd : ∀ e ∈ esR x, HoldsAt d e.1 e.2.2) (hd' : ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2) (hm : m.dmem = d') (hf : RecFixed (ra x) (mR d) m)
    (hq : ∀ p ∈ [(off hQ (8 * 0), 5), (off hQ (8 * 1), 3), (off hQ (8 * 2), 5)], p ∈ K.words) : OpenCx (ra x) (mR d) m ownQ hQ 24 qs3 := by
  have uW' : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ K.words → UsizeAt m.dmem a n := fun h ↦ hm ▸ mid_usize hK hd' (List.mem_append_right _ h)
  refine ⟨hf, ⟨List.mem_cons_self, by decide, ⟨noWrap_of (by decide), fun i hi ↦ ?_⟩, by decide⟩, List.cons_ne_nil _ _, by decide, by rw [show dom (ra x) = 11 from rfl]; decide, fun b hb ↦ ?_⟩
  · have hi : i < 3 := hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [uW' (n := 5) (hq _ (by simp)), uW' (n := 3) (hq _ (by simp)), uW' (n := 5) (hq _ (by simp))]
  · unfold RecArgs.openedBlocks at hb
    rw [show (ra x).taken (mR d).dmem = taken from taken_eq hd] at hb
    have h0 : wordOf (mR d).dmem (ra x).data 8 = 0 := wordW hd (a := aData) (by decide +kernel)
    rw [h0] at hb
    have h1 : ∀ b ∈ taken, b.1 ≠ hStack → b ∈ ownQ := by decide +kernel
    have h2 := List.mem_filter.mp hb
    have h3 : b.1 ≠ (ra x).stackBuf := by simpa using h2.2
    exact h1 b h2.1 h3

end

end

#guard_axioms mid_state
#guard_axioms mid_kept
#guard_axioms mid_fixed
#guard_axioms mid_cx

end ProverAsm.Witness.RecTwo
