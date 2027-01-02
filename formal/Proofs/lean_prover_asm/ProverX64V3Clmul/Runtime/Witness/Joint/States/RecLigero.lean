module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecMid
public import ProverAsm.Whir.Rec.OpenLater.Pre
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The entry of `LigeroWitness::open`, at a state with two threads

`ligero_open_two`: the precondition `OpenPre` of `LigeroWitness::open` holds at a state that follows the one of `RecTwo.lean`, at the call of the recursive prover's body (directive 3318): the result at `3136(%rsp)`, the
commitment of a later level at `1680(%rsp)`, its four buffers and the queries in blocks of the library, and the pool ready for two threads.

- The commitment is that of level 1 of the ladder (`2 ^ 6` rows at the rate `1 / 16`, 16 lanes) for any polynomial. Its codeword is kept whole.
- The queries are `5`, `3`, `5`: one comes twice, and they are not in order.

The state is built, not reached by a run.
-/

namespace ProverAsm.Witness.RecTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (HeapInv)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Witness.Commit (Ent w usizeAt_of noWrap_of LayOk)
open ProverAsm.Contract.Commit (length_flatMap_toBytes length_nttTables)
open ProverAsm.Witness.WhirPre (length_flatMap_E length_flatMap_digest)
open ProverAsm.Model.Whir.Recursive (wordAt ligeroCommitExt)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open ProverAsm.Whir.Rec.OpenLater (openArgs)
open ProverX64V3Clmul.Whir.Open (OpenPre)

set_option maxRecDepth 100000

@[expose] public section

/-- The level whose commitment is opened: level 1. -/
abbrev lev1 : Whir.Level := ⟨4, 4, 56⟩

abbrev lEv : BitVec 64 := 0x10199ef0
abbrev lTb : BitVec 64 := 0x1019a0c0
abbrev lNodes : BitVec 64 := 0x101a90d0
abbrev lCode : BitVec 64 := 0x101b90c0

/-- The polynomial's lanes, the word of the commitment, and its codeword. -/
def laneL (poly : Array E) (c : Nat) : Array K := (List.range (2 ^ 6)).toArray.map fun x ↦ wordAt poly (x * (3 * 2 ^ 4) + c)
def wordL (poly : Array E) : Word := ligeroCommitExt poly 6 4 4
@[irreducible] def codeL (poly : Array E) : List K := List.ofFn (n := 2 ^ 10 * (3 * 2 ^ 4)) fun i ↦ codewordAt 10 4 (laneL poly) (i.val / (3 * 2 ^ 4)) (i.val % (3 * 2 ^ 4))

/-- The words of the `LigeroWitness`. -/
def ligeroW : List (Nat × Nat) :=
  [(1680, 0), (1688, 10), (1696, 48), (1704, 4), (1712, 4), (1720, 11), (1728, 49152), (1736, lCode.toNat), (1744, 49152), (1752, 55), (1760, lEv.toNat), (1768, 55), (1776, 10), (1784, lTb.toNat), (1792, 10),
    (1800, 2047), (1808, lNodes.toNat), (1816, 2047), (1824, 0), (1832, 1024), (1840, 48), (1848, 16)]

def ligeroK : MidData where
  sizes := [24, 440, 61440, 65504, 393216]
  blocks := [(hQ, 24), (lEv, 440), (lTb, 61440), (lNodes, 65504), (lCode, 393216)]
  frame := fixedW ++ recWitnessWords.map (fun p ↦ (p.1, dataW.getD (p.2 / 8) 0)) ++ [(7768, 0), (7776, 0), (7784, 0), (7792, 0), (7800, 0), (7808, 0)] ++ ligeroW
  words := [(off hQ (8 * 0), 5), (off hQ (8 * 1), 3), (off hQ (8 * 2), 5)]
  big := [(lEv, 440), (lTb, 61440), (lNodes, 65504), (lCode, 393216)]
  held := [(hQ, 24), (lEv, 440), (lTb, 61440), (lNodes, 65504), (lCode, 393216), (hProof, 64)]

def ligeroB (poly : Array E) : List (List UInt8) :=
  [(nttEvals 10).flatMap K.toBytes, (nttTables 10).flatMap K.toBytes, (cutNodes 10 (cutOf 10) (wordL poly)).flatMap KeccakHash.digestBytes, (codeL poly).flatMap K.toBytes]

/-- **The state at the entry of `open`**, in the memory `d`. -/
def mL (d : DataMem) : MachineData where
  regs := { rsp := 0x212FE178, rdi := 0x212FEDC0, rsi := 0x212FE810, rdx := 0x10199ec0, rcx := 3 }
  dmem := d

end

public section

theorem offs (a : BitVec 64) (i j : Nat) : off (off a i) j = off a (i + j) := by
  unfold off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ligeroK_ok : ligeroK.Ok := by
  constructor <;> decide +kernel

variable {poly : Array E}

theorem nodesL_len (W : Word) : (cutNodes 10 (cutOf 10) W).length = 2047 := by
  unfold cutNodes
  simp only [List.length_flatMap, List.length_map, List.length_range]
  decide

theorem codeL_len : (codeL poly).length = 49152 := by
  unfold codeL
  exact List.length_ofFn

theorem evalsL_len : (nttEvals 10).length = 55 := by decide

theorem ligeroB_len : (ligeroB poly).map List.length = ligeroK.big.map (·.2) := by
  show [_, _, _, _] = [440, 61440, 65504, 393216]
  rw [length_flatMap_toBytes, length_flatMap_toBytes, length_flatMap_digest, length_flatMap_toBytes, evalsL_len, length_nttTables, nodesL_len, codeL_len]

section
variable [Kraken.Labels] [End] {G C : Label → Nat} {σ σ' : RtState} {d d' : DataMem} {x : In}

/-- **The commitment of level 1 is in the frame and in the held blocks.** -/
theorem ligero_held (hd' : ∀ e ∈ ligeroK.es (ligeroB poly), HoldsAt d' e.1 e.2.2) :
    CommitmentHeld ligeroK.held (fr (mR d) 1680) ⟨lEv, lTb, lNodes⟩ poly 6 lev1 (mL d') ∧ frBuf (mR d) 1728 1736 (mL d') = [lCode] ∧ frBuf (mR d) 1752 1760 (mL d') = [lEv] ∧
      frBuf (mR d) 1776 1784 (mL d') = [lTb] ∧ frBuf (mR d) 1800 1808 (mL d') = [lNodes] ∧ wordOf d' (fr (mR d) 1680) 8 = 0 := by
  have hK := ligeroK_ok
  have uF : ∀ {o n : Nat}, (o, n) ∈ ligeroW → UsizeAt d' (off rspB o) n := fun h ↦ mid_fr hK hd' (List.mem_append_right _ h)
  have uG : ∀ {o n : Nat}, (o, n) ∈ ligeroW → wordOf d' (off rspB o) 8 = n := fun h ↦ (ProverAsm.Bus.X64.wordAt_of_usizeAt (uF h)).2
  have big : ∀ i (h : i < 4), HoldsAt d' (ligeroK.big[i]'h).1 ((ligeroB poly)[i]'h) := fun i h ↦ by
    refine hd' ((ligeroK.big[i]'h).1, (ligeroK.big[i]'h).2, (ligeroB poly)[i]'h) (List.mem_append_right _ ?_)
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    exacts [List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]
  have vec : ∀ {o cap len : Nat} {p : BitVec 64}, (o, cap) ∈ ligeroW → (o + 8, p.toNat) ∈ ligeroW → (o + 16, len) ∈ ligeroW → len ≤ cap ∧ cap < 2 ^ 63 ∧ p ≠ 0 ∧ p.toNat % 8 = 0 → VecAt d' (off rspB o) p len := fun h1 h2 h3 h ↦
    ⟨_, uF h1, by have := uF h2; rwa [show off rspB (_ + 8) = off (off rspB _) 8 from (offs _ _ _).symm] at this,
      by have := uF h3; rwa [show off rspB (_ + 16) = off (off rspB _) 16 from (offs _ _ _).symm] at this, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have h0 : wordOf d' (off rspB 1680) 8 = 0 := uG (by decide +kernel)
  have e : fr (mR d) 1680 = off rspB 1680 := fr_at _ _
  have hcode : VecKAt d' (off rspB 1728) lCode (codeL poly) :=
    ⟨by rw [codeL_len]; exact vec (cap := 49152) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide), noWrap_of (by rw [codeL_len]; decide), big 3 (by decide)⟩
  have hcw : CodewordBuf d' (off rspB 1680) = some (lCode, 393216) := by
    unfold CodewordBuf
    rw [h0, ite_eq_right (by decide), show off (off rspB 1680) 56 = off rspB 1736 from rfl, show off (off rspB 1680) 64 = off rspB 1744 from rfl, uG (o := 1736) (n := lCode.toNat) (by decide +kernel),
      uG (o := 1744) (n := 49152) (by decide +kernel)]
    rfl
  have held : ∀ {p : BitVec 64} {n k : Nat}, (p, n) ∈ ligeroK.held → k ≤ n → Held ligeroK.held p k := fun h h' ↦ .inr ⟨_, h, rfl, h'⟩
  have hN : (cutNodes 10 (cutOf 10) (wordL poly)).length = 2047 := nodesL_len _
  have buf : ∀ {c p : Nat} {n : Nat} {q : BitVec 64}, (c, n) ∈ ligeroW → (p, q.toNat) ∈ ligeroW → n ≠ 0 → frBuf (mR d) c p (mL d') = [q] := fun h1 h2 h ↦ by
    unfold frBuf bufAt
    rw [fr_at, fr_at, show (mL d').dmem = d' from rfl, uG h1, uG h2, ite_eq_right h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, buf (n := 49152) (by decide +kernel) (by decide +kernel) (by decide), buf (n := 55) (by decide +kernel) (by decide +kernel) (by decide),
    buf (n := 10) (by decide +kernel) (by decide +kernel) (by decide), buf (n := 2047) (by decide +kernel) (by decide +kernel) (by decide), h0⟩
  · show wordOf d' (off rspB 1680) 8 < 2
    rw [h0]
    decide
  · unfold codeL at hcode
    exact ⟨uF (o := 1688) (by decide +kernel), uF (o := 1696) (by decide +kernel), uF (o := 1704) (by decide +kernel), 4, 11, uF (o := 1712) (by decide +kernel), uF (o := 1720) (by decide +kernel), Nat.le_refl _, by decide,
      .inl ⟨uF (o := 1680) (by decide +kernel), lCode, hcode⟩⟩
  · exact ⟨⟨by rw [show (nttEvals (6 + lev1.logInvRate)).length = 55 from evalsL_len]; exact vec (o := 1752) (cap := 55) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide),
        noWrap_of (by rw [show (nttEvals (6 + lev1.logInvRate)).length = 55 from evalsL_len]; decide), big 0 (by decide)⟩,
      vec (o := 1776) (cap := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide), noWrap_of (by rw [length_nttTables]; decide), big 1 (by decide)⟩
  · exact ⟨by rw [show (cutNodes (6 + lev1.logInvRate) (cutOf (6 + lev1.logInvRate)) (ligeroCommitExt poly 6 lev1.fold lev1.logInvRate)).length = 2047 from hN]
              exact vec (o := 1800) (cap := 2047) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide),
      ⟨noWrap_of (by rw [show (cutNodes (6 + lev1.logInvRate) (cutOf (6 + lev1.logInvRate)) (ligeroCommitExt poly 6 lev1.fold lev1.logInvRate)).length = 2047 from hN]; decide), big 2 (by decide)⟩,
      uF (o := 1824) (by decide +kernel), uF (o := 1832) (by decide +kernel)⟩
  · show ∀ x ∈ CodewordBuf d' (off rspB 1680), _
    rw [hcw]
    rintro _ ⟨⟩
    exact ⟨_, Nat.le_refl _, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    exacts [⟨440, by decide +kernel⟩, ⟨61440, by decide +kernel⟩, ⟨65504, by decide +kernel⟩]
  · exact held (n := 440) (by decide +kernel) (by rw [show (nttEvals (6 + lev1.logInvRate)).length = 55 from evalsL_len])
  · exact held (n := 61440) (by decide +kernel) (by decide)
  · exact held (n := 65504) (by decide +kernel) (by rw [show (cutNodes (6 + lev1.logInvRate) (cutOf (6 + lev1.logInvRate)) (ligeroCommitExt poly 6 lev1.fold lev1.logInvRate)).length = 2047 from hN])
  · intro h1
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt h1).2.symm.trans h0
    omega

/-- **`OpenPre` holds at this state**, with two threads, for each runtime whose invariant holds there. -/
theorem ligero_open_two {rt : Runtime} {S Sr : Nat} (hF : HostFacts G C) (hT : ThreadFacts C) (H : Grown G C σ d blocks) (H' : Grown G C σ' d' (ligeroK.blocks ++ blocks)) (L : Later σ σ' d d' ligeroK.blocks (ligeroK.es (ligeroB poly)))
    (hE : RecEntry rt S σ 2 pE wE (tbE 0) cellW (scW C) (ra x) x.weight (mR d)) (hI : RecImage S σ 2 pE wE (tbE 0) cellW (scW C) (ra x) (mR d))
    (hd' : ∀ e ∈ ligeroK.es (ligeroB poly), HoldsAt d' e.1 e.2.2) (hi : rt.Inv σ' d') (hS : S ≤ 0xF0000) (hSr : Sr + (recFrame + 16) ≤ S) :
    OpenPre rt Sr σ' 2 pE wE cellW (scW C) (openArgs (mR d) ⟨lEv, lTb, lNodes⟩ poly 6 lev1 hQ qs3) (mL d') := by
  have hK := ligeroK_ok
  have hk := mid_kept (x := x) (m := { mL d' with regs := { rsp := 0x212FE180 } }) hK ligeroB_len hF hT H H' L hd' hi hS (by omega) rfl rfl rfl
  have hk1 : CallKept rt S σ 2 pE wE (tbE 0) cellW (scW C) (recFrame + 8) ((ra x).owned ++ (ra x).psBufs.blocks) (ra x).ps (mR d) σ' (scW C).lines ligeroK.held (mL d') :=
    { hk with rsp := (show (0x212FE178#64) = 0x21300008 - BitVec.ofNat 64 (recFrame + 8) by decide), df := rfl }
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ligero_held (d := d) (poly := poly) hd'
  have uQ : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ ligeroK.words → UsizeAt d' a n := fun h ↦ mid_usize hK hd' (List.mem_append_right _ h)
  refine ProverAsm.Whir.Rec.OpenLater.open_pre hE hI rfl hk1 hSr ?_ ?_ rfl rfl h1 (mid_word hK hd' rfl (by decide +kernel)) ⟨noWrap_of (by decide), fun i hi ↦ ?_⟩
    ⟨⟨24, Nat.le_refl _, by decide +kernel⟩, by decide, by decide⟩ ?_ rfl (by decide) (by decide) (by decide) (by decide)
  · rw [fr_at]
    rfl
  · rw [fr_at]
    rfl
  · have hi : i < 3 := hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [uQ (n := 5) (by decide +kernel), uQ (n := 3) (by decide +kernel), uQ (n := 5) (by decide +kernel)]
  · unfold laterBufs
    rw [show (mL d').dmem = d' from rfl, h6, ite_eq_left (by decide), h2, h3, h4, h5]
    decide

end

end

#guard_axioms ligero_open_two

end ProverAsm.Witness.RecTwo
