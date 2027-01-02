module

public import ProverX64V3Clmul.KeccakGkr.WitLayer.Spec
public import ProverX64V3Clmul.KeccakGkr.Prove.Run
public import ProverX64V3Clmul.KeccakGkr.Prove.Shape
public import ProverX64V3Clmul.Hints.Words
public import ProverAsm.Model.KeccakGkr.Witness.Equiv
public import ProverAsm.Model.KeccakGkr.Open.Commit
import ProverAsm.Heavy

/-!
# C9.05: the words of a layer

`layer_spec` (`Spec.lean`) says which block `Witness::layer` returns, for any words, and allows a stop. Here the witness is the one that `from_committed` rebuilds from the
committed column:

- `extentAt_ext`: an extent as `ExtentAt` lays it out is an extent as `layer` reads it.
- `witAt_rebuilt`: so is the rebuilt witness: one extent from block `0`, and the padding after it.
- `rebuilt_block`: each block of a round up to `24` exists in it, and it is the model's `layer`. So no stop is reached (`layer_run`).
- `layerWords_holds`: the words are the input states and the states before χ (`fromCommitted_layer`).
-/

namespace ProverX64V3Clmul.KeccakGkr.WitLayer

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.KeccakGkr.Witness
open ProverX64V3Clmul.KeccakGkr.WitnessLayer

@[expose] public section

section

variable {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64}

/-- A laid-out number as the executor's word. -/
theorem kword_of_natAt {v : Nat} (h : NatAt R d a 8 v) : KeccakF.WordAt d a (BitVec.ofNat 64 v) :=
  Hints.kword_of_wordAt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]; exact Prove.wordAt_of_natAt h)

theorem natAt_in {n v : Nat} (h : NatAt R d a n v) {i : Nat} (hi : i < n) : R (a + BitVec.ofNat 64 i) :=
  h.2.2 i (by simpa [leBytes] using hi)

/-- An extent of the model, its words at `p`, as `layer` reads it. -/
def extV (p : BitVec 64) (e : Extent) : Ext := ⟨p, Prove.blockWords * e.blocks, e.first, e.blocks, fun i ↦ (e.words i).toBitVec⟩

/-- **An extent in memory**: its header's words, its data, and that all its bytes lie in `R`. -/
theorem extentAt_ext {e : Extent} (h : Prove.ExtentAt R d a e) (hs : e.first + e.blocks < 2 ^ 64) :
    ∃ (p : BitVec 64) (cap : Nat), cap < 2 ^ 63 ∧ KeccakF.WordAt d a (BitVec.ofNat 64 cap) ∧ ExtHdr d a (extV p e) ∧ ExtOk d (extV p e) ∧
      (∀ i < 8 * (Prove.blockWords * e.blocks), R (p + BitVec.ofNat 64 i)) ∧ ∀ i < 40, R (a + BitVec.ofNat 64 i) := by
  obtain ⟨⟨cap, ptr, h0, h8, h16, -, hcap, hne, -, hfit, hel⟩, hf, hb⟩ := h
  rw [List.length_map, List.length_range] at h16 hfit
  have hptr : ptr < 2 ^ 64 := h8.1
  have hel' : ∀ j < Prove.blockWords * e.blocks, NatAt R d (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (8 * j)) 8 (e.words j).toNat := fun j hj ↦ by
    have := hel j (by simpa using hj)
    rw [List.getElem_map, List.getElem_range, BitVec.ofNat_add] at this
    exact this
  refine ⟨BitVec.ofNat 64 ptr, cap, hcap, kword_of_natAt h0, ⟨kword_of_natAt h8, kword_of_natAt h16, kword_of_natAt hf, kword_of_natAt hb⟩,
    ⟨hs, by show Prove.blockWords * e.blocks < _; omega, by show (BitVec.ofNat 64 ptr).toNat + 8 * (Prove.blockWords * e.blocks) ≤ _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptr]; exact hfit,
      fun j hj ↦ Prove.wordAt_of_natAt (hel' j hj)⟩, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have := natAt_in (hel' (i / 8) (by omega)) (i := i % 8) (by omega)
    rwa [Prove.add_add_ofNat, Nat.div_add_mod] at this
  · have hq : ∀ o, (∀ t < 8, R (at' a o + BitVec.ofNat 64 t)) → o ≤ i → i < o + 8 → R (a + BitVec.ofNat 64 i) := fun o h h1 h2 ↦ by
      have := h (i - o) (by omega)
      rwa [at', Prove.add_add_ofNat, show o + (i - o) = i by omega] at this
    rcases (by omega : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i ∧ i < 24 ∨ 24 ≤ i ∧ i < 32 ∨ 32 ≤ i) with h | h | h | h | h
    · exact natAt_in h0 h
    · exact hq 8 (fun t ht ↦ natAt_in h8 ht) h.1 h.2
    · exact hq 16 (fun t ht ↦ natAt_in h16 ht) h.1 h.2
    · exact hq 24 (fun t ht ↦ natAt_in hf ht) h.1 h.2
    · exact hq 32 (fun t ht ↦ natAt_in hb ht) h (by omega)

/-- **A witness of one extent in memory is a witness as `layer` reads it**, all its bytes in `R`. -/
theorem witAt_one {w : WitnessM} {e : Extent} (h : Prove.WitnessMAt R d a w) (hx : w.extents = [e]) (hs : e.first + e.blocks < 2 ^ 64)
    (hps : ∀ p, w.padding = some p → p.first + p.blocks < 2 ^ 64) (hnw : NoWrap a 88) (h88 : ∀ i < 88, R (a + BitVec.ofNat 64 i) ∧ (d.get? (a + BitVec.ofNat 64 i)).isSome)
    (hR : ∀ p, R p → (d.get? p).isSome) :
    ∃ (V : WitV) (q : BitVec 64), WitAt a V d ∧ (∀ p, WitFp a V p → R p) ∧ V.written = w.written ∧ V.exts = [extV q e] ∧
      ∀ p, w.padding = some p → ∃ r, V.pad = some (extV r p) := by
  obtain ⟨⟨cap, ptr, h0, h8, h16, -, -, hne, -, hfit, hel⟩, hp, -, -, hwr⟩ := h
  rw [hx] at h16 hfit
  have hel0 := hel 0 (by rw [hx]; simp)
  simp only [hx, List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] at hel0
  simp only [List.length_singleton, Nat.mul_one] at hfit
  obtain ⟨q, -, -, -, hh, hok, hqR, hhR⟩ := extentAt_ext hel0 hs
  have hxnw : NoWrap (BitVec.ofNat 64 ptr) 40 := by
    unfold NoWrap; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8.1]; exact hfit
  have hpad : ∃ vp : Option Ext, (match vp with
      | none => KeccakF.WordAt d (a + BitVec.ofNat 64 24) noneCap
      | some e => (∃ c, c ≠ noneCap ∧ KeccakF.WordAt d (a + BitVec.ofNat 64 24) c) ∧ ExtHdr d (a + BitVec.ofNat 64 24) e ∧ ExtOk d e) ∧
      (∀ e ∈ vp, ∀ i < 8 * e.len, R (e.ptr + BitVec.ofNat 64 i)) ∧ ∀ p, w.padding = some p → ∃ r, vp = some (extV r p) := by
    revert hp
    cases hw : w.padding with
    | none => exact fun hp ↦ ⟨none, kword_of_natAt hp, by simp, by simp⟩
    | some p =>
      intro hp
      obtain ⟨r, c, hc, hcw, hh, hok, hrR, -⟩ := extentAt_ext hp (hps p hw)
      refine ⟨some (extV r p), ⟨⟨_, ?_, hcw⟩, hh, hok⟩, fun e he ↦ ?_, fun p' h ↦ ⟨r, by rw [Option.some.inj h]⟩⟩
      · intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
      · rw [Option.mem_some_iff] at he
        subst he
        exact hrR
  obtain ⟨vp, hvp, hvR, hvs⟩ := hpad
  refine ⟨⟨[extV q e], BitVec.ofNat 64 ptr, vp, w.written⟩, q, ⟨fun i hi ↦ (h88 i hi).2, hnw, kword_of_natAt h8, kword_of_natAt h16, kword_of_natAt hwr, hwr.1,
    by simp, hxnw, fun i hi ↦ hR _ (hhR i (by simpa using hi)), fun i hi ↦ ?_, hvp⟩, fun p hp ↦ ?_, rfl, rfl, hvs⟩
  · obtain rfl : i = 0 := by simpa using hi
    simpa using ⟨hh, hok⟩
  · rcases hp with hp | hp | ⟨e', he', hp⟩
    · obtain ⟨j, hj, rfl⟩ := Prove.eq_add_of_inRange hp
      exact (h88 j hj).1
    · obtain ⟨j, hj, rfl⟩ := Prove.eq_add_of_inRange hp
      exact hhR j (by simpa using hj)
    · obtain ⟨j, hj, rfl⟩ := Prove.eq_add_of_inRange hp
      rcases List.mem_append.mp he' with he' | he'
      · rw [List.mem_singleton] at he'
        subst he'
        exact hqR j hj
      · exact hvR e' (by simpa using he') j hj

/-- **Each block of a round up to `24` exists in the rebuilt witness, and `layer` returns the model's.** -/
theorem rebuilt_block {shape : Shape} (hv : shape.Valid) {instances : Nat} {committed fresh : Buf} (h : Prove.WitnessMAt R d a (fromCommitted shape instances committed fresh))
    (hnw : NoWrap a 88) (h88 : ∀ i < 88, R (a + BitVec.ofNat 64 i) ∧ (d.get? (a + BitVec.ofNat 64 i)).isSome) (hR : ∀ p, R p → (d.get? p).isSome) :
    ∃ V : WitV, WitAt a V d ∧ (∀ p, WitFp a V p → R p) ∧ ∀ r ≤ 24, ∀ g < shape.nBlocks,
      HasBlock V r g ∧ ∀ i, blocksOf V r g i = ((fromCommitted shape instances committed fresh).layer r g i).toBitVec := by
  obtain ⟨e0, hx, hf0, hb0⟩ : ∃ e, (fromCommitted shape instances committed fresh).extents = [e] ∧ e.first = 0 ∧ e.blocks = (instances + 511) / 512 := ⟨_, fromCommitted_extents shape instances committed fresh, rfl, rfl⟩
  have hwritten : (fromCommitted shape instances committed fresh).written = (instances + 511) / 512 := rfl
  have hpd : ∀ p, (fromCommitted shape instances committed fresh).padding = some p → p.first = (instances + 511) / 512 ∧ p.blocks = 1 := fun p hp ↦ by
    by_cases hl : (instances + 511) / 512 < shape.nBlocks
    · obtain ⟨e, lanes, he, h1, h2, -⟩ := padding_spec hv fresh hl
      simp only [fromCommitted, he, Option.map_some, Option.some.injEq] at hp
      exact hp ▸ ⟨h1, h2⟩
    · simp [fromCommitted, padding, hl] at hp
  have hn : (instances + 511) / 512 < 2 ^ 64 := h.2.2.2.2.1
  have hn1 : (instances + 511) / 512 < 2 ^ 43 := by
    obtain ⟨⟨cap, ptr, _, _, _, _, _, _, _, _, hel⟩, _⟩ := h
    have hel0 := hel 0 (by rw [hx]; simp)
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, hfit, _⟩, _⟩ := hel0
    simp only [hx, List.getElem_cons_zero, List.length_map, List.length_range, Prove.blockWords, hb0] at hfit
    omega
  obtain ⟨V, q, hV, hfp, hw, hex, hpv⟩ := witAt_one h hx (by omega) (fun p hp ↦ by rw [(hpd p hp).1, (hpd p hp).2]; omega) hnw h88 hR
  rw [hwritten] at hw
  refine ⟨V, hV, hfp, fun r hr g hg ↦ ?_⟩
  generalize hN : (instances + 511) / 512 = N at *
  by_cases hgw : g < N
  · have hext : ∀ e, V.exts = [e] → e.first = 0 → e.count = N → V.extOf g = some e := fun e he h1 h2 ↦ by
      simp [WitV.extOf, he, h1, h2, hgw]
    have hE := hext _ hex hf0 hb0
    have hoff : ∀ e : Ext, e.first = 0 → e.count = N → (offOf e r g).toNat = (r * N + g) * 12800 := fun e h1 h2 ↦ by
      have hrN : r * N ≤ 24 * N := Nat.mul_le_mul_right _ hr
      have : offOf e r g = BitVec.ofNat 64 ((r * N + g) * 12800) := by
        rw [offOf, h1, h2, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.ofNat_mul, Nat.mul_comm N r, Nat.add_comm g]
        congr 1
        exact BitVec.sub_zero _
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ho := hoff (extV q e0) hf0 hb0
    refine ⟨⟨_, _, by rw [ite_eq_left (by rw [hw]; exact hgw)]; exact ⟨hE, rfl⟩, ?_⟩, fun i ↦ ?_⟩
    · rw [ho]
      have hrN : r * N ≤ 24 * N := Nat.mul_le_mul_right _ hr
      show _ ≤ Prove.blockWords * e0.blocks
      rw [hb0]
      unfold Skip.blockWords Prove.blockWords
      omega
    · rw [layer_extent hx (by rw [hwritten]; omega) (by omega), blocksOf, ite_eq_left (by rw [hw]; exact hgw), hE]
      show (e0.words _).toBitVec = (e0.words _).toBitVec
      rw [ho, hf0, hb0, Nat.sub_zero]
  · have hl : N < shape.nBlocks := by omega
    obtain ⟨p, hp⟩ : ∃ p, (fromCommitted shape instances committed fresh).padding = some p := by
      simp [fromCommitted, padding, hN, hl]
    obtain ⟨rq, hP⟩ := hpv p hp
    obtain ⟨hp1, hp2⟩ := hpd p hp
    have ho : (padOff (extV rq p) r).toNat = r * 12800 := by
      have : padOff (extV rq p) r = BitVec.ofNat 64 (r * 12800) := by
        rw [padOff, show (extV rq p).count = 1 from hp2, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, Nat.mul_one]
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨_, _, by rw [ite_eq_right (by rw [hw]; exact hgw)]; exact ⟨hP, rfl⟩, ?_⟩, fun i ↦ ?_⟩
    · rw [ho]
      show _ ≤ Prove.blockWords * p.blocks
      rw [hp2]
      unfold Skip.blockWords Prove.blockWords
      omega
    · rw [layer_padding hp (by rw [hwritten]; omega), blocksOf, ite_eq_right (by rw [hw]; exact hgw), hP]
      show (p.words _).toBitVec = (p.words _).toBitVec
      rw [ho, hp2, Nat.mul_one, Nat.add_sub_cancel]

end

end

end ProverX64V3Clmul.KeccakGkr.WitLayer

namespace Deployment.C9.Target

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Witness
open ProverX64V3Clmul ProverX64V3Clmul.KeccakGkr

@[expose] public section

/-- **C9.05, the words of a layer.** In one sentence: on the witness that `from_committed` rebuilds from the
committed column, `Witness::layer(round, g)` returns a pointer to block `g` of the input states for round
`0`, and of the states before χ of that round for rounds `1` to `24`, for real blocks and for the padding.

- **Premises:** the placed code, `16` bytes of stack off the witness's bytes `R`, a valid shape, `round ≤ 24`
  and `g` a block of the shape, the rebuilt witness in memory (`WitnessMAt`, as `FromCommittedPost` gives it
  and `ProvePre` takes it), and that the column's first `25` slots hold the inputs (`hcol`), with zero states
  past the written blocks (`hpad`).
- **What it adds to `layer_spec`:** that one says which block is returned, for any words. This
  one says what the words are, and that no stop is reached.
- **Can it hold:** no instance of all the premises is shown. -/
def LayerReturnsStates [Host] : Prop :=
  ∀ (k S : Nat) (shape : Shape) (instances : Nat) (inputs : Array KeccakState) (col : Array K)
    (R : BitVec 64 → Prop) (m : MachineData),
    Placed WitnessLayer.code k → 16 ≤ S → shape.Valid →
    (∀ l < 25, ∀ x < (instances + 511) / 512 * 512,
      colBuf col (l * shape.n + x) = Keccak.lane (inputOf inputs x) l) →
    (∀ x, (instances + 511) / 512 * 512 ≤ x → inputOf inputs x = zeroState) →
    let w := reg m .rdi
    let round := (reg m .rsi).toNat
    let g := (reg m .rdx).toNat
    round ≤ 24 → g < shape.nBlocks → StackOk m S → m.df = false →
    Prove.WitnessMAt R m.dmem w (fromCommitted shape instances (colBuf col) fun _ ↦ 0) →
    NoWrap w 88 → (∀ i < 88, R (w + BitVec.ofNat 64 i) ∧ (m.dmem.get? (w + BitVec.ofNat 64 i)).isSome) →
    (∀ p, R p → (m.dmem.get? p).isSome) → (∀ p, scratchRet m S p → ¬ R p) →
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ NoEffectPost S m st.data ∧ st.data.df = false ∧
      let b := reg st.data .rax
      NoWrap b (8 * Skip.blockWords) ∧ (∀ i < 8 * Skip.blockWords, R (b + BitVec.ofNat 64 i)) ∧
      ∀ j < 1600, ∀ i < 8, ∃ v : Nat, WordAt st.data.dmem (b + BitVec.ofNat 64 (8 * (8 * j + i))) 8 v ∧
        ∀ t < 64, v.testBit t = bitOf (imageState (inputOf inputs (g * 512 + (64 * i + t))) round) j)
      ⟨m, Kraken.label! Skip.layerLabel⟩

theorem LayerReturnsStates_holds [Host] : LayerReturnsStates := by
  intro k S shape instances inputs col R m hp hS hv hcol hpad w round g hr hg hst hdf hW hnw h88 hR hap
  obtain ⟨V, hV, hfp, hb⟩ := WitLayer.rebuilt_block hv hW hnw h88 hR
  obtain ⟨hhas, hbl⟩ := hb round hr g hg
  refine (WitLayer.layer_run hp hS hst rfl hV (fun p hs h ↦ hap p hs (hfp p h)) hdf).mono fun st h ↦ ?_
  rcases h with ⟨hpc, hrsp, hwd, hbnw, hbR, hno, hdf'⟩ | ⟨-, hn⟩
  · refine ⟨hpc, hrsp, hno, hdf', hbnw, fun i hi ↦ hfp _ (hbR i hi), fun j hj i hi ↦ ⟨_, hwd (8 * j + i) (by unfold Skip.blockWords; omega), fun t ht ↦ ?_⟩⟩
    rw [hbl, BitVec.testBit_toNat]
    exact fromCommitted_layer hv _ hcol hpad hr hg hj hi ht
  · exact absurd hhas hn

end

end Deployment.C9.Target

#guard_axioms Deployment.C9.Target.LayerReturnsStates_holds
