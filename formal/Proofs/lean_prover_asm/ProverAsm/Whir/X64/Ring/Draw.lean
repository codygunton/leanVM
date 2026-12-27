module

public import ProverAsm.Whir.X64.Ring.Claims
public import ProverAsm.Whir.X64.Ring.Samples
public import ProverAsm.Transcript.X64Tier.Draw

/-!
# The ring switch's samples: sixteen challenges drawn

From the samples' entry `cE` (`.LBB648_164`, 1045) the fragment draws the map's sixteen challenges from the
`ProverState`'s sponge, as `sampledN sponge 16`: a challenge waiting from a grind is taken first (`wE`'s second
leaf, to `dC 1`), then each sample `j` calls `duplex` (`dC j` to `rC j`, `dC_call`) and stores the challenge at
`5248 + 24 j` (`rC j` to `dC (j + 1)`, `rC_step`); `memcpy` copies the sixteen to `9888(%rsp)` (`rC15_call`, to
`cA`).

What the cuts carry: `PC`, the claims phase's facts, which the samples keep (`PC.walk`, `PC.call`: they write the
frame below `10288` and the sponge); the sponge after the challenges drawn so far, with nothing waiting (`PD`);
after `duplex`, the new challenge's limbs in ghosts `40 + 3 j` to `42 + 3 j` (`LimbsAt`) and the `ground`'s tag
(ghost `90 + j`) `0` (`PR`).
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked
open ProverAsm.Transcript.X64Tier (sampled_none sampled_ground sampledN_succ length_sampledN sampledN_ground
  sampledN_duplex LimbsAt limbsAt_of)

set_option Elab.async false

@[expose] public section

/-! ## The sponge's draws -/

theorem sampled_some {s : Sponge} {c : E} (h : s.ground = some c) :
    Statement.Transcript.sampled s = (c, { s with ground := none }) := by
  obtain ⟨st, pd, gr⟩ := s
  cases h
  rfl

/-! ## The sponge's bytes -/

theorem wordBytes_zero : wordBytes (0 : UInt64) = List.replicate 8 0 := by decide

/-- **The `ground`'s tag cleared**: bytes `wordBytes t ++ R` whose first word becomes `0`, the rest kept. -/
theorem bytesAt_untag {d d' : DataMem} {a : BitVec 64} {t : UInt64} {R : List UInt8}
    (hat : BytesAt d a (wordBytes t ++ R)) (h0 : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = some 0)
    (hk : ∀ i, 8 ≤ i → i < 8 + R.length → d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a (wordBytes 0 ++ R) := by
  have hw : ∀ u : UInt64, (wordBytes u).length = 8 := fun u => by simp [wordBytes]
  intro i hi
  rw [List.length_append, hw] at hi
  by_cases h8 : i < 8
  · rw [h0 i h8, List.getElem_append_left (by rw [hw]; exact h8), List.getElem_of_eq wordBytes_zero,
      List.getElem_replicate]
  · rw [hk i (by omega) hi, hat i (by rw [List.length_append, hw]; exact hi),
      List.getElem_append_right (by rw [hw]; omega), List.getElem_append_right (by rw [hw]; omega)]
    simp only [hw]

/-- **A state with its `ground`'s tag cleared** is a state of the sponge with nothing grounding: a waiting
challenge's limbs become the spare bytes. -/
theorem fsAt_untag {d d' : DataMem} {a : BitVec 64} {s : Sponge} (h : Statement.TranscriptTier.FsAt d a s)
    (h0 : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = some 0)
    (hk : ∀ i, 8 ≤ i → i < 240 → d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    Statement.TranscriptTier.FsAt d' a { s with ground := none } := by
  obtain ⟨B, ⟨hp, spare, hsp, rfl⟩, hat⟩ := h
  have hL : (Statement.Transcript.lanesBytes (duplexInput s) ++ wordBytes s.pending.length.toUInt64).length = 208 := by
    rw [List.length_append, NativeProver.Transcript.length_lanesBytes]
    simp [wordBytes]
  have key : ∀ (t : UInt64) (X : List UInt8), X.length = Statement.Transcript.scalarSize →
      Statement.Transcript.groundBytes s.ground spare = wordBytes t ++ X →
      Statement.TranscriptTier.FsAt d' a { s with ground := none } := fun t X hX hg => by
    refine ⟨Statement.Transcript.groundBytes none X ++ Statement.Transcript.lanesBytes (duplexInput s) ++
      wordBytes s.pending.length.toUInt64, ⟨hp, X, hX, rfl⟩, ?_⟩
    have e : Statement.Transcript.groundBytes none X ++ Statement.Transcript.lanesBytes (duplexInput s) ++
        wordBytes s.pending.length.toUInt64 = wordBytes 0 ++ (X ++ (Statement.Transcript.lanesBytes (duplexInput s) ++
          wordBytes s.pending.length.toUInt64)) := by
      simp only [Statement.Transcript.groundBytes, List.append_assoc]
    rw [hg, List.append_assoc, List.append_assoc] at hat
    rw [e]
    exact bytesAt_untag hat h0 fun i hi hi' => hk i hi (by rw [List.length_append, hX, hL] at hi'; omega)
  cases hg : s.ground with
  | none => exact key 0 spare hsp (by rw [hg]; rfl)
  | some c => exact key 1 c.toBytes (NativeProver.Transcript.length_toBytes c) (by rw [hg]; rfl)

/-- With nothing grounding, the state's first word, the `ground`'s tag, is `0`. -/
theorem word_tag {d : DataMem} {a : BitVec 64} {s : Sponge} (h : Statement.TranscriptTier.FsAt d a s)
    (hg : s.ground = none) : word d a = 0 := by
  obtain ⟨B, ⟨-, spare, -, rfl⟩, hat⟩ := h
  rw [hg] at hat
  refine ProverAsm.Commit.X64.word_of_bytes fun i hi => ?_
  have hw : (wordBytes (0 : UInt64)).length = 8 := by simp [wordBytes]
  rw [hat i (by simp [Statement.Transcript.groundBytes, wordBytes]; omega)]
  simp only [Statement.Transcript.groundBytes, List.append_assoc]
  rw [List.getElem_append_left (by rw [hw]; exact hi), List.getElem_of_eq wordBytes_zero, List.getElem_replicate]
  simp [Sym.byteOf]

/-- With a challenge `c` grounding, the state's first word is `1`, and the next three are `c`'s limbs. -/
theorem bytes_ground {d : DataMem} {a : BitVec 64} {s : Sponge} {c : E} (h : Statement.TranscriptTier.FsAt d a s)
    (hg : s.ground = some c) : word d a = 1 ∧
      ∀ i < 24, d.get? (a + BitVec.ofNat 64 (8 + i)) = some (c.toBytes.getD i 0) := by
  obtain ⟨B, ⟨-, spare, -, rfl⟩, hat⟩ := h
  rw [hg] at hat
  have hw : (wordBytes (1 : UInt64)).length = 8 := by simp [wordBytes]
  have hc := NativeProver.Transcript.length_toBytes c
  have hlen : ∀ i < 32, i < (Statement.Transcript.groundBytes (some c) spare ++
      Statement.Transcript.lanesBytes (duplexInput s) ++ wordBytes s.pending.length.toUInt64).length := fun i hi => by
    simp only [Statement.Transcript.groundBytes, List.length_append, hw, hc, Statement.Transcript.scalarSize]
    omega
  refine ⟨ProverAsm.Commit.X64.word_of_bytes fun i hi => ?_, fun i hi => ?_⟩
  · rw [hat i (hlen i (by omega))]
    simp only [Statement.Transcript.groundBytes, List.append_assoc]
    rw [List.getElem_append_left (by rw [hw]; exact hi)]
    have e : wordBytes (1 : UInt64) = [1, 0, 0, 0, 0, 0, 0, 0] := by decide
    simp only [e]
    match i, hi with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl
    | 7, _ => rfl
  · rw [hat (8 + i) (hlen _ (by omega))]
    simp only [Statement.Transcript.groundBytes, List.append_assoc]
    rw [List.getElem_append_right (by rw [hw]; omega), List.getElem_append_left (by simp [hw, hc]; omega)]
    simp [hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < c.toBytes.length by rw [hc]; exact hi)]

/-! ## A challenge's limbs -/

/-- **Limbs to memory**: a walk's writes of the ghosts `v` to `v + 2`, 24 bytes from offset `o` of region `r`, are
`x`'s bytes. -/
theorem bytesAt_of_limbs [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + 24 ≤ sz)
    {v : Nat} (hw : (List.range 3).all (fun k => (List.range 8).all fun t =>
      decide (findWrite r (o + 8 * k + t) S.mem = some (.var (v + k), t))) = true)
    {x : E} (hx : LimbsAt x env.vars v) : BytesAt m.dmem (b + BitVec.ofNat 64 o) x.toBytes := by
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hw
  intro i hi
  have hi' : i < 24 := by rw [NativeProver.Transcript.length_toBytes] at hi; exact hi
  have hk := hm.bytesAt_write hb (o := o + 8 * (i / 8)) (n := 8) (by omega) (v := .var (v + i / 8))
    (fun t ht => hw (i / 8) (by omega) t ht)
  have e := hk (i % 8) (by simp; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o + 8 * (i / 8) + i % 8 = o + i by omega] at e
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, e, List.getElem_map, List.getElem_range]
  congr 1
  rw [show (Sym.var (v + i / 8)).eval env = env.vars (v + i / 8) from rfl, hx (i / 8) (by omega) (i % 8) (by omega),
    show 8 * (i / 8) + i % 8 = i by omega, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  rfl

end

end ProverAsm.Whir.X64.Ring
