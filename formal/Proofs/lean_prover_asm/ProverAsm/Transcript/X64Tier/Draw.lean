module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Transcript.X64Tier.Common

/-!
# A sponge's draws, as inlined `sample`s call `duplex`

`sampledN sp n`, the `n` challenges a sponge draws one after the other: one more draw appends its challenge
(`sampledN_succ`), and with nothing grounding it is `duplex`'s (`sampledN_duplex`). A challenge's 24 bytes as three
ghosts' words (`LimbsAt`), read from memory (`limbsAt_of`). `duplex` on a state with nothing grounding leaves its tag's
8 bytes `0` (`FsAt.tag_zero`), and a state across a write of its tag `0` (`FsAt.retag`).
-/

namespace ProverAsm.Transcript.X64Tier

open NativeRustcX64 NativeRustcX64.Sym NativeProver.Transcript
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Commit.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

/-! ## The sponge's draws -/

/-- The tag of a state `o` bytes into region `r` with no challenge waiting, as the environment loads it: zero. -/
theorem load_tag_at [Kraken.Labels] {env : NativeRustcX64.Sym.Env} {r o : Nat} {s : Sponge}
    (h : FsAt env.mem0 (env.base r + BitVec.ofNat 64 o) s) (hg : s.ground = none) : env.load r o 8 = 0 := by
  obtain ⟨B, hB, hat⟩ := h
  have h8 : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) (B.take 8) := fun i hi => by
    rw [List.length_take] at hi
    rw [hat i (by omega), List.getElem_take]
  rw [take_tag hB hg] at h8
  exact NativeRustcProverX64.Transcript.load_word h8

/-- A draw with nothing grounding: `duplex`'s challenge and sponge. -/
theorem sampled_none {s : Sponge} (h : s.ground = none) :
    sampled s = (challengeOf (duplexed s).state, duplexed s) := by
  obtain ⟨st, pd, gr⟩ := s
  cases h
  rfl

/-- After a draw nothing grounds. -/
theorem sampled_ground (s : Sponge) : (sampled s).2.ground = none := by
  obtain ⟨st, pd, gr⟩ := s
  cases gr <;> rfl

/-- **One more draw** appends its challenge. -/
theorem sampledN_succ (sp : Sponge) (n : Nat) :
    sampledN sp (n + 1) = ((sampledN sp n).1 ++ [(sampled (sampledN sp n).2).1], (sampled (sampledN sp n).2).2) := by
  induction n generalizing sp with
  | zero => rfl
  | succ n ih =>
    show ((sampled sp).1 :: (sampledN (sampled sp).2 (n + 1)).1, (sampledN (sampled sp).2 (n + 1)).2) = _
    rw [ih]
    rfl

theorem length_sampledN (sp : Sponge) (n : Nat) : (sampledN sp n).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sampledN_succ, List.length_append, ih]; rfl

/-- After a draw nothing grounds. -/
theorem sampledN_ground {sp : Sponge} {n : Nat} (h : sp.ground = none ∨ 0 < n) :
    (sampledN sp n).2.ground = none := by
  cases n with
  | zero => exact h.resolve_right (Nat.lt_irrefl 0)
  | succ n => rw [sampledN_succ]; exact sampled_ground _

/-- **A draw by `duplex`**, nothing grounding: its challenge appended, the sponge `duplex`'s. -/
theorem sampledN_duplex {sp : Sponge} {n : Nat} (h : (sampledN sp n).2.ground = none) :
    sampledN sp (n + 1) =
      ((sampledN sp n).1 ++ [challengeOf (duplexed (sampledN sp n).2).state], duplexed (sampledN sp n).2) := by
  rw [sampledN_succ, sampled_none h]

/-- The challenges drawn before draw `n` are kept by it. -/
theorem getD_sampledN_succ (sp : Sponge) {n i : Nat} (hi : i < n) :
    (sampledN sp (n + 1)).1.getD i 0 = (sampledN sp n).1.getD i 0 := by
  rw [sampledN_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [length_sampledN]; exact hi)]

/-- The last challenge of `n + 1` draws. -/
theorem getD_sampledN_last (sp : Sponge) (n : Nat) :
    (sampledN sp (n + 1)).1.getD n 0 = (sampled (sampledN sp n).2).1 := by
  rw [sampledN_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_sampledN]),
    length_sampledN, Nat.sub_self]
  rfl

/-! ## A challenge's limbs -/

/-- **A challenge's limbs** in ghosts `v` to `v + 2`, byte by byte. -/
def LimbsAt (x : E) (g : Nat → BitVec 64) (v : Nat) : Prop :=
  ∀ k < 3, ∀ t < 8, Sym.byteOf (g (v + k)) t = x.toBytes.getD (8 * k + t) 0

/-- **Limbs from memory**: the ghosts the words of `x`'s bytes. -/
theorem limbsAt_of {d : DataMem} {a : BitVec 64} {x : E} {g : Nat → BitVec 64} {v : Nat}
    (hb : ∀ i < 24, d.get? (a + BitVec.ofNat 64 i) = some (x.toBytes.getD i 0))
    (hg : ∀ k < 3, g (v + k) = word d (a + BitVec.ofNat 64 (8 * k))) : LimbsAt x g v := fun k hk t ht => by
  have hw : ∀ j < 8, d.get? (a + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) = some (x.toBytes.getD (8 * k + j) 0) :=
    fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hb _ (by omega)
  have hm : Mapped d (a + BitVec.ofNat 64 (8 * k)) 8 := fun j hj => by rw [hw j hj]; rfl
  rw [hg k hk]
  exact Option.some.inj ((NativeRustcX64.Sym.get?_of_word hm ht).symm.trans (hw t ht))

/-! ## The ground's tag -/

/-- **The tag's 8 bytes of a state with nothing grounding** are `0`. -/
theorem FsAt.tag_zero {d : DataMem} {a : BitVec 64} {s : Sponge} (h : FsAt d a s) (hg : s.ground = none) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0 := by
  obtain ⟨B, hB, hat⟩ := h
  have t := take_tag hB hg
  have hw : LeanVM.Protocol.KeccakHash.wordBytes (0 : UInt64) = List.replicate 8 0 := by decide
  intro i hi
  have hl : i < B.length := by
    have := congrArg List.length t
    rw [List.length_take, hw, List.length_replicate] at this
    omega
  have e := congrArg (fun L => L[i]?) t
  simp only [List.getElem?_take, hi, ite_true, List.getElem?_eq_getElem hl, hw, List.getElem?_replicate] at e
  rw [hat i hl, e]

/-- The 240 bytes of a state. -/
theorem stateBytes_length {B : List UInt8} {s : Sponge} (h : StateBytes B s) : B.length = 240 := by
  obtain ⟨-, spare, hsp, rfl⟩ := h
  rw [List.length_append, List.length_append, length_groundBytes _ hsp, length_lanesBytes]
  rfl

/-- **A state with nothing grounding across a write of its tag `0`**, its other bytes kept. -/
theorem FsAt.retag {d d' : DataMem} {a : BitVec 64} {s : Sponge} (h : FsAt d a s) (hg : s.ground = none)
    (h0 : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = some 0)
    (hk : ∀ i, 8 ≤ i → i < 240 → d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : FsAt d' a s := by
  have hz := FsAt.tag_zero h hg
  obtain ⟨B, hB, hat⟩ := h
  refine ⟨B, hB, fun i hi => ?_⟩
  have h240 := stateBytes_length hB
  by_cases h8 : i < 8
  · rw [h0 i h8, ← hat i hi, hz i h8]
  · rw [hk i (by omega) (by omega), hat i hi]

end

end ProverAsm.Transcript.X64Tier
