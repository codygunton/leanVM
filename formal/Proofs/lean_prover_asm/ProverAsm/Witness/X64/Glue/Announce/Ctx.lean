module

public import ProverAsm.Witness.X64.Glue.Announce.Cuts
public import ProverAsm.Witness.X64.Glue.Announce.State
public import ProverAsm.Runtime.Fragment
public import Bridge.ProverAsm.Statement.Glue.Announce

/-!
# The announce fragment's proof: its context and the facts at its cuts

`Ctx`: what a run of the fragment is about, the entry state `m0` (`AnnouncePre` at `proveAnnounceLoc`, `Ok`) and
the stack `do_reserve_and_handle` takes. The cut proof treats the fragment as a function entered from `m0` with
`fsz = 8` (`ProverAsm.Runtime.Fragment`): region 0 is the frame with the callees' return slot below it.

The facts at the cuts:

- `Base`: the ghosts the cuts name from the start, as `m0` has them: the scalars (22 to 29), the public input's and
  the IV's words (30 to 37), `committed_size` (51);
- `Sp1`, `Sp2`: the capacity's lanes the seed's and the fifth scalar's `duplex` leave (84 to 92, 114 to 122), those of
  `K1` (`ProverAsm.Statement.Transcript.seeded`) and `K2`;
- `Prf`: the proof's block holds the first `n` scalars' bytes, with room for one more.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier

@[expose] public section

/-- A run of the fragment: the runtime and its stack, `do_reserve_and_handle`'s stack, the runtime's state, the
pool, the scratches, the IV, the public input, the placements, the entry state. -/
structure Ctx where
  rt : Runtime
  S : Nat
  Sr : Nat
  σ : RtState
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  sc : Scratches
  iv : Digest256
  pi : Digest256
  pl : List (Option Nat)
  m0 : MachineData

namespace Ctx

/-- The entry's RSP. -/
abbrev r0 (x : Ctx) : BitVec 64 := rspOf x.m0

/-- The frame word `o(%rsp)` at the entry. -/
abbrev fw0 (x : Ctx) (o : Nat) : Nat := frameWord x.m0 o

/-- The frame offsets of the announced scalars: the memory's log-size, the six row counts, the rate. -/
def scalarOffs : List Nat := [2104, 2056, 2064, 2072, 2080, 2088, 2096, 136]

/-- The announced scalars' words. -/
def words (x : Ctx) : List Nat := scalarOffs.map x.fw0

/-- The announced scalars (`announceScalars` at `proveAnnounceLoc`). -/
def xs (x : Ctx) : List E := x.words.map eOfNat

/-- The sponge `FiatShamirState::new` leaves (`ProverAsm.Statement.Transcript.seeded`) and its state. -/
def K1 (x : Ctx) : KeccakState := keccakF1600 (seedInput x.iv x.pi)

/-- The state the fifth scalar's `duplex` leaves: the permutation of the seed with the first four scalars. -/
def K2 (x : Ctx) : KeccakState :=
  keccakF1600 (duplexInput ⟨x.K1, (x.xs.take 4).map (·, dsObserve), none⟩)

/-- The proof's first `n` scalars' bytes. -/
def proofBytes (x : Ctx) (n : Nat) : List UInt8 := (x.xs.take n).flatMap E.toBytes

/-- The runtime's memory at the entry and the stack below the frame: the fragment's outer memory. -/
def Out (x : Ctx) (a : BitVec 64) : Prop :=
  x.σ.own a ∨ InRange (x.r0 - BitVec.ofNat 64 x.S) (x.S - 8) a

end Ctx

section
variable [Kraken.Labels]

/-- **A run of the fragment**: `AnnouncePre` at the entry, the callees' stacks within its. -/
structure Ok (x : Ctx) : Prop where
  pre : AnnouncePre x.rt x.S x.σ x.T x.pool x.wp x.cell x.sc proveAnnounceLoc x.iv x.pi x.pl x.m0
  sr : x.Sr + 8 ≤ x.S
  sd : duplexStack + 8 ≤ x.S

/-- The ghosts the cuts name from the start: the scalars, the public input's and the IV's words, `committed_size`,
the public input's and the IV's addresses. -/
structure Base (x : Ctx) (g : Nat → BitVec 64) : Prop where
  scal : ∀ i < 8, g (22 + i) = BitVec.ofNat 64 (x.words.getD i 0)
  pi : ∀ i (hi : i < 4), g (30 + i) = x.pi[i].toBitVec
  iv : ∀ i (hi : i < 4), g (34 + i) = x.iv[i].toBitVec
  size : g 51 = BitVec.ofNat 64 (placedWords x.pl)
  piA : g 18 = BitVec.ofNat 64 (x.fw0 472)
  ivA : g 19 = reg x.m0 .rbp + 184#64

/-- The capacity's lanes the seed's `duplex` leaves. -/
def Sp1 (x : Ctx) (g : Nat → BitVec 64) : Prop := ∀ i < 9, g (84 + i) = (Keccak.lane x.K1 (16 + i)).toBitVec

/-- The capacity's lanes the fifth scalar's `duplex` leaves. -/
def Sp2 (x : Ctx) (g : Nat → BitVec 64) : Prop := ∀ i < 9, g (114 + i) = (Keccak.lane x.K2 (16 + i)).toBitVec

/-- The proof's block holds the first `n` scalars' bytes, with room for one more. -/
def Prf (x : Ctx) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BytesAt d.dmem (g 21) (x.proofBytes n) ∧ 24 * (n + 1) ≤ (g 50).toNat

end

/-! ## The sponge -/

theorem length_xs (x : Ctx) : x.xs.length = 8 := rfl

/-- `observe` with fewer than four scalars waiting appends the scalar. -/
theorem observed_lt {s : Sponge} (h : s.pending.length < 4) (y : E) :
    ProverAsm.Statement.Transcript.observed s y = { s with pending := s.pending ++ [(y, dsObserve)] } := by
  simp only [ProverAsm.Statement.Transcript.observed, absorb, rateScalars, Nat.ne_of_lt h, ↓reduceIte, Id.run]
  rfl

/-- `observe` with four scalars waiting permutes first. -/
theorem observed_four {s : Sponge} (h : s.pending.length = 4) (y : E) :
    ProverAsm.Statement.Transcript.observed s y = ⟨keccakF1600 (duplexInput s), [(y, dsObserve)], s.ground⟩ := by
  simp only [ProverAsm.Statement.Transcript.observed, absorb, rateScalars, h, ↓reduceIte, Id.run, duplex]
  rfl

/-- Scalars observed while fewer than four wait are appended. -/
theorem fold_observed : ∀ (ys : List E) (s : Sponge), s.pending.length + ys.length ≤ 4 →
    ys.foldl ProverAsm.Statement.Transcript.observed s = { s with pending := s.pending ++ ys.map (·, dsObserve) }
  | [], s, _ => by simp
  | y :: ys, s, h => by
    simp only [List.length_cons] at h
    rw [List.foldl_cons, observed_lt (by omega), fold_observed ys _ (by simp; omega)]
    simp

/-- **The announced sponge**: the seed, the first four scalars waiting, permuted by the fifth's `absorb`, the last
four waiting. -/
theorem announcedSponge_eq (x : Ctx) :
    announcedSponge x.iv x.pi x.xs = ⟨x.K2, (x.xs.drop 4).map (·, dsObserve), none⟩ := by
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, hy⟩ : ∃ y0 y1 y2 y3 y4 y5 y6 y7,
      x.xs = [y0, y1, y2, y3, y4, y5, y6, y7] := ⟨_, _, _, _, _, _, _, _, rfl⟩
  simp only [Ctx.K2, Ctx.K1, hy, announcedSponge]
  rw [show [y0, y1, y2, y3, y4, y5, y6, y7] = [y0, y1, y2, y3] ++ y4 :: [y5, y6, y7] from rfl, List.foldl_append,
    List.foldl_cons, fold_observed _ _ (by rfl), observed_four (by rfl), fold_observed _ _ (by rfl)]
  rfl
end

end ProverAsm.Witness.X64.Glue.Announce
