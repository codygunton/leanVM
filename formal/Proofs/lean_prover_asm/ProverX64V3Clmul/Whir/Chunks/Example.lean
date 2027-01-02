module

public import ProverX64V3Clmul.Whir.Chunks.Contract
public import ProverAsm.Witness.Commit
import ProverAsm.Heavy

/-!
# The premises of `FoldLsbRun` and `GlueRun` hold together

One memory and one set of labels at which a claim of each of the two jobs meets all its premises (`ClaimOf`, `ClaimPre` with `ChunkInv`, `GotSeen`): so the two statements are not vacuous. The product tables have
their real bytes, at labels aligned as their aligned loads ask. Each job has one output in one chunk; the claim runs on the dispatcher's thread.
-/

namespace ProverX64V3Clmul.Whir.Chunks.Example

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll mapped_of wordOf_base w z)
open ProverAsm.Statement.Whir (EsAt)
open XmssAsm.Witness

set_option maxRecDepth 100000

public section

/-- The tables' labels at `0x3000`, the runtime's GOT slots from `0x6000`, each holding its function's address `0x1000`. -/
@[expose, instance_reducible] def labels : Kraken.Labels where
  label? l := some <| if l = ".LCPI723_0" then 0x3000 else if l = ".LCPI723_1" then 0x3040 else if l = ".LCPI690_0" then 0x3080 else if l = ".LCPI690_1" then 0x30C0
    else if l ∈ gotLabels then Int64.ofNat (0x6000 + 8 * gotLabels.idxOf l) else if l ∈ runtimeSyms then 0x1000 else 0

attribute [local instance] labels

/-- The memory: `fold_lsb`'s chain, closure and inputs; `glue`'s; the tables; `WORKER_ID`; the GOT slots; the stack. -/
@[expose] def ents : List Ent := [
  (0x1000, 8, w 0x1100), (0x1100, 16, w 0x1200 ++ w 0x1300), (0x1200, 8, w 0x1400), (0x1300, 24, w 0x10000 ++ w 2048 ++ w 1), (0x1400, 24, w 0x2000 ++ w 2 ++ w 0x1500),
  (0x1500, 24, (1 : E).toBytes), (0x2000, 48, [(0 : E), 1].flatMap E.toBytes), (0x10000, 24, z 24),
  (0x11000, 8, w 0x11100), (0x11100, 16, w 0x11200 ++ w 0x11300), (0x11200, 8, w 0x11400), (0x11300, 24, w 0x12200 ++ w 64 ++ w 1), (0x11400, 24, w 0x11500 ++ w 0x11600 ++ w 0x11700),
  (0x11500, 8, w 64), (0x11600, 96, w 1 ++ w 0x12000 ++ w 1 ++ z 24 ++ w 1 ++ w 0x12100 ++ w 1 ++ z 24), (0x11700, 16, w 0x11800 ++ w 2), (0x11800, 48, [(1 : E), 1].flatMap E.toBytes),
  (0x12000, 24, [(1 : E)].flatMap E.toBytes), (0x12100, 24, [(0 : E)].flatMap E.toBytes), (0x12200, 24, z 24),
  (0x3000, 32, shuffle ++ shuffle), (0x3040, 16, shuffle), (0x3080, 32, shuffle ++ shuffle), (0x30C0, 16, shuffle),
  (0x5000, 8, w 0), (0x6000, 104, (List.replicate 13 (w 0x1000)).flatten), (0x20008 - 904, 912, z 912)]

theorem layOk : LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem ents_len : ∀ e ∈ ents, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory. -/
@[expose] def mem : DataMem := storeAll {} ents

theorem hold (i : Nat) (h : i < ents.length) : HoldsAt mem ents[i].1 ents[i].2.2 := holdsAt_storeAll ents {} ents_len layOk _ (List.getElem_mem h)

/-- A word of entry `i`. -/
theorem word (i j : Nat) (h : i < ents.length) (hj : j + 8 ≤ ents[i].2.2.length) {a : BitVec 64} {v : Nat} (ha : a = ents[i].1 + BitVec.ofNat 64 j)
    (hv : ((List.range 8).map fun k ↦ (ents[i].2.2.getD (j + k) 0).toNat * 256 ^ k).sum = v) : WordAt mem a 8 v := by
  subst ha
  exact ⟨ProverAsm.Witness.Commit.mapped_at (hold i h) j 8 hj, (ProverAsm.Witness.Commit.wordOf_at (hold i h) j 8 hj).trans hv⟩

theorem gotAddr_eq : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0x6000 + 8 * runtimeSyms.idxOf l) := by decide +kernel

/-- The thread: RDI the environment, the claim `0 .. 1` in RSI and RDX, RSP with the return address below the stack's top. -/
@[expose] def regs (rdi : BitVec 64) : MachineData :=
  { regs := { rdi := ⟨rdi⟩, rsi := 0, rdx := 1, rsp := 0x20008 }, dmem := mem, fsBase := 0 }

/-- The claim: the one chunk, on the dispatcher's thread. -/
@[expose] def claim : Claim := ⟨0, 1, 0⟩

theorem stack {S : Nat} (rdi : BitVec 64) (hS : S ≤ 904) : StackOk (regs rdi) S := by
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · show S ≤ (0x20008 : BitVec 64).toNat
    exact hS.trans (by decide)
  · show (0x20008 : BitVec 64).toNat + 8 ≤ 2 ^ 64
    decide
  · have h := ProverAsm.Witness.Commit.mapped_at (hold 26 (by decide)) (904 - S) (S + 8) (by show 904 - S + (S + 8) ≤ 912; omega) i hi
    rw [show (rspOf (regs rdi) - BitVec.ofNat 64 S : BitVec 64) = ents[26].1 + BitVec.ofNat 64 (904 - S) from by
      show (0x20008 : BitVec 64) - BitVec.ofNat 64 S = (0x20008 - 904 : BitVec 64) + BitVec.ofNat 64 (904 - S)
      have : S < 2 ^ 64 := by omega
      bv_omega]
    exact h

theorem got {S : Nat} (rdi : BitVec 64) (hS : S ≤ 904) : GotSeen (regs rdi) S := by
  have hw := ProverAsm.Witness.Commit.gotWords_of (g := 0x6000) (v := 0x1000) (hold 25 (by decide)) (by decide) (by decide +kernel)
  refine ⟨fun l hl ↦ ?_, fun q hq ↦ ?_⟩
  · have := ProverAsm.Runtime.runtimeSyms_idxOf_lt l hl
    rw [gotAddr_eq l hl, show (Kraken.label! l).toBitVec.toNat = 0x1000 from (by decide +kernel : ∀ l ∈ runtimeSyms, (Kraken.label! l).toBitVec.toNat = 0x1000) l hl]
    refine ⟨hw _ this, ?_⟩
    rw [NoWrap, BitVec.toNat_ofNat]; omega
  · have hq : (q - ((0x20008 : BitVec 64) - BitVec.ofNat 64 S)).toNat < S + 8 := hq
    refine ProverAsm.Witness.Commit.gotApart_at gotAddr_eq ?_ (by decide) (.inl ?_) <;> bv_omega

/-! ### `fold_lsb` -/

@[expose] def foldAt : FoldLsbAt := { data := 0x1000, e := 0x1100, cl := 0x1200, v := 0x1300, base := 0x10000, u := 0x1400, xp := 0x2000, rp := 0x1500 }

abbrev foldJob : ChunkJob := foldLsbJob foldAt [0, 1] 1 1

theorem fold_reads {p : BitVec 64} (h : foldJob.Reads p) : p.toNat < 0x3100 := by
  rcases h with (h | h | h) | h | h | h | h | h | h <;> simp only [InRange] at h
  · have : (p - (0x1000 : BitVec 64)).toNat < 8 := h; bv_omega
  · have : (p - (0x1100 : BitVec 64)).toNat < 16 := h; bv_omega
  · have : (p - (0x1300 : BitVec 64)).toNat < 24 := h; bv_omega
  · have : (p - (0x1200 : BitVec 64)).toNat < 8 := h; bv_omega
  · have : (p - (0x1400 : BitVec 64)).toNat < 24 := h; bv_omega
  · have : (p - (0x1500 : BitVec 64)).toNat < 24 := h; bv_omega
  · have : (p - (0x2000 : BitVec 64)).toNat < 48 := h; bv_omega
  · have : (p - (0x3000 : BitVec 64)).toNat < 32 := h; bv_omega
  · have : (p - (0x3040 : BitVec 64)).toNat < 16 := h; bv_omega

theorem fold_inv : foldJob.ChunkInv mem where
  data := word 0 0 (by decide) (by decide) (by decide) (by decide +kernel)
  cl := word 1 0 (by decide) (by decide) (by decide) (by decide +kernel)
  view := word 1 8 (by decide) (by decide) (by decide) (by decide +kernel)
  base := word 3 0 (by decide) (by decide) (by decide) (by decide +kernel)
  widthAt := word 3 8 (by decide) (by decide) (by decide) (by decide +kernel)
  len := word 3 16 (by decide) (by decide) (by decide) (by decide +kernel)
  width := show 0 < 2048 by decide
  noWrap := ⟨by show (0x1000 : BitVec 64).toNat + 8 ≤ 2 ^ 64; decide, by show (0x1100 : BitVec 64).toNat + 16 ≤ 2 ^ 64; decide, by show (0x1300 : BitVec 64).toNat + 24 ≤ 2 ^ 64; decide⟩
  mapped := mapped_of (hold 7 (by decide)) 24 (by decide)
  fits := show (0x10000 : BitVec 64).toNat + 24 * 1 < 2 ^ 64 by decide
  apart p hp hr := by
    have h1 := fold_reads hr
    have h2 : (p - (0x10000 : BitVec 64)).toNat < 24 := hp
    bv_omega
  src := ⟨word 2 0 (by decide) (by decide) (by decide) (by decide +kernel), word 4 0 (by decide) (by decide) (by decide) (by decide +kernel), word 4 8 (by decide) (by decide) (by decide) (by decide +kernel),
    word 4 16 (by decide) (by decide) (by decide) (by decide +kernel), hold 5 (by decide), ⟨by show (0x2000 : BitVec 64).toNat + 48 ≤ 2 ^ 64; decide, hold 6 (by decide)⟩, by decide,
    by show (0x1200 : BitVec 64).toNat + 8 ≤ 2 ^ 64; decide, by show (0x1400 : BitVec 64).toNat + 24 ≤ 2 ^ 64; decide, by show (0x1500 : BitVec 64).toNat + 24 ≤ 2 ^ 64; decide,
    ⟨hold 20 (by decide), by decide +kernel⟩, ⟨hold 21 (by decide), by decide +kernel⟩⟩

/-- **The premises of `FoldLsbRun` hold together**: for a claim of a job with one output, on `760` bytes of stack. -/
theorem fold_entry : ClaimOf 1 (foldJob.job 0 0).tasks claim ∧ ClaimPre 760 (foldJob.job 0 0) 0x5000 foldJob.ChunkInv foldJob.Bytes (fun _ _ ↦ True) claim (regs 0x1000) ∧ GotSeen (regs 0x1000) 760 :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨rfl, rfl, rfl, stack _ (by decide), by decide, fun p hp hb ↦ by
    have h1 : (p - ((0x20008 : BitVec 64) - BitVec.ofNat 64 760)).toNat < 768 := hp
    rcases hb with h | h
    · have := fold_reads h; bv_omega
    · have h2 : (p - (0x10000 : BitVec 64)).toNat < 24 := h
      bv_omega, word 24 0 (by decide) (by decide) (by decide) (by decide +kernel), fold_inv, trivial, rfl⟩, got _ (by decide)⟩

/-! ### `glue` -/

@[expose] def glueAt : GlueAt :=
  { data := 0x11000, e := 0x11100, cl := 0x11200, v := 0x11300, base := 0x12200, u := 0x11400, cp := 0x11500, pend := 0x11600, sl := 0x11700, sp := 0x11800, bp := fun i ↦ if i = 0 then 0x12000 else 0x12100 }

abbrev gJob : ChunkJob := glueJob glueAt (fun i ↦ if i = 0 then [1] else [0]) (fun _ ↦ 1) 64 1

theorem glue_reads {p : BitVec 64} (h : gJob.Reads p) : p.toNat < 0x12200 := by
  rcases h with (h | h | h) | h | h | h | h | h | h | ⟨i, h⟩ | h | h
  · have : (p - (0x11000 : BitVec 64)).toNat < 8 := h; bv_omega
  · have : (p - (0x11100 : BitVec 64)).toNat < 16 := h; bv_omega
  · have : (p - (0x11300 : BitVec 64)).toNat < 24 := h; bv_omega
  · have : (p - (0x11200 : BitVec 64)).toNat < 8 := h; bv_omega
  · have : (p - (0x11400 : BitVec 64)).toNat < 24 := h; bv_omega
  · have : (p - (0x11500 : BitVec 64)).toNat < 8 := h; bv_omega
  · have : (p - (0x11600 : BitVec 64)).toNat < 96 := h; bv_omega
  · have : (p - (0x11700 : BitVec 64)).toNat < 16 := h; bv_omega
  · have : (p - (0x11800 : BitVec 64)).toNat < 48 := h; bv_omega
  · match i with
    | 0 => have : (p - (0x12000 : BitVec 64)).toNat < 24 := h; bv_omega
    | 1 => have : (p - (0x12100 : BitVec 64)).toNat < 24 := h; bv_omega
  · have : (p - (0x3080 : BitVec 64)).toNat < 32 := h; bv_omega
  · have : (p - (0x30C0 : BitVec 64)).toNat < 16 := h; bv_omega

theorem glue_inv : gJob.ChunkInv mem where
  data := word 8 0 (by decide) (by decide) (by decide) (by decide +kernel)
  cl := word 9 0 (by decide) (by decide) (by decide) (by decide +kernel)
  view := word 9 8 (by decide) (by decide) (by decide) (by decide +kernel)
  base := word 11 0 (by decide) (by decide) (by decide) (by decide +kernel)
  widthAt := word 11 8 (by decide) (by decide) (by decide) (by decide +kernel)
  len := word 11 16 (by decide) (by decide) (by decide) (by decide +kernel)
  width := show 0 < 64 by decide
  noWrap := ⟨by show (0x11000 : BitVec 64).toNat + 8 ≤ 2 ^ 64; decide, by show (0x11100 : BitVec 64).toNat + 16 ≤ 2 ^ 64; decide, by show (0x11300 : BitVec 64).toNat + 24 ≤ 2 ^ 64; decide⟩
  mapped := mapped_of (hold 19 (by decide)) 24 (by decide)
  fits := show (0x12200 : BitVec 64).toNat + 24 * 1 < 2 ^ 64 by decide
  apart p hp hr := by
    have h1 := glue_reads hr
    have h2 : (p - (0x12200 : BitVec 64)).toNat < 24 := hp
    bv_omega
  src := ⟨word 10 0 (by decide) (by decide) (by decide) (by decide +kernel), word 12 0 (by decide) (by decide) (by decide) (by decide +kernel), word 12 8 (by decide) (by decide) (by decide) (by decide +kernel),
    word 12 16 (by decide) (by decide) (by decide) (by decide +kernel), word 13 0 (by decide) (by decide) (by decide) (by decide +kernel), word 15 0 (by decide) (by decide) (by decide) (by decide +kernel),
    word 15 8 (by decide) (by decide) (by decide) (by decide +kernel), ⟨by show (0x11800 : BitVec 64).toNat + 48 ≤ 2 ^ 64; decide, hold 16 (by decide)⟩, fun i ↦ (match i with
      | 0 => ⟨word 14 8 (by decide) (by decide) (by decide) (by decide +kernel), word 14 16 (by decide) (by decide) (by decide) (by decide +kernel),
          ⟨by show (0x12000 : BitVec 64).toNat + 24 ≤ 2 ^ 64; decide, hold 17 (by decide)⟩, by decide⟩
      | 1 => ⟨word 14 56 (by decide) (by decide) (by decide) (by decide +kernel), word 14 64 (by decide) (by decide) (by decide) (by decide +kernel),
          ⟨by show (0x12100 : BitVec 64).toNat + 24 ≤ 2 ^ 64; decide, hold 18 (by decide)⟩, by decide⟩),
    by show (0x11200 : BitVec 64).toNat + 8 ≤ 2 ^ 64; decide, by show (0x11400 : BitVec 64).toNat + 24 ≤ 2 ^ 64; decide, by show (0x11500 : BitVec 64).toNat + 8 ≤ 2 ^ 64; decide,
    by show (0x11600 : BitVec 64).toNat + 96 ≤ 2 ^ 64; decide, by show (0x11700 : BitVec 64).toNat + 16 ≤ 2 ^ 64; decide,
    ⟨hold 22 (by decide), by decide +kernel⟩, ⟨hold 23 (by decide), by decide +kernel⟩⟩

/-- **The premises of `GlueRun` hold together**: for a claim of a job with one entry, on `904` bytes of stack. -/
theorem glue_entry : ClaimOf 1 (gJob.job 0 0).tasks claim ∧ ClaimPre 904 (gJob.job 0 0) 0x5000 gJob.ChunkInv gJob.Bytes (fun _ _ ↦ True) claim (regs 0x11000) ∧ GotSeen (regs 0x11000) 904 :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨rfl, rfl, rfl, stack _ (by decide), by decide, fun p hp hb ↦ by
    have h1 : (p - ((0x20008 : BitVec 64) - BitVec.ofNat 64 904)).toNat < 912 := hp
    rcases hb with h | h
    · have := glue_reads h; bv_omega
    · have h2 : (p - (0x12200 : BitVec 64)).toNat < 24 := h
      bv_omega, word 24 0 (by decide) (by decide) (by decide) (by decide +kernel), glue_inv, trivial, rfl⟩, got _ (by decide)⟩

#guard_axioms fold_entry
#guard_axioms glue_entry

end

end ProverX64V3Clmul.Whir.Chunks.Example
