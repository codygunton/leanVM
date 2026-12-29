module

public import ProverAsm.Contract.Prove.TranscriptAnnounce
public import ProverAsm.Contract.Bus.Callees
public import Bridge.ProverAsm.Statement.Stages
public import ProverAsm.Bus.X64.Kit

/-!
# The meaning of the eight announced words

`StartPost` states the sizes that `prove_execution` announces as eight words of its frame (`sizesOf`). `ProveSizes` says
what they are: the memory's log-size, the six tables' row counts and `log_inv_rate`. This is the clause that the state
at 2950 owes. Its writers:

| slot of `%rsp` | word | writer |
| --- | --- | --- |
| `2104` | the memory's log-size | `layout::build` (`BuildPost32`): `Witness::log_mem`, offset `280` of the `Witness` at
`1824` |
| `2056` to `2096` | the row counts | `BuildPost32`: `Layout::rows`, offset `160` of the `Layout` at offset `72` of the
`Witness` |
| `136` | `log_inv_rate` | `BuildPost32`'s live slot (`proveBuildLoc.slots`), R13, `LayoutOfFragSpec`'s live register
|

`proveSizes_of_witness` gives it at a state that has the `Witness` and the slot. Between `BuildPost32`'s stop (2656) and
2950 run `drop_glue::<Trace>` and `Witness::committed_size`, which write none of these slots.

`sizesOf_eq`, `announced_eq`, `announcedBytes_eq`: the announced scalars are the specification's (`eOfNat`, as the
verifier's `announce` lists them).
-/

@[expose] public section

namespace ProverAsm.Contract.Transcript

open NativeRustcX64
open ProverAsm.Statement.Commit.X64 (frameAt frameWord)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- **The eight words**: the memory's log-size `logMem`, the tables' row counts `rows`, `log_inv_rate` `ρ`. -/
structure ProveSizes (logMem : Nat) (rows : Vector Nat 6) (ρ : Nat) (m : MachineData) : Prop where
  logMem : frameWord m 2104 = logMem
  rows : ∀ i (h : i < 6), frameWord m (2056 + 8 * i) = rows[i]
  rate : frameWord m 136 = ρ

/-- The announced scalars of these sizes, in order. -/
def sizeScalars (logMem : Nat) (rows : Vector Nat 6) (ρ : Nat) : List E := (logMem :: rows.toList ++ [ρ]).map eOfNat

theorem sizeE_ofNat (n : Nat) : sizeE (BitVec.ofNat 64 n) = eOfNat n := rfl

/-- **The frame's eight words are the sizes.** -/
theorem sizesOf_eq {logMem ρ : Nat} {rows : Vector Nat 6} {m : MachineData} (h : ProveSizes logMem rows ρ m) :
    (sizesOf m).map sizeE = sizeScalars logMem rows ρ := by
  have h0 := h.rows 0 (by decide)
  have h1 := h.rows 1 (by decide)
  have h2 := h.rows 2 (by decide)
  have h3 := h.rows 3 (by decide)
  have h4 := h.rows 4 (by decide)
  have h5 := h.rows 5 (by decide)
  have hl : rows.toList = [rows[0], rows[1], rows[2], rows[3], rows[4], rows[5]] := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < 6 := by simpa using hi
    rw [Vector.getElem_toList]
    interval_cases i <;> rfl
  unfold sizeScalars
  rw [hl, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h.logMem, ← h.rate]
  rfl

theorem announced_eq (s : Sponge) (xs : List (BitVec 64)) : announced s xs = (xs.map sizeE).foldl observed s :=
  (List.foldl_map ..).symm

theorem announcedBytes_eq (xs : List (BitVec 64)) : announcedBytes xs = (xs.map sizeE).flatMap E.toBytes :=
  (List.flatMap_map ..).symm

/-- A number in a word, as the stages' statement gives it. -/
theorem wordOf_natAt {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : ProverAsm.Statement.UsizeAt R d a n) : ProverAsm.Runtime.wordOf d a 8 = n := by
  obtain ⟨hn, hb, -⟩ := h
  refine (ProverAsm.Bus.X64.wordAt_of_usizeAt ⟨hn, ?_⟩).2
  intro i hi
  have hi' : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  have h2 := hb i (by simpa [ProverAsm.Statement.leBytes] using hi')
  rw [h2]
  refine congrArg some ?_
  have hlt : n < 2 ^ 64 := hn
  simp only [ProverAsm.Statement.leBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map, List.getElem_range]
  interval_cases i <;> refine UInt8.toNat_inj.mp ?_ <;>
    first | (simp [Nat.shiftRight_eq_div_pow]; done) | (simp [Nat.shiftRight_eq_div_pow]; omega)

/-- **The clause at 2950 from the `Witness`** at `1824(%rsp)` (`BuildPost32`) and the slot of `log_inv_rate`. -/
theorem proveSizes_of_witness {R : BitVec 64 → Prop} {m : MachineData} {q : List K} {virtOut virtIn : List (List K)}
    {L : ProverAsm.Model.Layout.LayoutRs} {logMem nLog depth steps ρ : Nat}
    (hw : ProverAsm.Statement.WitnessAt R m.dmem (frameAt m 1824) q virtOut virtIn
      (fun d p ↦ ProverAsm.Contract.Bus.Callees.LayoutAt d p L) logMem nLog depth steps) (hρ : frameWord m 136 = ρ) :
    ProveSizes logMem L.rows ρ m := by
  obtain ⟨-, -, -, hl, hm, -⟩ := hw
  have ha : ∀ o k, frameAt m o + BitVec.ofNat 64 k = frameAt m (o + k) := fun o k => by
    show rspOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 k = rspOf m + BitVec.ofNat 64 (o + k)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨?_, fun i hi => ?_, hρ⟩
  · have := wordOf_natAt hm
    rwa [show ProverAsm.Statement.at' (frameAt m 1824) 280 = frameAt m 2104 from ha 1824 280] at this
  · obtain ⟨-, -, -, -, -, -, -, hr⟩ := hl
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt (hr i hi)).2
    rwa [show ProverAsm.Statement.Commit.off (ProverAsm.Statement.Commit.off
        (ProverAsm.Statement.at' (frameAt m 1824) 72) 160) (8 * i) = frameAt m (2056 + 8 * i) by
      show frameAt m 1824 + BitVec.ofNat 64 72 + BitVec.ofNat 64 160 + BitVec.ofNat 64 (8 * i) = _
      rw [ha, ha, ha]] at this

end ProverAsm.Contract.Transcript

end
