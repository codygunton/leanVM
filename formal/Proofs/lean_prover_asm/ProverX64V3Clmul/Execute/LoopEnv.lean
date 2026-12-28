module

public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.ReplaceLow
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Pool.Basic

/-!
# A walk's loop, from the machine to the symbolic executor and back (x86-64)

`walk::<Mem>` and `walk::<Segment>` run their loops on locals in a frame, and each piece of a loop
walks the code (`sym_walk`, `walk_then`) in the environment of the machine at the piece's start.
Its first regions are the loop's fixed ones (`fixed`: the frame from `R - 8`, a callee's return
slot, then the objects), then the piece's own (`ex`). This module is generic over the loop: its
lemmas take the fixed regions as a list.

- `env`, `state`: the environment and the symbolic state at a piece's start, RSP `.ptr 0 8`.
- `env_wf`: the environment is well formed, given the regions' facts.
- `env_match`: the machine matches `state`, given the registers', words' and aliases' facts.
- Agreement: a word, a `Vec`'s element, a stream stay where memory agrees on their bytes.
-/

namespace ProverX64V3Clmul.Execute.LoopEnv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (inRange_off inRange_off0 inRange_sub WordAt.of_agreeIn)

@[expose] public section

/-! ## The environment and the symbolic state -/

theorem regionsOk_snd : ∀ l : List (BitVec 64 × Nat), RegionsOk (l.map (·.2)) l
  | [] => trivial
  | _ :: l => ⟨rfl, regionsOk_snd l⟩

theorem allOf_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self, allOf_forall fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩

section

variable [Kraken.Labels] {m : MachineData} {fixed ex : List Region} {ro : List Nat}
  {ret : BitVec 64}

omit [Kraken.Labels] in
/-- A word of `n` bytes is below `256 ^ n`. -/
theorem lt_of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) :
    v < 256 ^ n := by
  rw [← h.2]
  unfold wordOf
  clear h
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.pow_zero, Nat.lt_one_iff]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.pow_succ]
    have := ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt
    have h := Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ this)
    omega

end

/-! ## Agreement -/

section

variable {d d' : DataMem}

end

end

end ProverX64V3Clmul.Execute.LoopEnv
