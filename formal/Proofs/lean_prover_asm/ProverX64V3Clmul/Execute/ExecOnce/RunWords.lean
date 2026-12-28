module

public import ProverX64V3Clmul.Execute.ExecOnce.EnvSteps
import all ProverX64V3Clmul.Execute.ExecOnce.Cuts7
import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the `Run` in the frame at 1216

The `Run` lies at `base + 808`, its `RowSet` at `base + 856`.

- `known_wordN`: a word of `n` bytes that a cut states;
- `RunW`: the `Run`'s own words: the registers, the steps, the profile `None`, the headers of the streams and of the
  counts; `runW_1216`: they are so at 1216;
- `rows_1216`: the `RowSet` is empty, six tables without a chunk.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowSetAt RowsAt rowSetBlocks)

@[expose] public section

/-- The `Run`'s address. -/
abbrev runA (c : Call) : BitVec 64 := c.fr.base + BitVec.ofNat 64 808

/-- A `RowSet` without a row: `Vec::new()` six times. -/
def noRows : List RowsHdr := List.replicate 6 ⟨⟨0, 8⟩, []⟩

/-- **The `Run`'s own words** before the walk: `pc`, `fp`, `next_free`, the steps, the profile, the headers of the
streams' `Vec` (ghosts 56 to 58) and of the counts' (`n` counts at ghost 168). -/
structure RunW (c : Call) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  pc : WordAt d (c.fr.base + BitVec.ofNat 64 1080) 4 0
  fp : WordAt d (c.fr.base + BitVec.ofNat 64 1084) 4 0
  nextFree : WordAt d (c.fr.base + BitVec.ofNat 64 1088) 4 ((g 30).toNat % 2 ^ 32)
  steps : WordAt d (c.fr.base + BitVec.ofNat 64 1072) 8 0
  prof : WordAt d (c.fr.base + BitVec.ofNat 64 1048) 8 (2 ^ 64 - 1)
  sCap : WordAt d (c.fr.base + BitVec.ofNat 64 808) 8 (g 56).toNat
  sPtr : WordAt d (c.fr.base + BitVec.ofNat 64 816) 8 (g 57).toNat
  sLen : WordAt d (c.fr.base + BitVec.ofNat 64 824) 8 (g 58).toNat
  cCap : WordAt d (c.fr.base + BitVec.ofNat 64 832) 8 (g 31).toNat
  cPtr : WordAt d (c.fr.base + BitVec.ofNat 64 840) 8 (g 168).toNat
  cLen : WordAt d (c.fr.base + BitVec.ofNat 64 848) 8 (g 31).toNat

end

public section

/-- An empty `RowSet` owns no block. -/
theorem noRows_blocks : rowSetBlocks noRows = [] := by
  decide +kernel

/-- Its buffers' addresses are `Vec::new`'s, not null and aligned. -/
theorem noRows_form : WalkMem.RowSetForm noRows := fun h hh ↦ by
  obtain rfl := List.eq_of_mem_replicate hh
  exact ⟨by decide, fun _ h ↦ by cases h⟩

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {P : (Nat → BitVec 64) → MachineData → Prop}

/-- **A word of `n` bytes that a cut states.** -/
theorem known_wordN {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (hA : AtD k c D B P g st)
    {o n : Nat} {x : Sym} (hw : (⟨0, o, n, x⟩ : Write) ∈ B.words)
    (hx : (x.eval (B.envAt k g st.data)).toNat < 256 ^ n) :
    WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) n (x.eval (B.envAt k g st.data)).toNat := by
  refine wordAt_bytes hx fun i hi ↦ ?_
  have h1 := hA.m.known ⟨0, o, n, x⟩ hw i hi
  rw [show (B.envAt k g st.data).base 0 = c.fr.base from Env.base_eq (region0 hrs hA)] at h1
  rw [addr_add]
  exact h1

/-- **The `Run`'s own words at 1216.** -/
theorem runW_1216 (hA : AtD k c D c1216 P g st) : RunW c g st.data.dmem := by
  have key : ∀ {o n : Nat} {x : Sym}, (⟨0, o, n, x⟩ : Write) ∈ c1216.words →
      (x.eval (c1216.envAt k g st.data)).toNat < 256 ^ n →
      WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) n (x.eval (c1216.envAt k g st.data)).toNat :=
    fun hw hx ↦ known_wordN (more := [(52, 32), (156, 16)]) rfl hA hw hx
  have var : ∀ {o j : Nat}, (⟨0, o, 8, .var j⟩ : Write) ∈ c1216.words →
      WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 (g j).toNat := fun hw ↦ key hw (g _).isLt
  have lit : ∀ {o n v : Nat}, v < 2 ^ 64 → v < 256 ^ n → (⟨0, o, n, .lit v⟩ : Write) ∈ c1216.words →
      WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) n v := fun {o n v} h1 h2 hw ↦ by
    have e : ((Sym.lit v).eval (c1216.envAt k g st.data)).toNat = v := by
      show (BitVec.ofNat 64 v).toNat = v
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
    have h3 := key hw (by rw [e]; exact h2)
    rwa [e] at h3
  have ht : (UnOp.apply .trunc .W32 (g 30)).toNat = (g 30).toNat % 2 ^ 32 := by
    simp [UnOp.apply, low, ext, Width.bits]
    omega
  have h88 := key (o := 1088) (n := 4) (x := .un .trunc .W32 (.var 30)) (by decide +kernel) (by
    show (UnOp.apply .trunc .W32 (g 30)).toNat < _
    rw [ht]
    exact Nat.mod_lt _ (by decide))
  rw [show (Sym.un .trunc .W32 (.var 30)).eval (c1216.envAt k g st.data) = UnOp.apply .trunc .W32 (g 30) from rfl,
    ht] at h88
  exact ⟨lit (by decide) (by decide) (by decide +kernel), lit (by decide) (by decide) (by decide +kernel), h88,
    lit (by decide) (by decide) (by decide +kernel), lit (by decide) (by decide) (by decide +kernel),
    var (by decide +kernel), var (by decide +kernel), var (by decide +kernel), var (by decide +kernel),
    var (by decide +kernel), var (by decide +kernel)⟩

omit [Host] in
/-- The `RowSet`'s words among the cut's: table `j`'s capacity, pointer, length and row count. -/
private theorem rows_words : ∀ j < 6, (⟨0, 856 + 32 * j, 8, .lit 0⟩ : Write) ∈ c1216.words ∧
    (⟨0, 864 + 32 * j, 8, .lit 8⟩ : Write) ∈ c1216.words ∧ (⟨0, 872 + 32 * j, 8, .lit 0⟩ : Write) ∈ c1216.words ∧
    (⟨0, 880 + 32 * j, 8, .lit 0⟩ : Write) ∈ c1216.words := by
  decide +kernel

/-- **The `RowSet` at 1216 is empty.** -/
theorem rows_1216 (hA : AtD k c D c1216 P g st) : RowSetAt st.data.dmem (runA c + 48#64) noRows := by
  have key : ∀ {o v : Nat}, v < 2 ^ 64 → (⟨0, o, 8, .lit v⟩ : Write) ∈ c1216.words →
      WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 v := fun {o v} hv hw ↦ by
    have := known_word (more := [(52, 32), (156, 16)]) rfl hA hw
    rwa [show ((Sym.lit v).eval (c1216.envAt k g st.data)).toNat = v from by
      show (BitVec.ofNat 64 v).toNat = v
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]] at this
  refine ⟨rfl, fun j hj ↦ ⟨0, ?_⟩⟩
  have hj' : j < 6 := hj
  obtain ⟨w0, w1, w2, w3⟩ := rows_words j hj'
  have e : noRows[j]'hj = ⟨⟨0, 8⟩, []⟩ := List.getElem_replicate _
  rw [e, show runA c + 48#64 + BitVec.ofNat 64 (32 * j) = c.fr.base + BitVec.ofNat 64 (856 + 32 * j) by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, addr_add, addr_add]
    congr 2
    omega]
  refine ⟨⟨key (by decide) w0, ?_, ?_, Nat.le_refl _⟩, ?_, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add,
      show 856 + 32 * j + 8 = 864 + 32 * j by omega]
    exact key (by decide) w1
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add,
      show 856 + 32 * j + 16 = 872 + 32 * j by omega]
    exact key (by decide) w2
  · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addr_add,
      show 856 + 32 * j + 24 = 880 + 32 * j by omega]
    exact key (by decide) w3

#guard_axioms runW_1216
#guard_axioms rows_1216

end

end ProverX64V3Clmul.Execute.ExecOnce
