module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.DWalk
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.DWalk

/-!
# A non-full leaf's insert at `i < L`: the walks

From `LM1 i` (the keys moved), the values' `memmove` (from `96 + 24 i`, `3 · g 84` bytes, one
entry up), returning to `LM2 i`; from `LM2 i` the entry written at `i`, the length one more, to the
key's entry `PG`. One walk per `i < 10`; the checks decided here (rule 14).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The values' bytes moved: `3 · g 84`. -/
def mvS : Sym := .bin .add .W64 (.var 84) (.bin .mul .W64 (.var 84) (.lit 2))

/-- The new length: `g 85 + 1`, its low 16 bits. -/
def lenS : Sym := .un .trunc .W16 (.un .trunc .W32 (.bin .add .W64 (.var 85) (.lit 1)))

/-- The values' `memmove`'s range: the values from `i + 1` on. -/
def climV (i : Nat) : List (Nat × Nat × Nat) := [(11, 120 + 24 * i, 360)]

/-- The values' `memmove`. -/
def okL1 (i : Nat) (lf : Leaf) : Bool :=
  lf.stop == .call "memmove" (LM2 i).i &&
    callOk2 [] [] [] (LM1 i) (LM2 i) 12 lf.S [(0, 0, fsz)] (climV i) [] &&
    lf.S.reg .rdi == some (.ptr 11 ((120 + 24 * i : Nat) : Int)) &&
    lf.S.reg .rsi == some (.ptr 11 ((96 + 24 * i : Nat) : Int)) && writesWithin lf.S [(0, 0, fsz)] &&
    lf.S.reg .rdx == some mvS && lf.S.reg .rsp == some (.ptr 0 0) &&
    ((LM1 i).dirty ++ [(0, 0, fsz)]).all (covered [] [] (LM1 i) (LM2 i))

/-- The entry written at `i`, to `PG`. -/
def okL2 (i : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at PG.i && edgeOk2 (σI i) (LM2 i) PG 11 lf.S (limI i) && writesWithin lf.S (limI i) &&
    insWritesS lenS i lf.S && ((LM2 i).dirty ++ [(0, 0, fsz)]).all (covered (σI i) [] (LM2 i) PG)

sym_walk wL10 := run code jt dcuts (LM1 0).i (LM1 0).S
sym_walk wL11 := run code jt dcuts (LM1 1).i (LM1 1).S
sym_walk wL12 := run code jt dcuts (LM1 2).i (LM1 2).S
sym_walk wL13 := run code jt dcuts (LM1 3).i (LM1 3).S
sym_walk wL14 := run code jt dcuts (LM1 4).i (LM1 4).S
sym_walk wL15 := run code jt dcuts (LM1 5).i (LM1 5).S
sym_walk wL16 := run code jt dcuts (LM1 6).i (LM1 6).S
sym_walk wL17 := run code jt dcuts (LM1 7).i (LM1 7).S
sym_walk wL18 := run code jt dcuts (LM1 8).i (LM1 8).S
sym_walk wL19 := run code jt dcuts (LM1 9).i (LM1 9).S
sym_walk wL20 := run code jt dcuts (LM2 0).i (LM2 0).S
sym_walk wL21 := run code jt dcuts (LM2 1).i (LM2 1).S
sym_walk wL22 := run code jt dcuts (LM2 2).i (LM2 2).S
sym_walk wL23 := run code jt dcuts (LM2 3).i (LM2 3).S
sym_walk wL24 := run code jt dcuts (LM2 4).i (LM2 4).S
sym_walk wL25 := run code jt dcuts (LM2 5).i (LM2 5).S
sym_walk wL26 := run code jt dcuts (LM2 6).i (LM2 6).S
sym_walk wL27 := run code jt dcuts (LM2 7).i (LM2 7).S
sym_walk wL28 := run code jt dcuts (LM2 8).i (LM2 8).S
sym_walk wL29 := run code jt dcuts (LM2 9).i (LM2 9).S

theorem okLM1_0 (lv : List Leaf) (h : run code jt dcuts (LM1 0).i (LM1 0).S = some lv) :
    lv.all (okL1 0) = true := by
  rw [wL10] at h; cases h; decide +kernel
theorem okLM1_1 (lv : List Leaf) (h : run code jt dcuts (LM1 1).i (LM1 1).S = some lv) :
    lv.all (okL1 1) = true := by
  rw [wL11] at h; cases h; decide +kernel
theorem okLM1_2 (lv : List Leaf) (h : run code jt dcuts (LM1 2).i (LM1 2).S = some lv) :
    lv.all (okL1 2) = true := by
  rw [wL12] at h; cases h; decide +kernel
theorem okLM1_3 (lv : List Leaf) (h : run code jt dcuts (LM1 3).i (LM1 3).S = some lv) :
    lv.all (okL1 3) = true := by
  rw [wL13] at h; cases h; decide +kernel
theorem okLM1_4 (lv : List Leaf) (h : run code jt dcuts (LM1 4).i (LM1 4).S = some lv) :
    lv.all (okL1 4) = true := by
  rw [wL14] at h; cases h; decide +kernel
theorem okLM1_5 (lv : List Leaf) (h : run code jt dcuts (LM1 5).i (LM1 5).S = some lv) :
    lv.all (okL1 5) = true := by
  rw [wL15] at h; cases h; decide +kernel
theorem okLM1_6 (lv : List Leaf) (h : run code jt dcuts (LM1 6).i (LM1 6).S = some lv) :
    lv.all (okL1 6) = true := by
  rw [wL16] at h; cases h; decide +kernel
theorem okLM1_7 (lv : List Leaf) (h : run code jt dcuts (LM1 7).i (LM1 7).S = some lv) :
    lv.all (okL1 7) = true := by
  rw [wL17] at h; cases h; decide +kernel
theorem okLM1_8 (lv : List Leaf) (h : run code jt dcuts (LM1 8).i (LM1 8).S = some lv) :
    lv.all (okL1 8) = true := by
  rw [wL18] at h; cases h; decide +kernel
theorem okLM1_9 (lv : List Leaf) (h : run code jt dcuts (LM1 9).i (LM1 9).S = some lv) :
    lv.all (okL1 9) = true := by
  rw [wL19] at h; cases h; decide +kernel

/-- **Every leaf of the walk from `LM1 i`** checks. -/
theorem walkLM1_ok : ∀ i, i < 10 → ∀ lv, run code jt dcuts (LM1 i).i (LM1 i).S = some lv →
    lv.all (okL1 i) = true
  | 0, _ => okLM1_0
  | 1, _ => okLM1_1
  | 2, _ => okLM1_2
  | 3, _ => okLM1_3
  | 4, _ => okLM1_4
  | 5, _ => okLM1_5
  | 6, _ => okLM1_6
  | 7, _ => okLM1_7
  | 8, _ => okLM1_8
  | 9, _ => okLM1_9
  | _ + 10, h => absurd h (by omega)

theorem okLM2_0 (lv : List Leaf) (h : run code jt dcuts (LM2 0).i (LM2 0).S = some lv) :
    lv.all (okL2 0) = true := by
  rw [wL20] at h; cases h; decide +kernel
theorem okLM2_1 (lv : List Leaf) (h : run code jt dcuts (LM2 1).i (LM2 1).S = some lv) :
    lv.all (okL2 1) = true := by
  rw [wL21] at h; cases h; decide +kernel
theorem okLM2_2 (lv : List Leaf) (h : run code jt dcuts (LM2 2).i (LM2 2).S = some lv) :
    lv.all (okL2 2) = true := by
  rw [wL22] at h; cases h; decide +kernel
theorem okLM2_3 (lv : List Leaf) (h : run code jt dcuts (LM2 3).i (LM2 3).S = some lv) :
    lv.all (okL2 3) = true := by
  rw [wL23] at h; cases h; decide +kernel
theorem okLM2_4 (lv : List Leaf) (h : run code jt dcuts (LM2 4).i (LM2 4).S = some lv) :
    lv.all (okL2 4) = true := by
  rw [wL24] at h; cases h; decide +kernel
theorem okLM2_5 (lv : List Leaf) (h : run code jt dcuts (LM2 5).i (LM2 5).S = some lv) :
    lv.all (okL2 5) = true := by
  rw [wL25] at h; cases h; decide +kernel
theorem okLM2_6 (lv : List Leaf) (h : run code jt dcuts (LM2 6).i (LM2 6).S = some lv) :
    lv.all (okL2 6) = true := by
  rw [wL26] at h; cases h; decide +kernel
theorem okLM2_7 (lv : List Leaf) (h : run code jt dcuts (LM2 7).i (LM2 7).S = some lv) :
    lv.all (okL2 7) = true := by
  rw [wL27] at h; cases h; decide +kernel
theorem okLM2_8 (lv : List Leaf) (h : run code jt dcuts (LM2 8).i (LM2 8).S = some lv) :
    lv.all (okL2 8) = true := by
  rw [wL28] at h; cases h; decide +kernel
theorem okLM2_9 (lv : List Leaf) (h : run code jt dcuts (LM2 9).i (LM2 9).S = some lv) :
    lv.all (okL2 9) = true := by
  rw [wL29] at h; cases h; decide +kernel

/-- **Every leaf of the walk from `LM2 i`** checks. -/
theorem walkLM2_ok : ∀ i, i < 10 → ∀ lv, run code jt dcuts (LM2 i).i (LM2 i).S = some lv →
    lv.all (okL2 i) = true
  | 0, _ => okLM2_0
  | 1, _ => okLM2_1
  | 2, _ => okLM2_2
  | 3, _ => okLM2_3
  | 4, _ => okLM2_4
  | 5, _ => okLM2_5
  | 6, _ => okLM2_6
  | 7, _ => okLM2_7
  | 8, _ => okLM2_8
  | 9, _ => okLM2_9
  | _ + 10, h => absurd h (by omega)

theorem walkLM1_some : ∀ i, i < 10 → ∃ lv, run code jt dcuts (LM1 i).i (LM1 i).S = some lv
  | 0, _ => ⟨_, wL10⟩
  | 1, _ => ⟨_, wL11⟩
  | 2, _ => ⟨_, wL12⟩
  | 3, _ => ⟨_, wL13⟩
  | 4, _ => ⟨_, wL14⟩
  | 5, _ => ⟨_, wL15⟩
  | 6, _ => ⟨_, wL16⟩
  | 7, _ => ⟨_, wL17⟩
  | 8, _ => ⟨_, wL18⟩
  | 9, _ => ⟨_, wL19⟩
  | _ + 10, h => absurd h (by omega)

theorem walkLM2_some : ∀ i, i < 10 → ∃ lv, run code jt dcuts (LM2 i).i (LM2 i).S = some lv
  | 0, _ => ⟨_, wL20⟩
  | 1, _ => ⟨_, wL21⟩
  | 2, _ => ⟨_, wL22⟩
  | 3, _ => ⟨_, wL23⟩
  | 4, _ => ⟨_, wL24⟩
  | 5, _ => ⟨_, wL25⟩
  | 6, _ => ⟨_, wL26⟩
  | 7, _ => ⟨_, wL27⟩
  | 8, _ => ⟨_, wL28⟩
  | 9, _ => ⟨_, wL29⟩
  | _ + 10, h => absurd h (by omega)

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
