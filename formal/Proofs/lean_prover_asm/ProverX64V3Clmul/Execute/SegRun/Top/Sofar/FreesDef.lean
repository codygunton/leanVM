module

public import ProverX64V3Clmul.Execute.SegRun.Top.SafeDef

/-!
# Part of `Frees` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees`:
`table_off_blocks`, `table_off_own`, `scratch_stk`, `mem_of_swap`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints ProverX64V3Clmul.Runtime

open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart' Apart.symm)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv lv' bs : List Region} {tb : Option GPowHdr}
  {d d' : DataMem}

omit [Host] in
/-- The live blocks after `bs` are given back. -/
theorem mem_of_swap (h : LiveSwap σ σ' bs []) (x : Region) :
    x ∈ σ'.live ↔ x ∈ σ.live ∧ x ∉ bs := by
  rw [h x]
  exact ⟨fun hx ↦ hx.resolve_right List.not_mem_nil, .inl⟩

omit [Host] in
/-- A byte of the scratch stack is on the stack with the return address. -/
theorem scratch_stk {m : MachineData} {n : Nat} {p : BitVec 64} (hp : scratch m n p) :
    scratchRet m n p :=
  Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)

/-- `TABLE`'s memory is in none of the function's blocks. -/
theorem table_off_own (h : Sofar c σ lv tb d) (ht : DlogTableAt σ d tb)
    (hb : ∀ b ∈ bs, b ∈ lv) {p : BitVec 64} (hp : TableMem tb p) :
    ¬ σ.own p ∧ (d.get? p).isSome ∧ ¬ InRegions bs p := by
  have hla := h.apart
  rcases hp with hp | ⟨hg, hge, x, hx, hpx⟩
  · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    refine ⟨ht.2.2.1 _ ⟨_, List.mem_singleton_self _, hp⟩, ht.1 i hi, fun ⟨b, hbs, hin⟩ ↦ ?_⟩
    have hbm := hla.2.2 b (h.live_of_lv (hb b hbs))
    exact not_inRange_of_apart' (Apart.symm (((h.fresh b (hb b hbs)).2.2.1 b
      (List.mem_singleton_self _)).1)) ht.2.1 hbm.2.1 hp hin
  · subst hge
    have hxl := tableBlocks_live ht x hx
    obtain ⟨i, hi, rfl⟩ := InRange.exists hpx
    refine ⟨hla.1 x hxl.1 i hi, hxl.2.1 i hi, fun ⟨b, hbs, hin⟩ ↦ ?_⟩
    have hbm := hla.2.2 b (h.live_of_lv (hb b hbs))
    exact not_inRange_of_apart' (Apart.symm (((h.fresh b (hb b hbs)).2.2.1 b
      (List.mem_singleton_self _)).2 hg rfl x hx)) hxl.2.2 hbm.2.1 hpx hin

/-- `TABLE`'s memory is in none of the function's blocks, in the callees' environment. -/
theorem table_off_blocks (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    (hb : ∀ b ∈ bs, b ∈ lv) {p : BitVec 64} (hp : TableMem tb p) :
    ¬ σ.own p ∧ (d.get? p).isSome ∧ ¬ InRegions bs p :=
  table_off_own h henv.table.1 hb hp

end

end ProverX64V3Clmul.Execute.SegRun.Top
