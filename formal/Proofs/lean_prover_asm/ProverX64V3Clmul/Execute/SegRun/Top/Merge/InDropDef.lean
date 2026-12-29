module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadInDef

/-!
# Part of `InDrop` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDrop`:
`frEnv_wf`, `frEnv_base`, `frEnv_rsp`, `frEnv`, `frEnv_match`, `frS`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.Ends (R_sub_add)

open ProverAsm.Commit.X64 (Apart.symm)

@[expose] public section

/-- The frame alone. -/
def frS : SState := init [2456] [(.rsp, .ptr 0 8)]

end

@[expose] public section

/-- The frame's environment at `m`, the calls returning to `r`. -/
def frEnv [Host] (c : Ctx) (m : MachineData) (r : Nat) : Env :=
  Env.ofMachine m [(c.R - 8#64, 2456)] (fun _ ↦ 0) (Host.addrOf (c.k + r)).toBitVec

end

public section

variable [Host] {c : Ctx} {L : Nat} {ob : BitVec 64} {obl : Nat → List Region} {xb lv bs : List Region}
  {W : List (Nat × Nat)}
  {σ σ' : RtState} {tb : Option GPowHdr} {d d' : DataMem} {S : Nat → Prop}

theorem frEnv_wf {m : MachineData} (h : Mapped m.dmem (c.R - 8#64) 2456 ∧ NoWrap (c.R - 8#64) 2456)
    {r : Nat} : (frEnv c m r).WFRo :=
  (Env.wf_of (env := frEnv c m r) ⟨h, trivial⟩ (List.pairwise_singleton _ _)).toWFRo

theorem frEnv_base (m : MachineData) (r : Nat) : (frEnv c m r).base 0 = c.R - 8#64 :=
  Env.base_eq rfl

theorem frEnv_match {m : MachineData} (h : rspOf m = c.R) {r : Nat} : Match (frEnv c m r) frS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg m .rsp = c.R - 8#64 + BitVec.ofInt 64 8
    exact h.trans (R_sub_add c.R).symm, trivial⟩ trivial trivial trivial

/-- RSP at a leaf at `R`. -/
theorem frEnv_rsp (m : MachineData) (r : Nat) : (Sym.ptr 0 8).eval (frEnv c m r) = c.R := by
  show (frEnv c m r).base 0 + BitVec.ofInt 64 8 = c.R
  rw [frEnv_base, R_sub_add]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
