module

public import ProverX64V3Clmul.Execute.WalkMem.Top

/-!
# `walk::<Mem>`'s hint handlers: the entry's walk state (x86-64)

Every hint handler's first walk starts from `handlerS [40] [5] [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)]
[]`: the loop's fixed regions, then the hint's 40 bytes (region `5`, read-only), R14 the hint and
RBP the `Mem`. From `HintPre`:

- `HintPre.hint_apart`: the hint is apart from the fixed regions (its bytes are the plan's reads,
  which `Held` keeps off the loop's regions);
- `HintPre.entry_wf`: the environment with the hint is well formed;
- `HintPre.entry_match`: the machine at the entry matches the walk's state.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)

@[expose] public section

/-- The hint's address at a hint handler's entry: the `i`th of the list at `hp`. -/
def hintAt (hp : BitVec 64) (i : Nat) : BitVec 64 := hp + BitVec.ofNat 64 (40 * i)

/-- The hint handlers' extra region: the hint's 40 bytes. -/
def hintEx (hp : BitVec 64) (i : Nat) : List Region := [(hintAt hp i, 40)]

/-- **A hint handler's entry state**: the fixed regions, the hint (region `5`, read-only), R14 the
hint, RBP the `Mem`. -/
def hintS : SState := handlerS [40] [5] [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)] []

section
variable [Host] {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {h : RHint} {sid : Nat}
  {m : MachineData}

/-- **The hint is apart from the fixed regions**: its bytes are the plan's reads, none in the
loop's regions. -/
theorem HintPre.hint_apart (H : HintPre c s L i n hp sp h sid m) :
    ∀ r ∈ c.fixedRegs, Apart (hintAt hp i) 40 r.1 r.2 := by
  intro r hr
  refine apart_of_forall H.hintReads.1 (H.on.fixed_noWrap hr) (by decide) (c.fixedRegs_pos r hr)
    fun j hj hin ↦ H.on.held.reads _ ⟨r, List.mem_append_left _ hr, hin⟩ (H.hintReads.2 j hj)

/-- **The hint as a walk's extra region**: mapped, not wrapping, apart from the fixed regions. -/
theorem HintPre.hint_ok (H : HintPre c s L i n hp sp h sid m) :
    (Mapped m.dmem (hintAt hp i) 40 ∧ NoWrap (hintAt hp i) 40) ∧
      ∀ r ∈ c.fixedRegs, Apart (hintAt hp i) 40 r.1 r.2 :=
  ⟨⟨H.hintMapped, H.hintReads.1⟩, H.hint_apart⟩

/-- **Read-only data as a walk's extra region**: mapped, not wrapping, apart from the fixed
regions. -/
theorem On.roData_ok (h : On c s L m) {q : Region}
    (hq : q ∈ roData) : (Mapped m.dmem q.1 q.2 ∧ NoWrap q.1 q.2) ∧
      ∀ r ∈ c.fixedRegs, Apart q.1 q.2 r.1 r.2 :=
  ⟨⟨(h.held.roOk q hq).1, (h.held.roOk q hq).2.1⟩, fun r hr ↦
    (h.held.ro r (List.mem_append_left _ hr) q hq).symm⟩

/-- `Cell::UNWRITTEN`'s 24 bytes are read-only data. -/
theorem zeroWord_mem_roData : (addrOf zeroWordLabel, 24) ∈ roData := by
  simp [roData, keccakRoLabels_eq]

/-- **A walk's leaf that wrote nothing**, RSP `R`: memory, RSP and the direction flag as at the
walk's start, the loop's state still held. -/
theorem On.leaf_quiet {m' : MachineData} (h : On c s L m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} (hm : Match (c.env m ex ro ret) S m')
    (hmem : S.mem = []) (hrsp : S.reg .rsp = some (.ptr 0 8)) :
    m'.dmem = m.dmem ∧ rspOf m' = rspOf m ∧ m'.df = m.df ∧ On c s L m' := by
  have hd : m'.dmem = m.dmem := hm.dmem_eq_ro hwf hmem
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hr : rspOf m' = rspOf m := by
    show m'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp, h.rsp]
    exact (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)
  exact ⟨hd, hr, hm.df, h.congr hd hr hm.df⟩

/-- **The entry's environment is well formed.** -/
theorem HintPre.entry_wf (H : HintPre c s L i n hp sp h sid m) (ret : BitVec 64) :
    (c.env m (hintEx hp i) [5] ret).WFRo := by
  refine H.on.env_wf (fun e he ↦ ?_) (fun e he ↦ ?_) fun j j' e e' hne _ hj hj' ↦ ?_
  · rw [hintEx, List.mem_singleton] at he
    subst he
    exact ⟨H.hintMapped, H.hintReads.1⟩
  · rw [hintEx, List.mem_singleton] at he
    subst he
    exact H.hint_apart
  · have h1 := (List.getElem?_eq_some_iff.mp hj).1
    have h2 := (List.getElem?_eq_some_iff.mp hj').1
    simp only [hintEx, List.length_singleton] at h1 h2
    omega

/-- **The machine at a hint handler's entry matches `hintS`.** -/
theorem HintPre.entry_match (H : HintPre c s L i n hp sp h sid m) (ret : BitVec 64) :
    Match (c.env m (hintEx hp i) [5] ret) hintS m := by
  have h5 : (c.env m (hintEx hp i) [5] ret).regions[5]? = some (hintAt hp i, 40) := rfl
  have h2 : (c.env m (hintEx hp i) [5] ret).regions[2]? = some (c.ma, memBytes) := rfl
  refine H.on.handler_match (ex := hintEx hp i) (ro := [5]) (ret := ret)
    (regs := [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)]) (ws := []) (al := []) (labs := []) (bd := [])
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ?_
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  intro p hp'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl
  · exact H.r14.trans ((eval_ptr h5 0).trans (BitVec.add_zero _)).symm
  · exact H.rbp.trans ((eval_ptr h2 0).trans (BitVec.add_zero _)).symm

end

end

end ProverX64V3Clmul.Execute.WalkMem
