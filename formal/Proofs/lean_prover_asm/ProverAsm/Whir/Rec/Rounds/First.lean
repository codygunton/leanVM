module

public import ProverAsm.Whir.Rec.Kit.FrameWalk
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverAsm.Contract.Whir.RecImage
import ProverAsm.Whir.Rec.Kit.Entry
import ProverAsm.Commit.X64.Keep.DmemExt
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Elf.X64.Sym.WalkCmd

/-!
# The first level comes to the commitment (x86-64)

`first_commit`: the two moves from block `_343`, where the rounds of level `0` are done (directive 2453, `AtFirst`), to block `_370` (directive 2456, `AtCommit`), where the later levels come too.
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- Block `_343`: word 728 of the frame goes to R12, and R13 is `1`. -/
def atFirst1 : Cut2 where
  i := 2453
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 728 (.var 18)]

sym_walk wFirst1 := run code [] [2456] atFirst1.i atFirst1.S

theorem wFirst_ok : writesWithin wFirst1.S0 [] = true ∧ wFirst1.S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ wFirst1.S0.reg .r12 = some (.var 18) ∧ wFirst1.S0.reg .r13 = some (.lit 1) ∧ wFirst1.S0.reg .r15 = some (.reg .r15) ∧
    wFirst1.S0.reg .r9 = some (.reg .r9) ∧ wFirst1.S0.reg .rdx = some (.reg .rdx) ∧ wFirst1.S0.reg .rcx = some (.reg .rcx) := by decide +kernel

end

theorem oneF : OneRegion atFirst1 recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩

public section

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k : Nat} {level : Whir.Level} {before s : LevelState} {s0 st : MachineState}

omit [Host] in
theorem word_same {m m' : MachineData} (hd : m'.dmem = m.dmem) {o v : Nat} (h : FrWord m0 o v m) : FrWord m0 o v m' := by unfold FrWord at h ⊢; rw [hd]; exact h

omit [Host] in
theorem openedBufs_same {m m' : MachineData} (hd : m'.dmem = m.dmem) {i : Nat} : openedBufs a m0 i m = openedBufs a m0 i m' := by unfold openedBufs laterBufs frBuf; rw [hd]

/-- What each cut keeps, in a state with the same memory and RSP. -/
theorem base_same [Kraken.Labels] {m m' : MachineData} {bufs : List (BitVec 64)} {i : Nat} (h : RecBase rt S σ T pool wp tb cell sc a m0 σ' own bufs i s m) (hk : RecKept rt S σ T pool wp tb cell sc a m0 σ' own m')
    (hr : rspOf m' = rspOf m) (hd : m'.dmem = m.dmem) : RecBase rt S σ T pool wp tb cell sc a m0 σ' own bufs i s m' where
  kept := hk
  fixed := ⟨hr.trans h.fixed.rsp, by rw [hr, hd]; exact h.fixed.words, by rw [hr, hd]; exact h.fixed.witness⟩
  inTask := word_same hd h.inTask
  transcript := by
    have e : levelBufs m0 m' = levelBufs m0 m := by unfold levelBufs frBuf; rw [hd]
    rw [e, hd]
    exact h.transcript
  tables := by have := h.tables; unfold TablesHeld at this ⊢; rw [hd]; exact this
  capW := h.capW.imp fun _ hc ↦ ⟨hc.1, word_same hd hc.2⟩
  none := fun h0 ↦ word_same hd (h.none h0)

omit [Host] in
/-- The opened commitment, in a state with the same memory. -/
theorem opened_same {m m' : MachineData} {i n : Nat} (h : RecOpened a m0 own i level before n m) (hd : m'.dmem = m.dmem) : RecOpened a m0 own i level before n m' where
  held := by have := h.held; unfold OpenedHeld CommitmentHeld ExtBacking at this ⊢; rw [hd]; exact this
  tag := word_same hd h.tag
  msg := by
    have := h.msg
    by_cases hc : i = 0 ∧ wordOf m0.dmem a.data 8 = 2
    · rw [ite_eq_left hc] at this ⊢
      exact ⟨word_same hd this.1, word_same hd this.2.1, word_same hd this.2.2⟩
    · rw [ite_eq_right hc] at this ⊢
      exact ⟨word_same hd this.1, word_same hd this.2.1, word_same hd this.2.2⟩
  rows := fun hi ↦ ⟨word_same hd (h.rows hi).1, word_same hd (h.rows hi).2⟩

/-- **The first level comes to the commitment.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem first_commit (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h : AtFirst rt S σ T pool wp tb cell sc a m0 σ' own level before s st.data) (hpc : st.pc = Host.addrOf (k + 2453)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2456) ∧ AtCommit rt S σ T pool wp tb cell sc a m0 σ' own 0 level before s st'.data ∧ Reaches s0 st') st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨lines, hk⟩ := h.base.kept
  have h728 : WordAt st.data.dmem (fr m0 728) 8 (a.levels.length - 1) := by
    have hw := h.base.fixed.words (728, a.levels.length - 1) (by simp [recFixed])
    rw [hk.rsp] at hw
    exact hw
  have hlt : a.levels.length - 1 < 2 ^ 64 := h728.2 ▸ ProverAsm.Runtime.wordOf_lt_pow st.data.dmem (fr m0 728) 8
  let g : Nat → BitVec 64 := fun j ↦ if j = 17 then rspOf m0 - BitVec.ofNat 64 (recFrame + 8) else BitVec.ofNat 64 (a.levels.length - 1)
  have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  have h18 : (BitVec.ofNat 64 (a.levels.length - 1)).toNat = a.levels.length - 1 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  refine frame_walk H hAr hk hS hp wFirst1 oneF hg hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atFirst1, List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    refine hk.rsp.trans ((ptr_slot oneF hg 0).trans ?_).symm
    simp [slot]
  · simp only [atFirst1, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    show WordAt _ (fr m0 728) 8 (BitVec.ofNat 64 (a.levels.length - 1)).toNat
    rw [h18]
    exact h728
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := wFirst_ok
  obtain ⟨hk1, -, -⟩ := frame_leaf (f' := recFrame) (o := 8) H hAr hk (by decide) hS oneF hg hl1 o2 (by omega) o1 (by decide)
  have hd : st1.data.dmem = st.data.dmem := ProverAsm.Commit.X64.Keep.dmem_ext (hl1.1.sameOutside_within (frame_wf H hAr hk hS oneF hg) o1 · fun ⟨_, hp, _⟩ ↦ absurd hp List.not_mem_nil)
  have hrsp : rspOf st1.data = rspOf st.data := hk1.rsp.trans hk.rsp.symm
  have h12 : WordAt st1.data.dmem (fr m0 728) 8 (reg st1.data .r12).toNat := by
    rw [leaf_reg hl1 o3, hd]
    show WordAt _ _ 8 (BitVec.ofNat 64 (a.levels.length - 1)).toNat
    rw [h18]
    exact h728
  have hB := base_same h.base ⟨lines, hk1⟩ hrsp hd
  have hO := opened_same h.opened hd
  rw [openedBufs_same hd] at hB
  exact .done _ ⟨hl1.2.2, ⟨hB, hO, by rw [leaf_reg hl1 o5]; exact h.size, by rw [leaf_reg hl1 o6]; exact h.reg9, by rw [leaf_reg hl1 o7, hd]; exact h.rdx,
    by rw [leaf_reg hl1 o8, hd]; exact h.rcx, h12, leaf_reg hl1 o4, word_same hd h.index⟩, hr1⟩

end

#guard_axioms first_commit

end ProverAsm.Whir.Rec.Rounds
