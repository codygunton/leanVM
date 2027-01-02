module

public import ProverAsm.Whir.Open.Claims.Kit
public import ProverAsm.Whir.Open.Calls.Malloc
public import ProverAsm.Whir.Open.Free
public import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Heavy

/-!
# Calls from a state with the terms half built

- `go_malloc`: `malloc`, from a leaf that calls it. The new block is one of the body's other blocks, `x`.
- `go_free`: `free` of one of `x`.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {Te : Model.Whir.StackOpen.Terms} {F : List E} {more more' : List (Nat × Nat)} {L : List (Nat × Nat)}
  {s0 c : MachineState} {calls : List LibSite} {R : MachineState → Prop}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

/-- A call of `malloc` through a register is one of the stage's. -/
theorem malloc_reg_site {i : Nat} (h : (i, "malloc@GOTPCREL") ∈ regCalls code) : LibSite.c "malloc" (Host.addrOf (k + (i + 1))) RefusedExit ∈ (openStage k calls).libs :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨(i, "malloc@GOTPCREL"), h, rfl⟩)

/-- **`malloc`** of `N` bytes, at directive `i`. `L`: the frame's ranges that the code before the call wrote since the state `m`. -/
theorem go_malloc (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (B : Built' σ' own x Te F more m)
    (hc : CallKept rt S σ T pool wp tb cell sc (openFrame + 8) taken a.ps m0 σ' lines own c.data ∧ Same m0 a.ps L own m.dmem c.data.dmem) (hL : keepsAll L = true) (hk : keepsWords L more' = true)
    (hs : ∀ w ∈ more', w ∈ more) (hpc : c.pc = Kraken.label! "malloc") {i N : Nat} (hret : retOf c.data = Host.addrOf (k + (i + 1))) (hi : LibSite.c "malloc" (Host.addrOf (k + (i + 1))) RefusedExit ∈ (openStage k calls).libs)
    (hdi : (reg c.data .rdi).toNat = N) (h0 : 0 < N) (hr : Reaches s0 c)
    (cont : ∀ r σ'', r.pc = Host.addrOf (k + (i + 1)) → (∀ g, calleeSaved g = true → reg r.data g = reg c.data g) → Same m0 a.ps L own m.dmem r.data.dmem → Same m0 a.ps [] own c.data.dmem r.data.dmem → Reaches s0 r →
      (reg r.data .rax = 0 ∧ (∀ z, Reaches r z → RefusedAt z → StageStop (openStage k calls) s0 z) ∧ Built' σ'' own x Te F more' r.data) ∨
        (reg r.data .rax ≠ 0 ∧ MallocAligned N (reg r.data .rax) ∧ (reg r.data .rax, N) ∉ own ∧ Built' σ'' ((reg r.data .rax, N) :: own) ((reg r.data .rax, N) :: x) Te F more' r.data) → Eventually (step1 Host.exe) R r) :
    Eventually (step1 Host.exe) R c := by
  obtain ⟨hk1, hs1⟩ := hc
  refine malloc_step E.home E.args hmal hSr (by decide) (by decide) hk1 hpc hdi h0 hr fun r σ2 hpc2 hsp2 hst her hr2 hx ↦ ?_
  have h2 : Same m0 a.ps [] own c.data.dmem r.data.dmem := ⟨hst.2.1, hst.2.2.1, hst.2.2.2⟩
  have h3 : Same m0 a.ps L own m.dmem r.data.dmem := (List.append_nil L ▸ hs1.trans h2 fun _ h ↦ h)
  have hw : ∀ w ∈ more', OfrWord m0 w.1 w.2 r.data := h3.words hk fun w hw ↦ B.mid.more w (hs w hw)
  have h4 : Same m0 a.ps L (own.filter (· ∉ x)) m.dmem r.data.dmem := ⟨h3.frame, h3.held.sub fun b hb ↦ (List.mem_filter.mp hb).1, h3.state⟩
  have hnx := (List.nodup_append.mp B.busy_nodup).1
  refine cont r σ2 (hpc2.trans hret) hst.1 h3 h2 hr2 (hx.imp (fun ⟨h0, why, hk2⟩ ↦ ⟨h0, fun z hz hf ↦ .lib hi (hf.exit why) ⟨c, r, ⟨hr, hpc, hret⟩, her, hpc2.trans hret, hsp2, h0, trivial, hz⟩, ?_⟩) fun ⟨h0, hal, hnew, hk2⟩ ↦ ⟨h0, hal, hnew, ?_⟩)
  · exact B.quiet hk2 h4 hL (fun _ hb _ ↦ hb) (fun b hb ↦ B.mid.held b (List.mem_append_left _ hb)) hnx (fun _ hb ↦ .inl hb) hw
  · refine B.quiet hk2 h4 hL (fun _ hb _ ↦ List.mem_cons_of_mem _ hb) (fun b hb ↦ ?_) (List.nodup_cons.mpr ⟨fun hx ↦ hnew (B.mid.held _ (List.mem_append_left _ hx)), hnx⟩) (fun b hb ↦ ?_) hw
    · exact (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (B.mid.held b (List.mem_append_left _ hb))
    · exact (List.mem_cons.mp hb).elim (fun e ↦ .inr (e ▸ hnew)) .inl

/-- **`free`** of the body's block `b`. -/
theorem go_free (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) {b : BitVec 64 × Nat} (B : Built' σ' own (b :: x) Te F more m)
    (hc : CallKept rt S σ T pool wp tb cell sc (openFrame + 8) taken a.ps m0 σ' lines own c.data ∧ Same m0 a.ps L own m.dmem c.data.dmem) (hL : keepsAll L = true) (hk : keepsWords L more' = true)
    (hs : ∀ w ∈ more', w ∈ more) (hpc : c.pc = Kraken.label! "free") (hdi : reg c.data .rdi = b.1) (hr : Reaches s0 c)
    (cont : ∀ r σ'', r.pc = retOf c.data → (∀ g, calleeSaved g = true → reg r.data g = reg c.data g) → Same m0 a.ps L (own.filter (· ≠ b)) m.dmem r.data.dmem →
      Same m0 a.ps [] (own.filter (· ≠ b)) c.data.dmem r.data.dmem → Reaches s0 r → Built' σ'' (own.filter (· ≠ b)) x Te F more' r.data → Eventually (step1 Host.exe) R r) : Eventually (step1 Host.exe) R c := by
  obtain ⟨hk1, hs1⟩ := hc
  have hb : b ∈ own := B.mid.held b (List.mem_append_left _ List.mem_cons_self)
  have hnx := List.nodup_cons.mp (List.nodup_append.mp B.busy_nodup).1
  refine (eventually_reaches (free_step E.home E.args hfree hSr (by decide) (by decide) hk1 hb hpc hdi (R := fun r ↦ ∃ σ'', r.pc = retOf c.data ∧ (∀ g, calleeSaved g = true → reg r.data g = reg c.data g) ∧
    Same m0 a.ps L (own.filter (· ≠ b)) m.dmem r.data.dmem ∧ Same m0 a.ps [] (own.filter (· ≠ b)) c.data.dmem r.data.dmem ∧ Built' σ'' (own.filter (· ≠ b)) x Te F more' r.data) fun r σ2 hpc2 hk2 hsv hfr how hps ↦ .done _ ⟨σ2, hpc2, hsv, ?_⟩)).bind
    fun r ⟨⟨σ2, h1, h2, h3, h3', h4⟩, h5⟩ ↦ cont r σ2 h1 h2 h3 h3' (hr.trans h5) h4
  have mf : ∀ {b'}, b' ∈ own.filter (· ≠ b) ↔ b' ∈ own ∧ b' ≠ b := fun {b'} ↦ by simp [List.mem_filter]
  have h3 : Same m0 a.ps L (own.filter (· ≠ b)) m.dmem r.data.dmem :=
    (List.append_nil L ▸ (show Same m0 a.ps L (own.filter (· ≠ b)) m.dmem c.data.dmem from ⟨hs1.frame, hs1.held.sub fun b hb ↦ (mf.mp hb).1, hs1.state⟩).trans ⟨hfr, how, hps⟩ fun _ h ↦ h)
  refine ⟨h3, ⟨hfr, how, hps⟩, B.quiet hk2 ⟨h3.frame, h3.held.sub fun b' hb' ↦ ?_, h3.state⟩ hL (fun b' hb' hx ↦ mf.mpr ⟨hb', fun e ↦ hx (e ▸ List.mem_cons_self)⟩) (fun b' hb' ↦ mf.mpr ⟨B.mid.held b' (List.mem_append_left _ (List.mem_cons_of_mem _ hb')),
    fun e ↦ hnx.1 (e ▸ hb')⟩) hnx.2 (fun _ hb ↦ .inl (List.mem_cons_of_mem _ hb)) (h3.words hk fun w hw ↦ B.mid.more w (hs w hw))⟩
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hb'
  exact mf.mpr ⟨h1, fun e ↦ of_decide_eq_true h2 (e ▸ List.mem_cons_self)⟩

end

#guard_axioms go_malloc
#guard_axioms go_free

end ProverAsm.Whir.Open.Claims
