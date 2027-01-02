module

public import ProverAsm.Bus.X64.Products.VMessage.Loop.Entry
public import ProverAsm.Bus.X64.Products.VMessage.Loop.Exit
public import ProverAsm.Bus.X64.Products.VMessage.Load.Pad
public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.Products.VMessage.Load.Add
public import ProverAsm.Bus.X64.Products.VMessage.Load.Steps

/-!
# `vertical::message`'s task's contract

`vmessage_spec`: the ingested `vertical::message::{closure#0}` placed on the host meets
`VMessageSpec rt S`, given `memcpy`'s contract with `Sm` bytes of stack, `flush`'s with `Sf`, and
`Sm + 5816`, `Sf + 5816` bytes for the task. The loop's cuts as a table (`Pt`, kind `c` at group
`j`), each step strictly decreasing `μ`: `2 ^ 64 + 16` per group left, within a group a rank per cut
(the probe's by its range, ghost 41). The exit closes with the task's message (`messageTask_eq`).
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The loop's cut of kind `c` at group `j`: the body, the search's probe, last probe and run's
end, the group not covered, in place, past the table and its padded copy, the block's test, the
head, the exit. -/
def Pt [Host] (k S : Nat) (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task : Nat)
    (m0 : MachineData) (c j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  let A (B : Cut2) (X : (Nat → BitVec 64) → MachineData → Prop) (n : Nat) :=
    At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) B (fun g d => LP S values ones eq task m0 j n g d ∧ X g d) g st
  let nc := Vertical.covered ones (16 * j) (16 * j + 16) = false
  match c with
  | 0 => A lc (fun _ _ => True) j
  | 1 => A sp (fun g _ => Probe 31 ones (envW m0 2) (16 * j) g) j
  | 2 => A sf (fun g _ => Last 31 ones (envW m0 2) (16 * j) g) j
  | 3 => A se (fun g _ => End 31 ones (envW m0 2) (16 * j) g) j
  | 4 => A sn (fun _ _ => nc) j
  | 5 => A gi (fun g _ => g 45 = envW m0 4 + BitVec.ofNat 64 (1536 * j) ∧ 64 * j + 64 ≤ values.size ∧ nc) j
  | 6 => A gp (fun g _ => (g 46).toNat = 64 * j ∧ values.size < 64 * j + 64 ∧ nc) j
  | 7 => A pc (fun g d => PadAt values j d.dmem (g 21) ∧ nc) j
  | 8 => A bt (fun g _ => Slots (Vertical.load values j) g ∧ nc) j
  | 9 => A head (fun _ _ => True) (j + 1)
  | 10 => A ex (fun _ _ => j + 1 = lastG values task) (j + 1)
  | _ => False

/-- A cut's rank within its group: the body above the probe's every range, the probe by its range. -/
def rank (c : Nat) (g : Nat → BitVec 64) : Nat :=
  match c with
  | 0 => 18446744073709551631 | 1 => 9 + (g 41).toNat | 2 => 8 | 3 => 7 | 4 => 6 | 5 => 5 | 6 => 5
  | 7 => 4 | 8 => 3 | 9 => 2 | _ => 1

/-- The measure: `2 ^ 64 + 16` per group left, the rank within. -/
def μ (values : Array E) (task c j : Nat) (g : Nat → BitVec 64) : Nat :=
  (lastG values task - j) * 18446744073709551632 + rank c g

end

public section

section
variable [Host] {rt : Runtime} {k S Sm Sf : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task : Nat}
  {inp : BitVec 64 → Prop} {m0 : MachineData}
variable {C : WConf} [WIn C (TaskW S [(reg m0 .rdi, 96)] m0)]

/-- **Each cut's step**: to the contract's return, or to a cut of smaller measure. -/
theorem pt_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    (hcpy : MemcpyW C rt Sm) (hSm : Sm + 5816 ≤ S) (hF : FlushSpecW C Sf) (hSf : Sf + 5816 ≤ S)
    (c j : Nat) (g : Nat → BitVec 64) (st : MachineState) (h : Pt k S values ones eq task m0 c j g st) :
    Eventually C.tr (fun st' => Done S values ones eq task m0 st' ∨
      ∃ c' j' g', Pt k S values ones eq task m0 c' j' g' st' ∧
        μ values task c' j' g' < μ values task c j g) st := by
  have h41 : ∀ g' : Nat → BitVec 64, (g' 41).toNat < 18446744073709551616 := fun g' => (g' 41).isLt
  match c, h with
  | 0, h =>
    refine Eventually.monoR (l_step hp hpre hS h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨4, j, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨1, j, g', h', by have := h41 g'; simp only [μ, rank]; omega⟩
    · exact ⟨2, j, g', h', by simp only [μ, rank]; omega⟩
  | 1, h =>
    refine Eventually.monoR (p_step hp hpre hS h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h', hd⟩ | ⟨g', h'⟩
    · exact ⟨1, j, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨2, j, g', h', by simp only [μ, rank]; omega⟩
  | 2, h =>
    refine Eventually.monoR (f_step hp hpre hS h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨4, j, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨3, j, g', h', by simp only [μ, rank]; omega⟩
  | 3, h =>
    refine Eventually.monoR (e_step hp hpre hS h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨9, j, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨4, j, g', h', by simp only [μ, rank]; omega⟩
  | 4, h =>
    refine Eventually.monoR (n_step hp hpre hS h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨5, j, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨6, j, g', h', by simp only [μ, rank]; omega⟩
  | 5, h =>
    exact Eventually.monoR (i_step hp hpre hS h) fun st' ⟨g', h'⟩ =>
      .inr ⟨8, j, g', h', by simp only [μ, rank]; omega⟩
  | 6, h =>
    exact Eventually.monoR (g_step hp hpre hS hcpy hSm h) fun st' ⟨g', h'⟩ =>
      .inr ⟨7, j, g', h', by simp only [μ, rank]; omega⟩
  | 7, h =>
    exact Eventually.monoR (c_step hp hpre hS h) fun st' ⟨g', h'⟩ =>
      .inr ⟨8, j, g', h', by simp only [μ, rank]; omega⟩
  | 8, h =>
    have hnc := h.p.2.2
    exact Eventually.bindR (t_step hp hpre hS hF hSf { h with p := ⟨h.p.1, h.p.2.1⟩ }) fun st1 ⟨g1, h1⟩ =>
      Eventually.monoR (a_step hp hpre hS h1 hnc) fun st' ⟨g', h'⟩ =>
        .inr ⟨9, j, g', h', by simp only [μ, rank]; omega⟩
  | 9, h =>
    have hj := h.p.1.1.2.hi
    refine Eventually.monoR (h_step hp hpre hS h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨0, j + 1, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨10, j, g', h', by simp only [μ, rank]; omega⟩
  | 10, h =>
    exact Eventually.monoR (x_step hp hpre hS hcpy hSm hF hSf ⟨g, h⟩) fun _ h' => .inl h'

/-- **`vertical::message`'s task meets its contract**, with `memcpy`'s contract for `Sm` bytes of
stack, `flush`'s for `Sf`, and `Sm + 5816`, `Sf + 5816` bytes for the task, under every run that bounds its writes. -/
theorem vmessage_specW {C : WConf} (hp : Placed code k) (hcpy : MemcpyW C rt Sm) (hSm : Sm + 5816 ≤ S)
    (hF : FlushSpecW C Sf) (hSf : Sf + 5816 ≤ S) : VMessageSpecW C rt S := by
  intro values ones eq task inputs m0 ⟨hpre, hW⟩
  have : WIn C (TaskW S [(reg m0 .rdi, 96)] m0) := ⟨hW⟩
  have hS : 5816 ≤ S := by omega
  have hl : Kraken.label! vMessageLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bindR (en_step hp hpre hS) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bindR (ft_step hp hpre hS hA) fun st1 ⟨g1, h1⟩ => ?_
  exact loop (Q := Done S values ones eq task m0)
    (fun n st => ∃ c j g, n = μ values task c j g ∧ Pt k S values ones eq task m0 c j g st)
    (fun _ st ⟨c, j, g, hn, h⟩ => Eventually.monoR (pt_step hp hpre hS hcpy hSm hF hSf c j g st h) fun _ h' =>
      h'.imp id fun ⟨c', j', g', h2, hlt⟩ => ⟨_, by rw [hn]; exact hlt, c', j', g', rfl, h2⟩)
    ⟨0, task * Vertical.TASK, g1, rfl, h1⟩

/-- The sequential contract. -/
theorem vmessage_spec (hp : Placed code k) (hcpy : MemcpySpec rt Sm) (hSm : Sm + 5816 ≤ S) (hF : FlushSpec Sf) (hSf : Sf + 5816 ≤ S) :
    VMessageSpec rt S :=
  fun values ones eq task inputs => (vmessage_specW hp hcpy.toW hSm hF.toW hSf values ones eq task inputs).spec

end

end

#guard_axioms vmessage_spec

end ProverAsm.Bus.X64.Products.VMessage
