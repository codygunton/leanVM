module

public import ProverAsm.Bus.X64.VFold.Exit
public import ProverAsm.Bus.X64.VFold.AddStep
public import ProverAsm.Bus.X64.VFold.F
public import ProverAsm.Bus.X64.VFold.G3Step
public import ProverAsm.Bus.X64.VFold.G3Search
public import ProverAsm.Bus.X64.VFold.G3Rows
public import ProverAsm.Bus.X64.VFold.Rw2Step
public import ProverAsm.Bus.X64.VFold.E2
public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.VFold.Fk
public import ProverAsm.Bus.X64.VFold.Fl
public import ProverAsm.Bus.X64.VFold.Fz
public import ProverAsm.Bus.X64.VFold.Mq
public import ProverAsm.Bus.X64.VFold.N9
public import ProverAsm.Bus.X64.VFold.Rw2
public import ProverAsm.Bus.X64.VFold.Stage

/-!
# `vertical::fold`'s task's contract

`vfold_spec`: the ingested `vertical::fold::{closure#4}` placed on the host meets
`VFoldSpec groupEnc rt S`, given `memcpy`'s contract with `Sm` bytes of stack, `memset`'s with
`Sz`, `flush`'s with `Sf`, and those plus 8888 bytes for the task. The loop's cuts as a table (`Pt`,
cut `c` at group `n`), each step strictly decreasing `μ`: `2 ^ 70` per group left, within a group a
rank per cut (a search's probe by its range, ghost 41). The fact carried over a group: the message
`vmsgAt`, the groups written (`VDone`) and the group pinned to `n` (`Xa`); from the group's test on
(`n9`), the group not covered too (`Xb`). A covered group moves the fact one group on (`xa_next`).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.Products.VMessage (arith)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

/-- Before the group's test: the groups below `g 31` written, the group `n`. -/
def Ya (inputs : Fin 3 → Vertical.Input) (r : E) (dst : Fin 3 → BitVec 64) (i n : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  VDone inputs r dst i (g 31).toNat d.dmem ∧ (g 31).toNat = n

/-- From the group's test on: `VY` (the groups written, the group not covered), the group `n`. -/
def Yb (inputs : Fin 3 → Vertical.Input) (r : E) (dst : Fin 3 → BitVec 64) (i n : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  VY inputs r dst i g d ∧ (g 31).toNat = n

/-- The message and `Ya`. -/
def Xa (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (dst : Fin 3 → BitVec 64) (i n : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MsgQ (vmsgAt inputs r eq i (g 31).toNat) g ∧ Ya inputs r dst i n g d

/-- The message and `Yb`. -/
def Xb (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (dst : Fin 3 → BitVec 64) (i n : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MsgQ (vmsgAt inputs r eq i (g 31).toNat) g ∧ Yb inputs r dst i n g d

/-- The loop's cut `c` at group `n`. -/
def Pt [Host] (k S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (c n : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  let A (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) :=
    At2 k m0 48 (Out S m0) (Hv inputs dst i m0) B P g st
  let a := Xa inputs r eq dst i n
  let b := Xb inputs r eq dst i n
  let yb := Yb inputs r dst i n
  match c with
  | 0 => A h fun g d => Ph S inputs dst i m0 g d ∧ a g d
  | 1 => A p1 fun g d => Pp1 S inputs dst i m0 g d ∧ a g d
  | 2 => A f1 fun g d => Pf1 S inputs dst i m0 g d ∧ a g d
  | 3 => A e1 fun g d => Pe1 S inputs dst i m0 g d ∧ a g d
  | 4 => A n9 fun g d => Pn9 S inputs dst i m0 g d ∧ b g d
  | 5 => A p2 fun g d => Pp2 S inputs dst i m0 g d ∧ b g d
  | 6 => A f2 fun g d => Pf2 S inputs dst i m0 g d ∧ b g d
  | 7 => A e2 fun g d => Pe2 S inputs dst i m0 g d ∧ b g d
  | 8 => A rw2 fun g d => Prw2 S inputs dst i m0 g d ∧ b g d
  | 9 => A rf2 fun g d => Prf2 S inputs dst i m0 g d ∧ b g d
  | 10 => A pd2 fun g d => Ppd2 S inputs dst i m0 g d ∧ b g d
  | 11 => A g2 fun g d => Pg2 S inputs dst i m0 g d ∧ b g d
  | 12 => A p3 fun g d => Pp3 S inputs dst i m0 g d ∧ b g d
  | 13 => A f3 fun g d => Pf3 S inputs dst i m0 g d ∧ b g d
  | 14 => A e3 fun g d => Pe3 S inputs dst i m0 g d ∧ b g d
  | 15 => A rw3 fun g d => Prw3 S inputs dst i m0 g d ∧ b g d
  | 16 => A rf3 fun g d => Prf3 S inputs dst i m0 g d ∧ b g d
  | 17 => A pd3 fun g d => Ppd3 S inputs dst i m0 g d ∧ b g d
  | 18 => A fo fun g d => Pfo S inputs dst i m0 g d ∧ b g d
  | 19 => A fz fun g d => Pfz S inputs dst i m0 g d ∧ b g d
  | 20 => A fk fun g d => Pfk S inputs r dst i m0 g d ∧ b g d
  | 21 => A fl fun g d => Pfl S inputs r eq dst i m0 g d ∧ yb g d
  | 22 => A mq fun g d => Pmq S inputs r eq dst i m0 g d ∧ yb g d
  | 23 => A Add.k0 (PBk (Qk S inputs r eq dst i m0 n (VY inputs r dst i)) Add.BlkG
      (arith 15 (vFold inputs r (task inputs i).1 n) (eq.lo8 (n % 2 ^ shOf eq))) Add.F0
      (Products.VMessage.msgN (vpreM inputs r eq i n).sums))
  | 24 => A ms (fun g d => Pms S inputs dst i m0 g d ∧ Ams inputs r eq dst i g d) ∧ (g 31).toNat = n
  | _ => False

/-- A cut's rank within its group: in the order of the group's cuts, a search's probe by its range. -/
def rank (c : Nat) (g : Nat → BitVec 64) : Nat :=
  match c with
  | 1 => 18446744073709551616 * 29 + (g 41).toNat
  | 5 => 18446744073709551616 * 25 + (g 41).toNat
  | 12 => 18446744073709551616 * 18 + (g 41).toNat
  | c => 18446744073709551616 * (30 - c)

/-- The measure: `2 ^ 70` per group left to the task's end, the rank within. -/
def μ (inputs : Fin 3 → Vertical.Input) (i c n : Nat) (g : Nat → BitVec 64) : Nat :=
  (vEnd inputs i - n) * 1180591620717411303424 + rank c g

end

public section

/-- The message before the task's first group: `Message::new`. -/
theorem vmsgAt_first {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {i : Nat} :
    vmsgAt inputs r eq i (task inputs i).2 = Vertical.Message.new eq (task inputs i).2 := by
  unfold vmsgAt
  split <;> simp

/-- No group of the task is below its first. -/
theorem vfoldGroups_ge {inputs : Fin 3 → Vertical.Input} {i : Nat} {j : Fin 3 × Nat}
    (hj : j ∈ vfoldGroups inputs i) : (task inputs i).2 ≤ j.2 := by
  unfold vfoldGroups at hj
  dsimp only at hj
  by_cases h : (task inputs i).1 < 3
  · rw [dite_eq_left_of_eq_true (eq_true h)] at hj
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hj
    have := List.mem_range'_1.mp (List.mem_filter.mp hg).1
    exact this.1
  · rw [dite_eq_right_of_eq_false (eq_false h)] at hj
    cases hj

/-- A group of the task is not covered by its tree's runs. -/
theorem vfoldGroups_nc {inputs : Fin 3 → Vertical.Input} {i : Nat} {j : Fin 3 × Nat}
    (hj : j ∈ vfoldGroups inputs i) :
    Vertical.covered (vRuns inputs (task inputs i).1) (16 * j.2) (16 * j.2 + 16) = false := by
  unfold vfoldGroups at hj
  dsimp only at hj
  by_cases h : (task inputs i).1 < 3
  · rw [dite_eq_left_of_eq_true (eq_true h)] at hj
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hj
    have := (List.mem_filter.mp hg).2
    simp only [vRuns, h, ↓reduceDIte]
    simpa using this
  · rw [dite_eq_right_of_eq_false (eq_false h)] at hj
    cases hj

section
variable [Host] {rt : Runtime} {S k : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

theorem ya_keep (hpre : VFoldPre rt S inputs r eq dst i inp m0) (n : Nat) : YKeep S m0 (Ya inputs r dst i n) :=
  fun g g' d d' ⟨hd, hn⟩ h31 hmem =>
    ⟨by rw [h31]; exact hd.keepOut hpre fun a hs _ => hmem a hs, by rw [h31]; exact hn⟩

theorem yb_keep (hpre : VFoldPre rt S inputs r eq dst i inp m0) (n : Nat) : YKeep S m0 (Yb inputs r dst i n) :=
  fun g g' d d' ⟨hy, hn⟩ h31 hmem => ⟨vy_keep hpre g g' d d' hy h31 hmem, by rw [h31]; exact hn⟩

theorem xa_keep (hpre : VFoldPre rt S inputs r eq dst i inp m0) (n : Nat) :
    XKeep S m0 (Xa inputs r eq dst i n) :=
  xkeep_msg (ya_keep hpre n)

theorem xb_keep (hpre : VFoldPre rt S inputs r eq dst i inp m0) (n : Nat) :
    XKeep S m0 (Xb inputs r eq dst i n) :=
  xkeep_msg (yb_keep hpre n)

/-- **The group's test**: `Xa` and the group not covered give `Xb`. -/
theorem to_b {g : Nat → BitVec 64} {st : MachineState} {n : Nat}
    (h : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9
      (fun g d => Pn9 S inputs dst i m0 g d ∧ Xa inputs r eq dst i n g d) g st) :
    At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9
      (fun g d => Pn9 S inputs dst i m0 g d ∧ Xb inputs r eq dst i n g d) g st :=
  { h with p := ⟨h.p.1, h.p.2.1, ⟨h.p.2.2.1, h.p.1.nc⟩, h.p.2.2.2⟩ }

/-- **A covered group**: `Xa` one group on. -/
theorem xa_next (hpre : VFoldPre rt S inputs r eq dst i inp m0) {n : Nat} (hn : (task inputs i).2 ≤ n)
    {G : Nat → BitVec 64} {d : MachineData}
    (h : XAdv S inputs i m0 (Xa inputs r eq dst i n) G d) : Xa inputs r eq dst i (n + 1) G d := by
  obtain ⟨g0, d0, ⟨hq, hd, h0⟩, h31, hc, h33, hm, hmem⟩ := h
  have ht := (task_facts hpre).2.2.2.2.2.2.1
  rw [h0] at h31 hc hq hd
  have hc' : Vertical.covered (coarsen (inputs ⟨_, ht⟩).ones 1) (16 * n) (16 * n + 16) = true := by
    simpa only [vRuns, ht, ↓reduceDIte] using hc
  refine ⟨by rw [h31, vmsgAt_cov ht hn hc']; exact hq.keep h33 hm, ?_, h31⟩
  rw [h31]
  intro j hj hlt
  by_cases he : j.2 = n
  · have := vfoldGroups_nc hj
    rw [he, hc] at this
    cases this
  · exact (VDone.keepOut hpre hd fun a hs _ => hmem a hs) j hj (by omega)

/-- `Qk` with `Yb` gives `Qk` with `VY`. -/
theorem qk_vy {n : Nat} {g : Nat → BitVec 64} {d : MachineData} {n' : Nat}
    (h : Qk S inputs r eq dst i m0 n (Yb inputs r dst i n') g d) : Qk S inputs r eq dst i m0 n (VY inputs r dst i) g d :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1.1,
    h.2.2.2.2.2.2.2.2⟩

/-- **The exit**: from `x0`, the contract's return. -/
theorem exit_run (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {Sf : Nat} (hF : FlushSpecW C Sf)
    (hSf : Sf + 8888 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) x0
      (fun g d => Px0 S inputs dst i m0 g d ∧ VX inputs r eq dst i g d) g st) :
    Eventually C.tr (VFin S inputs r eq dst i m0) st := by
  refine Eventually.bindR (x0_step hp hpre hS hcpy hSm hA) fun st1 ⟨g1, h1⟩ => ?_
  refine Eventually.bindR (x1_step hp hpre hS hF hSf h1) fun st2 ⟨g2, h2⟩ => ?_
  exact x2_step hp hpre hS h2

/-- `Xa` at `x0` gives `VX`. -/
theorem x0_vx {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (h : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) x0
      (fun g d => Px0 S inputs dst i m0 g d ∧ Xa inputs r eq dst i n g d) g st) :
    At2 k m0 48 (Out S m0) (Hv inputs dst i m0) x0
      (fun g d => Px0 S inputs dst i m0 g d ∧ VX inputs r eq dst i g d) g st :=
  { h with p := ⟨h.p.1, h.p.2.1, h.p.2.2.1⟩ }

/-- A cut's group below the task's end. -/
theorem n_lt {g : Nat → BitVec 64} {d : MachineData} (hP : Ph S inputs dst i m0 g d) :
    (g 31).toNat < vEnd inputs i := by
  have := hP.lt
  rw [hP.en] at this
  exact this

/-- **Each cut's step**: to the contract's return, or to a cut of smaller measure. -/
theorem pt_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {Sz : Nat} (hset : MemsetW C rt Sz)
    (hSz : Sz + 8888 ≤ S) {Sf : Nat} (hF : FlushSpecW C Sf) (hSf : Sf + 8888 ≤ S)
    (c n : Nat) (g : Nat → BitVec 64) (st : MachineState) (h : Pt k S inputs r eq dst i m0 c n g st) :
    Eventually C.tr (fun st' => VFin S inputs r eq dst i m0 st' ∨
      ∃ c' n' g', Pt k S inputs r eq dst i m0 c' n' g' st' ∧ μ inputs i c' n' g' < μ inputs i c n g) st := by
  have h41 : ∀ g' : Nat → BitVec 64, (g' 41).toNat < 18446744073709551616 := fun g' => (g' 41).isLt
  have ha := xa_keep hpre (r := r) (eq := eq) n
  have hb := xb_keep hpre (r := r) (eq := eq) n
  match c, h with
  | 0, h =>
    refine Eventually.monoR (h_step hp hpre hS ha h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨1, n, g', h', by have := h41 g'; simp only [μ, rank]; omega⟩
    · exact ⟨2, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨4, n, g', to_b h', by simp only [μ, rank]; omega⟩
  | 1, h =>
    refine Eventually.monoR (p1_step hp hpre hS ha h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h', hlt⟩ | ⟨g', h'⟩
    · exact ⟨1, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨2, n, g', h', by have := h41 g; simp only [μ, rank]; omega⟩
  | 2, h =>
    refine Eventually.monoR (f1_step hp hpre hS ha h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨4, n, g', to_b h', by simp only [μ, rank]; omega⟩
    · exact ⟨3, n, g', h', by simp only [μ, rank]; omega⟩
  | 3, h =>
    have hn : (task inputs i).2 ≤ n := h.p.2.2.2 ▸ h.p.1.first
    have hE : n < vEnd inputs i := h.p.2.2.2 ▸ n_lt h.p.1.toPh
    refine Eventually.bindR (e1_step hp hpre hS ha h) fun st' h' => ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩ | ⟨g', h'⟩
    · exact Eventually.monoR (exit_run hp hpre hS hcpy hSm hF hSf
        (x0_vx (n := n + 1) { h' with p := ⟨h'.p.1, xa_next hpre hn h'.p.2⟩ })) fun _ h => .inl h
    · exact .done _ (.inr ⟨0, n + 1, g', { h' with p := ⟨h'.p.1, xa_next hpre hn h'.p.2⟩ },
        by simp only [μ, rank]; omega⟩)
    · exact .done _ (.inr ⟨4, n, g', to_b h', by simp only [μ, rank]; omega⟩)
  | 4, h =>
    refine Eventually.monoR (n9_step hp hpre hS hcpy hSm hb h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩ | ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨8, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨11, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨5, n, g', h', by have := h41 g'; simp only [μ, rank]; omega⟩
    · exact ⟨6, n, g', h', by simp only [μ, rank]; omega⟩
  | 5, h =>
    refine Eventually.monoR (p2_step hp hpre hS hb h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h', hlt⟩ | ⟨g', h'⟩
    · exact ⟨5, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨6, n, g', h', by have := h41 g; simp only [μ, rank]; omega⟩
  | 6, h =>
    refine Eventually.monoR (f2_step hp hpre hS hcpy hSm hb h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨8, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨11, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨7, n, g', h', by simp only [μ, rank]; omega⟩
  | 7, h =>
    refine Eventually.monoR (e2_step hp hpre hS hcpy hSm hb h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨8, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨11, n, g', h', by simp only [μ, rank]; omega⟩
  | 8, h =>
    refine Eventually.monoR (rw2_step hp hpre hS hcpy hSm hb h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨9, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨10, n, g', h', by simp only [μ, rank]; omega⟩
  | 9, h =>
    exact Eventually.monoR (rf2_step hp hpre hS hcpy hSm hb h) fun st' ⟨g', h'⟩ =>
      .inr ⟨11, n, g', h', by simp only [μ, rank]; omega⟩
  | 10, h =>
    exact Eventually.monoR (pd2_step hp hpre hS hcpy hSm hb h) fun st' ⟨g', h'⟩ =>
      .inr ⟨11, n, g', h', by simp only [μ, rank]; omega⟩
  | 11, h =>
    refine Eventually.monoR (g2_step hp hpre hS hcpy hSm hb h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩ | ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨15, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨18, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨13, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨12, n, g', h', by have := h41 g'; simp only [μ, rank]; omega⟩
  | 12, h =>
    refine Eventually.monoR (p3_step hp hpre hS hb h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h', hlt⟩ | ⟨g', h'⟩
    · exact ⟨12, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨13, n, g', h', by have := h41 g; simp only [μ, rank]; omega⟩
  | 13, h =>
    refine Eventually.monoR (f3_step hp hpre hS hcpy hSm hb h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨15, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨18, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨14, n, g', h', by simp only [μ, rank]; omega⟩
  | 14, h =>
    refine Eventually.monoR (e3_step hp hpre hS hcpy hSm hb h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨15, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨18, n, g', h', by simp only [μ, rank]; omega⟩
  | 15, h =>
    refine Eventually.monoR (rw3_step hp hpre hS hcpy hSm hb h) fun st' h' => .inr ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
    · exact ⟨16, n, g', h', by simp only [μ, rank]; omega⟩
    · exact ⟨17, n, g', h', by simp only [μ, rank]; omega⟩
  | 16, h =>
    exact Eventually.monoR (rf3_step hp hpre hS hcpy hSm hb h) fun st' ⟨g', h'⟩ =>
      .inr ⟨18, n, g', h', by simp only [μ, rank]; omega⟩
  | 17, h =>
    exact Eventually.monoR (pd3_step hp hpre hS hcpy hSm hb h) fun st' ⟨g', h'⟩ =>
      .inr ⟨18, n, g', h', by simp only [μ, rank]; omega⟩
  | 18, h =>
    exact Eventually.monoR (fo_step hp hpre hS hset hSz hb h) fun st' ⟨g', h'⟩ =>
      .inr ⟨19, n, g', h', by simp only [μ, rank]; omega⟩
  | 19, h =>
    exact Eventually.monoR (fz_step hp hpre hS hb h) fun st' ⟨g', h'⟩ =>
      .inr ⟨20, n, g', h', by simp only [μ, rank]; omega⟩
  | 20, h =>
    refine Eventually.monoR (fk_step hp hpre hS hF hSf (yb_keep hpre n) h) fun st' h' => ?_
    rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
    · exact .inr ⟨21, n, g', h', by simp only [μ, rank]; omega⟩
    · exact .inr ⟨22, n, g', h', by simp only [μ, rank]; omega⟩
  | 21, h =>
    exact Eventually.monoR (fl_step hp hpre hS (yb_keep hpre n) h) fun st' ⟨g', h'⟩ =>
      .inr ⟨22, n, g', h', by simp only [μ, rank]; omega⟩
  | 22, h =>
    have hn : (g 31).toNat = n := h.p.2.2
    refine Eventually.monoR (mq_step hp hpre hS (yb_keep hpre n) h) fun st' ⟨g', h'⟩ => ?_
    rw [hn] at h'
    exact .inr ⟨23, n, g', { h' with p := ⟨qk_vy h'.p.1, h'.p.2⟩ }, by simp only [μ, rank]; omega⟩
  | 23, h =>
    exact Eventually.monoR (add_step hp hpre hS h) fun st' ⟨g', h', hn⟩ =>
      .inr ⟨24, n, g', ⟨h', hn⟩, by simp only [μ, rank]; omega⟩
  | 24, ⟨h, hn⟩ =>
    have hE : n < vEnd inputs i := hn ▸ n_lt h.p.1.toPh
    refine Eventually.bindR (ms_step hp hpre hS h) fun st' h' => ?_
    rcases h' with ⟨g', h', h31⟩ | ⟨g', h'⟩
    · exact .done _ (.inr ⟨0, n + 1, g', { h' with p := ⟨h'.p.1, h'.p.2.1, h'.p.2.2, by rw [h31, hn]⟩ },
        by simp only [μ, rank]; omega⟩)
    · exact Eventually.monoR (exit_run hp hpre hS hcpy hSm hF hSf h') fun _ h => .inl h

/-- **`vertical::fold`'s task meets its contract**, with `memcpy`'s contract for `Sm` bytes of
stack, `memset`'s for `Sz`, `flush`'s for `Sf`, and those plus 8888 bytes for the task, under every run that bounds
its writes. -/
theorem vfold_specW {C : WConf} (hp : Placed code k) {Sm Sz Sf : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S)
    (hset : MemsetW C rt Sz) (hSz : Sz + 8888 ≤ S) (hF : FlushSpecW C Sf) (hSf : Sf + 8888 ≤ S) :
    VFoldSpecW C groupEnc rt S := by
  intro inputs r eq dst i inp m0 ⟨hpre, hW⟩
  have : WIn C (TaskW S (outs inputs dst i m0) m0) := ⟨hW⟩
  have hS : 8888 ≤ S := by omega
  have hl : Kraken.label! vFoldLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bindR (entry_step hp hpre hS) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bindR (f_step hp hpre hS hA) fun st1 ⟨g1, h1⟩ => ?_
  refine Eventually.bindR (ft_step hp hpre hS h1) fun st2 ⟨g2, h2, h31, hz, hb⟩ => ?_
  have hx : Xa inputs r eq dst i (task inputs i).2 g2 st2.data := by
    refine ⟨by rw [h31, vmsgAt_first]; exact msgQ_new hb hz, fun j hj hlt => ?_, h31⟩
    have := vfoldGroups_ge hj
    exact absurd hlt (by omega)
  exact loop (Q := VFin S inputs r eq dst i m0)
    (fun N st => ∃ c n g, N = μ inputs i c n g ∧ Pt k S inputs r eq dst i m0 c n g st)
    (fun _ st ⟨c, n, g, hN, h⟩ => Eventually.monoR (pt_step hp hpre hS hcpy hSm hset hSz hF hSf c n g st h)
      fun _ h' => h'.imp id fun ⟨c', n', g', h2, hlt⟩ => ⟨_, by rw [hN]; exact hlt, c', n', g', rfl, h2⟩)
    ⟨0, (task inputs i).2, g2, rfl, { h2 with p := ⟨h2.p, hx⟩ }⟩

/-- The sequential contract. -/
theorem vfold_spec (hp : Placed code k) {Sm Sz Sf : Nat} (hcpy : MemcpySpec rt Sm) (hSm : Sm + 8888 ≤ S)
    (hset : MemsetSpec rt Sz) (hSz : Sz + 8888 ≤ S) (hF : FlushSpec Sf) (hSf : Sf + 8888 ≤ S) : VFoldSpec groupEnc rt S :=
  fun inputs r eq dst i inp => (vfold_specW hp hcpy.toW hSm hset.toW hSz hF.toW hSf inputs r eq dst i inp).spec

end

end

#guard_axioms vfold_spec

end ProverAsm.Bus.X64.VFold
