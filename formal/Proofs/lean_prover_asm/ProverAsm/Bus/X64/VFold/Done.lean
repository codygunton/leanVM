module

public import ProverAsm.Bus.X64.VFold.Out
public import ProverAsm.Bus.X64.VFold.Msg
public import ProverAsm.Bus.X64.VFold.Enc

/-!
# `vertical::fold`'s task: the groups it has written

`VDone n`: each group the task writes below `n` holds its folded group's bytes (`encG`). `VX`:
what the loop carries of the task's results at its group `g 31`: the message `vmsgAt`, the groups
before it written. `out_pair`: two of the task's groups are apart; `out_not_low`: a byte of one is
in no range of a loop's cut's regions below 15 (the frame, the local area, the environment's).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64

set_option Elab.async false

@[expose] public section

/-- The groups task `i` writes below `n`: their bytes the folded groups'. -/
def VDone (inputs : Fin 3 → Vertical.Input) (r : E) (dst : Fin 3 → BitVec 64) (i n : Nat) (d : DataMem) :
    Prop :=
  ∀ j ∈ vfoldGroups inputs i, j.2 < n →
    BytesAt d (vfoldOut dst j).1 (encG (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2))

/-- The loop's results at its group `g 31`: the message (`MsgQ` of `vmsgAt`), the groups written. -/
abbrev VX (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (dst : Fin 3 → BitVec 64) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MsgQ (vmsgAt inputs r eq i (g 31).toNat) g ∧ VDone inputs r dst i (g 31).toNat d.dmem

end

public section

/-- `VDone` where the groups' bytes are the same. -/
theorem VDone.keep {inputs : Fin 3 → Vertical.Input} {r : E} {dst : Fin 3 → BitVec 64} {i n : Nat}
    {d d' : DataMem} (h : VDone inputs r dst i n d)
    (hk : ∀ j ∈ vfoldGroups inputs i, j.2 < n → ∀ x < 1536,
      d'.get? ((vfoldOut dst j).1 + BitVec.ofNat 64 x) = d.get? ((vfoldOut dst j).1 + BitVec.ofNat 64 x)) :
    VDone inputs r dst i n d' := fun j hj hn x hx => by
  rw [hk j hj hn x (by rwa [encG_length] at hx)]
  exact h j hj hn x hx

/-- The task's groups are its tree's. -/
theorem vfoldGroups_fst {inputs : Fin 3 → Vertical.Input} {i : Nat} {j : Fin 3 × Nat}
    (hj : j ∈ vfoldGroups inputs i) : j.1.val = (task inputs i).1 := by
  unfold vfoldGroups at hj
  dsimp only at hj
  by_cases h : (task inputs i).1 < 3
  · rw [dite_eq_left_of_eq_true (eq_true h)] at hj
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hj
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h)] at hj
    cases hj

/-- A pairwise symmetric relation holds of any two distinct members. -/
theorem pairwise_ne {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R → (∀ a b, R a b → R b a) →
    ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, _, ha, _, _ => by cases ha
  | x :: l, h, hs, a, b, ha, hb, hne => by
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact hx b hb'
    · exact hs _ _ (hx a ha')
    · exact pairwise_ne hl hs ha' hb' hne

section
variable [Host] {rt : Runtime} {S k : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}

/-- A byte of an output group. -/
theorem out_addr (hpre : VFoldPre rt S inputs r eq dst i inp m0) {j : Fin 3 × Nat} (hj : j ∈ vfoldGroups inputs i)
    {x : Nat} (hx : x < 1536) :
    ((vfoldOut dst j).1 + BitVec.ofNat 64 x).toNat = (vfoldOut dst j).1.toNat + x := by
  have := (out_facts hpre hj).2.2.1
  unfold NoWrap at this
  exact toNat_add_ofNat _ _ (by omega)

/-- **Two of the task's groups are apart.** -/
theorem out_pair (hpre : VFoldPre rt S inputs r eq dst i inp m0) {j j' : Fin 3 × Nat}
    (hj : j ∈ vfoldGroups inputs i) (hj' : j' ∈ vfoldGroups inputs i) (hne : j ≠ j') :
    Apart (vfoldOut dst j).1 1536 (vfoldOut dst j').1 1536 := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := pre_parts hpre
  have hp := (List.pairwise_cons.mp h8).2
  rw [List.pairwise_map] at hp
  exact pairwise_ne hp (fun a b h => by unfold Apart at *; omega) hj hj' hne

/-- **A byte of an output group is in no range of a loop's cut's region below 15** (within it). -/
theorem out_not_low (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {j : Fin 3 × Nat}
    (hj : j ∈ vfoldGroups inputs i) {c : Cut2} (hc : c.rs.take 15 = loopRs) {G : Nat → BitVec 64}
    {d : MachineData} (hf : Fixed m0 48 G) (hP : Pl S inputs dst i m0 G d)
    (hlab : ∀ l ∈ labs, G (15 + l.2) = (Kraken.label! l.1).toBitVec) {r2 lo hi : Nat} (hr2 : r2 < 15)
    {b : BitVec 64} {sz : Nat} (hb : (c.envAt k G d).regions[r2]? = some (b, sz)) (hsz : hi ≤ sz) {x : Nat}
    (hx : x < 1536) :
    ¬(b.toNat + lo ≤ ((vfoldOut dst j).1 + BitVec.ofNat 64 x).toNat ∧
      ((vfoldOut dst j).1 + BitVec.ofNat 64 x).toNat < b.toNat + hi) := by
  have ha := out_apart hpre hS hj hc hf hP hlab hr2 hb
  rw [out_addr hpre hj hx]
  unfold Apart at ha
  omega

end

end

end ProverAsm.Bus.X64.VFold
