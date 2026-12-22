module

public import ProverAsm.Bus.X64.VFold.EnvObjs

/-!
# `vertical::fold`'s task: the local area

`andq $-64, %rsp; subq $8768, %rsp` (in three steps, with stack probes): a 64-aligned local area
below the frame (`LocOk`), new at `f`, and the callees' return slot below it. What every cut from
`f` on carries (`Base`): memory as at the entry outside the stack and the regions the task writes
(`Mem`), the direction flag clear, the local area, and the environment's words as ghosts (`envG`).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Commit.X64 ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees

set_option Elab.async false

@[expose] public section

/-- The memory the task may change: the stack below the entry's RSP and the regions it writes. -/
def W (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  scratch m0 S a ∨ InRegions (outs inputs dst i m0) a

/-- Memory as at the entry outside `W`. -/
def Mem (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData)
    (d : MachineData) : Prop :=
  SameOutside m0.dmem d.dmem (W S inputs dst i m0)

/-- The local area's base: 64-aligned, its 8768 bytes below the frame's 48, at most 63 bytes
lower. -/
def LocOk (m0 : MachineData) (l : BitVec 64) : Prop :=
  l.toNat % 64 = 0 ∧ l.toNat + 8816 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat ≤ l.toNat + 8879

/-- The ghost of the environment's word `j` (`Cuts.envRs`). -/
def envG (j : Nat) : Nat := if j = 0 then 25 else 26 + j

/-- What every cut from `f` on carries: memory as at the entry outside `W`, the direction flag
clear, the local area at ghost 23 and the return slot 8 below it (ghost 24), the environment's
words. -/
structure Base [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  mem : Mem S inputs dst i m0 d
  df : d.df = false
  loc : LocOk m0 (g 23)
  ret : g 24 = g 23 - BitVec.ofNat 64 8
  env : ∀ j < 7, g (envG j) = envW m0 j

section
variable [Host] {R : LaneReps} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}

/-- The realigned RSP less 8768 is a local area's base. -/
theorem locOk_realign (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 8888 ≤ S) :
    LocOk m0 (((rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551552) -
      BitVec.ofNat 64 8768) := by
  have := stack_facts hpre
  have ha := ProverAsm.Bus.X64.ProductsInto.and_neg64 (rspOf m0 - BitVec.ofNat 64 48)
  rw [rsp_sub_toNat hpre (by omega)] at ha
  unfold LocOk
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [ha]; omega), ha]
  omega

/-- The local area and the return slot: on the stack below the frame. -/
theorem loc_range (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {l : BitVec 64}
    (hl : LocOk m0 l) :
    (rspOf m0).toNat - S ≤ l.toNat - 8 ∧ l.toNat + 8768 ≤ (rspOf m0).toNat - 48 ∧ 8 ≤ l.toNat := by
  have := stack_facts hpre
  obtain ⟨_, h2, h3⟩ := hl
  omega

/-- A range apart from the stack is apart from each range on it. -/
theorem apart_on_stack (hpre : VFoldPre R S inputs r eq dst i inp m0) {b c : BitVec 64} {n n' : Nat}
    (hap : Apart c n' (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (h1 : (rspOf m0).toNat - S ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8) : Apart b n c n' := by
  unfold Apart at hap ⊢
  rw [rsp_sub_toNat hpre le_rfl] at hap
  have := stack_facts hpre
  omega

/-- A range of the stack below the frame: data memory, not wrapping, apart from the frame, outer
memory. -/
theorem stack_fresh (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 48 ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {b : BitVec 64} {n : Nat} (h1 : (rspOf m0).toNat - S ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m0).toNat - 48) :
    Mapped d.dmem b n ∧ NoWrap b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      ∀ j < n, Out S m0 (b + BitVec.ofNat 64 j) := by
  have := stack_facts hpre
  have hs := (pre_parts hpre).2.1
  have h48 := rsp_sub_toNat hpre hS
  refine ⟨fun j hj => hk _ ?_, by unfold NoWrap; omega, by unfold Apart; rw [h48]; omega, fun j hj => ?_⟩
  · have e : b + BitVec.ofNat 64 j =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (b.toNat - ((rspOf m0).toNat - S) + j) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rw [rsp_sub_toNat hpre le_rfl]; omega),
        rsp_sub_toNat hpre le_rfl]
      omega
    rw [e]
    exact hs.2.2 _ (by omega)
  · rw [Out_iff hpre hS, toNat_add_ofNat _ _ (by omega)]; omega

/-- A range of the stack below the entry's RSP is `W`. -/
theorem w_of_stack (hpre : VFoldPre R S inputs r eq dst i inp m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat) : W S inputs dst i m0 a := by
  have := stack_facts hpre
  refine .inl ?_
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl]
  omega


/-- **A leaf keeps `Mem`** when its writes are in `W`. -/
theorem mem_leaf {env : Env} {Sy : SState} {d d' : MachineData} (hM : Mem S inputs dst i m0 d)
    (h0 : env.mem0 = d.dmem) (hm : Match env Sy d') (hwf : env.WFRo)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin Sy lim = true)
    (hW : ∀ a, InLim env lim a → W S inputs dst i m0 a) : Mem S inputs dst i m0 d' := by
  have := hm.sameOutside_within hwf hlim
  rw [h0] at this
  exact (hM.trans this).mono fun a h => h.elim id (hW a)

end

end

end ProverAsm.Bus.X64.VFold
