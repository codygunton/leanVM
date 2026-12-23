module

public import ProverAsm.Bus.X64.Products.VMessage.Loop.Edges
public import ProverAsm.Bus.X64.Products.VMessage.Search.Steps
public meta import ProverAsm.Bus.X64.Products.VMessage.Loop.Edges

/-!
# `vertical::message`'s task: the loop's head

`h_step`: from the loop's head `head` (group `j` done) to the next group's body `lc` (`σH`: R12 and
R13 a group on), or, the last group done, to the exit `ex` (directive 2220).
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto (badd beq64)
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The loop's exit (directive 2220, `.LBB396_24`): the head's state but R12 and R13 (a group on);
its call `memcpy`'s returning to 2227. -/
def ex : Cut2 := { head with i := 2220, ret := 2227, regs := head.regs.filter fun q => q.1 != .r12 && q.1 != .r13 }

/-- The edge from the head to the next group's body: R12 and R13 a group on. -/
def σH : List (Nat × Sym) := [(29, .bin .add .W64 (.var 29) (.lit 1)), (30, .bin .add .W64 (.lit 1536) (.var 30))]

end

public section

theorem eHn : edgeOk2 σH head lc 8 wHd.S0 dirtyB = true ∧ (head.dirty ++ dirtyB).all (covered σH [] head lc) = true := by
  heavy_decide

theorem eHx : edgeOk2 [] head ex 8 wHd.S0 dirtyB = true ∧ (head.dirty ++ dirtyB).all (covered [] [] head ex) = true := by
  heavy_decide

section
variable [Host] {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- **The loop's head**: the next group's body, or the exit after the last. -/
theorem h_step (hp : Placed code k) (hpre : VMessagePre lanes S values ones eq task inp m0) (hS : 5816 ≤ S)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) head
      (fun g d => LP S values ones eq task m0 j (j + 1) g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st =>
      AtL k S values ones eq task m0 lc (j + 1) (j + 1) (fun _ => True) st ∨
      AtL k S values ones eq task m0 ex j (j + 1) (fun _ => j + 1 = lastG values task) st) st := by
  obtain ⟨⟨⟨hB, hQ⟩, ⟨h22, h21, h19⟩, hI⟩, -⟩ := hA.p
  have hjl := hQ.grp_lt hpre.2.2.2.1
  have hlg : lastG values task < 2 ^ 64 := hQ.e25 ▸ (g 25).isLt
  have ec : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 29) (BitVec.ofNat 64 1)) (g 25) =
      decide (j + 1 = lastG values task) := by
    rw [badd, ofNat_toNat64 (g 29), hQ.grp, ← BitVec.ofNat_add, ofNat_toNat64 (g 25), hQ.e25, beq64]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun e => ofNat_inj (by omega) hlg e, fun e => by rw [e]⟩
  refine At2.walk hp hA (cuts := [lc.i, 2220]) (jt := jt) wHd ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last group done: the exit
    have c := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 29) (BitVec.ofNat 64 1)) (g 25) = true at c
    rw [ec, decide_eq_true_eq] at c
    exact .done _ (.inr ⟨_, lstep (B := ex) hpre hS hA rfl rfl rfl rfl hm hpc eHx (by simp) ksB (by decide) rfl
      (fun r b len hr h => (no_new8 rfl hr h).elim) (fun q hq => by cases hq) (fun q hq => by cases hq) rfl c⟩)
  · -- the next group
    have c := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 29) (BitVec.ofNat 64 1)) (g 25) = false at c
    rw [ec, decide_eq_false_iff_not] at c
    let env := head.envAt k g st.data
    have keep : ∀ i, i ≠ 29 → i ≠ 30 → gOf σH env i = g i := fun i h1 h2 =>
      gOf_none (lookup_none_of_ne fun q hq e => by
        simp only [σH, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp at e <;> omega)
    have hhi := hQ.hi
    have hr := fstep (B := lc) (σ := σH) (Q' := fun g' _ =>
        LoopQ values ones eq task m0 (j + 1) (msgAt values ones eq task (j + 1)) g' ∧ BaseG g' ∧
          AccInv accFacts g' (msgN (msgAt values ones eq task (j + 1)).sums) ∧ True)
      hpre hS hA (fun h => h.1.1.1) rfl rfl rfl rfl hm hpc eHn.1 (List.append_nil _).symm
      (fun a h => by obtain ⟨q, hq, -⟩ := h; cases hq) (by decide) (by decide) eHn.2 ksB (by decide) rfl
      (fun r b len hr h => (no_new8 rfl hr h).elim) (fun _ q hq => by cases hq) (fun q hq => by cases hq)
      ⟨⟨by rw [keep 23 (by omega) (by omega)]; exact hQ.e23, by rw [keep 25 (by omega) (by omega)]; exact hQ.e25,
        by rw [keep 26 (by omega) (by omega)]; exact hQ.e26, by rw [keep 27 (by omega) (by omega)]; exact hQ.e27,
        by rw [keep 28 (by omega) (by omega)]; exact hQ.e28, by rw [keep 31 (by omega) (by omega)]; exact hQ.e31,
        ?_, ?_, by have := hQ.lo; omega, by omega,
        by rw [keep 24 (by omega) (by omega)]; exact hQ.blk,
        fun i hi => by rw [keep _ (by omega) (by omega)]; exact hQ.tot i hi⟩,
        ⟨by rw [keep 22 (by omega) (by omega), keep 21 (by omega) (by omega)]; exact h22,
          by rw [keep 21 (by omega) (by omega)]; exact h21, by rw [keep 19 (by omega) (by omega)]; exact h19⟩,
        accInv_ext (fun i _ => keep _ (by omega) (by omega)) hI, trivial⟩
    · exact .done _ (.inl ⟨_, { hr with p := ⟨⟨⟨hr.p.1, hr.p.2.1⟩, hr.p.2.2.1, hr.p.2.2.2.1⟩, trivial⟩ }⟩)
    · show (BinOp.apply .add .W64 (g 29) (BitVec.ofNat 64 1)).toNat = j + 1
      rw [badd, ofNat_toNat64 (g 29), hQ.grp, ← BitVec.ofNat_add, toNat_of (by omega)]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 1536) (g 30) = _
      rw [badd, hQ.r13, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2

end

end

end ProverAsm.Bus.X64.Products.VMessage
