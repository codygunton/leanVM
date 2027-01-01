module

public import ProverAsm.Whir.X64.RecDrain.Kit
public import Elf.X64.Sym.Cfg.Acc

/-!
# The trampoline's bytes, for any step relation

A claim runs beside others, so its steps are stated for any relation `tr` that takes the steps within the claim's own bytes (`Runs`): the machine's steps with no bound, or those of a claim of
a dispatch. `RdC`: what the claim may read: the job's words, the table, the rows, **its worker's slot and no other**, its stack. `WrC`: what it may write: the slot and the stack.

- `runs_step1`: the machine's steps are such a relation;
- `cut_in`: a cut's regions are within these bytes, so each walk from it is a run under `tr` (`At2.walkR`).
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Whir

@[expose] public section

/-- The bytes that claim `c` may read, entered at `m0` with `S` bytes of stack. -/
def RdC [Kraken.Labels] (S : Nat) (m0 : MachineData) (P : Prm) (c : Claim) (q : BitVec 64) : Prop :=
  (∃ r ∈ envRegions P.data P.v P.rc P.mc P.pv P.ev P.cell, InRange r.1 r.2 q) ∨ InRange tabA 16 q ∨ InRange (P.slot c.worker) 32 q ∨
    InRange P.pp (24 * P.p.length) q ∨ InRange P.ep (24 * P.eq.length) q ∨ scratchRet m0 S q

/-- The bytes that it may write. -/
def WrC (S : Nat) (m0 : MachineData) (P : Prm) (c : Claim) (q : BitVec 64) : Prop := InRange (P.slot c.worker) 32 q ∨ scratchRet m0 S q

/-- **`tr` takes the claim's steps**: each step within its bytes. -/
def Runs [Host] (tr : MachineState → (MachineState → Prop) → Prop) (S : Nat) (m0 : MachineData) (P : Prm) (c : Claim) : Prop :=
  ∀ s Q, step1Acc (RdC S m0 P c) (WrC S m0 P c) Host.exe s Q → tr s Q

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {P : Prm} {c : Claim} {σ0 : RtState} {m0 : MachineData}

/-- The machine's steps with no bound take the claim's. -/
theorem runs_step1 : Runs (step1 Host.exe) S m0 P c := fun _ _ h => Kraken.Effects.AllAcc.all h

/-- A region after the frame is of bytes that the claim reads. -/
theorem regs0_rd {i : Nat} (h0 : 0 < i) {b : BitVec 64} {n : Nat} (h : (regs0 m0 P c)[i]? = some (b, n)) : ∀ j < n, RdC S m0 P c (b + BitVec.ofNat 64 j) := by
  have env : ∀ r ∈ envRegions P.data P.v P.rc P.mc P.pv P.ev P.cell, r.2 ≤ 2 ^ 64 → ∀ j < r.2, RdC S m0 P c (r.1 + BitVec.ofNat 64 j) := fun r hr hn j hj => .inl ⟨r, hr, inRange_self hn hj⟩
  have h10 : i < 10 := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simpa [regs0] using this
  match i, h10, h0 with
  | 1, _, _ => cases h; exact env (P.data, 16) (by simp [envRegions]) (by show _ ≤ 2 ^ 64; norm_num)
  | 2, _, _ => cases h; exact fun j hj => .inr (.inl (inRange_self (by decide) hj))
  | 3, _, _ => cases h; exact env (P.v, 24) (by simp [envRegions]) (by show _ ≤ 2 ^ 64; norm_num)
  | 4, _, _ => cases h; exact env (P.rc, 8) (by simp [envRegions]) (by show _ ≤ 2 ^ 64; norm_num)
  | 5, _, _ => cases h; exact env (P.mc, 16) (by simp [envRegions]) (by show _ ≤ 2 ^ 64; norm_num)
  | 6, _, _ => cases h; exact env (P.pv + 8#64, 16) (by simp [envRegions]) (by show _ ≤ 2 ^ 64; norm_num)
  | 7, _, _ => cases h; exact env (P.ev + 8#64, 16) (by simp [envRegions]) (by show _ ≤ 2 ^ 64; norm_num)
  | 8, _, _ => cases h; exact env (P.cell, 8) (by simp [envRegions]) (by show _ ≤ 2 ^ 64; norm_num)
  | 9, _, _ => cases h; exact fun j hj => .inr (.inr (.inl (inRange_self (by decide) hj)))

/-- The frame is the claim's stack. -/
theorem frame_rd (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) {i : Nat} (hi : i < 120) : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 112 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hfr : (rspOf m0 - BitVec.ofNat 64 112 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 112 + i := by
    rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
  exact frame_stack hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)

/-- **A region that every cut has** is within the claim's bytes; one that the cut may write is the frame or the slot. -/
theorem regs0_in (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) {ro : List Nat} (hro : (ro0.all fun r => ro.contains r) = true) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (regs0 m0 P c)[r]? = some (b, n)) : ∀ i < n, RdC S m0 P c (b + BitVec.ofNat 64 i) ∧ (r ∉ ro → WrC S m0 P c (b + BitVec.ofNat 64 i)) := by
  intro i hi
  have h10 : r < 10 := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simpa [regs0] using this
  rcases Nat.eq_zero_or_pos r with rfl | h0
  · cases h
    have := frame_rd hpre hS hi
    exact ⟨.inr (.inr (.inr (.inr (.inr this)))), fun _ => .inr this⟩
  · refine ⟨regs0_rd h0 h i hi, fun hn => ?_⟩
    have h9 : r = 9 := by
      refine Decidable.byContradiction fun h9 => hn ?_
      have hm : r ∈ ro0 := by simp only [ro0, List.mem_cons, List.not_mem_nil, or_false]; omega
      simpa using List.all_eq_true.mp hro r hm
    subst h9
    cases h
    exact .inl (inRange_self (by decide) hi)

/-- **A cut is within the claim's bytes**, if its regions past the ones that every cut has are. -/
theorem cut_in' (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) {cu : Cut2} {Pf : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own)) (hc : Std0 cu = true) (hb : Bases P c g) (hro : (ro0.all fun r => cu.ro.contains r) = true)
    (hx : ∀ r b n, 10 ≤ r → (cu.regions g)[r]? = some (b, n) → r ∈ cu.ro ∧ ∀ i < n, RdC S m0 P c (b + BitVec.ofNat 64 i)) : cu.In (RdC S m0 P c) (WrC S m0 P c) g := by
  intro r b n hr i hi
  by_cases h10 : r < 10
  · rw [show (cu.regions g)[r]? = _ from region_get hpre hA hc hb (d := st.data) h10] at hr
    exact regs0_in hpre hS hro hr i hi
  · obtain ⟨h1, h2⟩ := hx r b n (by omega) hr
    exact ⟨h2 i hi, fun hn => absurd h1 hn⟩

/-- **A cut with no other region.** -/
theorem cut_in (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) {cu : Cut2} {Pf : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own)) (hc : Std0 cu = true) (hb : Bases P c g) (hro : (ro0.all fun r => cu.ro.contains r) = true)
    (hl : cu.rs.length = 10) : cu.In (RdC S m0 P c) (WrC S m0 P c) g :=
  cut_in' hpre hS hA hc hb hro fun r b n h10 hr => by
    have := (List.getElem?_eq_some_iff.mp hr).1
    have e : (cu.regions g).length = 10 := by simp [Cut.regions, hl]
    omega

end

end ProverAsm.Whir.X64.RecDrain
