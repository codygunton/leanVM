module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Three
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Walks
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A table's input in the array

`EntryAt`: entry `t` of the array of inputs. `store`: the nine words of the sum, the columns' slice and number and the height go to entry `t`, and the loop goes on, or ends after the sixth table.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit
open ProverAsm.Model.Bus.Balance (BusForm)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4000

@[expose] public section

/-- **The twelve words of entry `t`** of the array at `arr`, for the form `f` with its buffers at `cp` and `pp`. -/
structure EntryAt (d : DataMem) (arr : BitVec 64) (L : LoopIn) (t cap : Nat) (cp pp : BitVec 64) (f : BusForm) : Prop where
  words : ∀ i < 9, WordAt d (arr + BitVec.ofNat 64 (96 * t + 8 * i)) 8 ((formWords (L.wid t) cp cap pp f.prods.length f.constant).getD i 0).toNat
  slice : WordAt d (arr + BitVec.ofNat 64 (96 * t + 72)) 8 (L.slices + BitVec.ofNat 64 (16 * L.sta t)).toNat
  wid : WordAt d (arr + BitVec.ofNat 64 (96 * t + 80)) 8 (BitVec.ofNat 64 (L.wid t)).toNat
  tau : WordAt d (arr + BitVec.ofNat 64 (96 * t + 88)) 8 (BitVec.ofNat 64 (L.tau t)).toNat

end

public section

theorem rws_out {m0 : MachineData} {d : DataMem} {E : Env} [Kraken.Labels] : ∀ {n o g : Nat}, AllOf (fun w ↦ WordAt d (place m0 E w) 8 (w.v.eval E).toNat) (rws 1 o g n) → ∀ i < n, WordAt d (E.base 1 + BitVec.ofNat 64 (o + 8 * i)) 8 (E.vars (g + i)).toNat
  | 0, _, _, _ => fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | n + 1, o, g, h => fun i hi ↦ by
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero => exact h1
    | succ i =>
      have := rws_out h2 i (Nat.lt_of_succ_lt_succ hi)
      rwa [show o + 8 + 8 * i = o + 8 * (i + 1) by omega, show g + 1 + i = g + (i + 1) by omega] at this

theorem shl4_nat (x : Nat) : BinOp.shl.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x) := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.ofNat 64 x) <<< 4) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own base : List (BitVec 64 × Nat)} {k t : Nat} {s0 st : MachineState} {R : MachineState → Prop} {L : LoopIn}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **The input of table `t` is stored.** -/
theorem store (hpl : Placed peCode k) (ht : t < 6) (hpc : st.pc = Host.addrOf (k + 4908)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (hs : Reaches s0 st) (Z : Src m0 base L st.data.dmem)
    {arr : BitVec 64} (ha : (arr, 576) ∈ own) (w80 : WordAt st.data.dmem (fr m0 80) 8 arr.toNat) (r1 : reg st.data .r13 = fr m0 1344) (r4 : reg st.data .r15 = BitVec.ofNat 64 t) (r6 : reg st.data .rbp = BitVec.ofNat 64 (L.sta t))
    {cap : Nat} {cp pp : BitVec 64} {f : BusForm} (F : FrWords m0 st.data.dmem 320 (formWords (L.wid t) cp cap pp f.prods.length f.constant))
    (w1 : WordAt st.data.dmem (fr m0 104) 8 (BitVec.ofNat 64 (L.tau t)).toNat) (w2 : WordAt st.data.dmem (fr m0 160) 8 (BitVec.ofNat 64 (L.wid t)).toNat)
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + if t = 5 then 5274 else 4935) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → (t = 5 → reg st'.data .r14 = arr) → (t ≠ 5 → reg st'.data .r15 = BitVec.ofNat 64 (t + 1)) →
      reg st'.data .rbx = L.spans → reg st'.data .rdi = L.pow → reg st'.data .r13 = fr m0 1344 → reg st'.data .r12 = fr m0 848 → EntryAt st'.data.dmem arr L t cap cp pp f → FrSame m0 loopW st.data.dmem st'.data.dmem →
      (∀ b ∈ own, b ≠ (arr, 576) → ∀ q, InRange b.1 b.2 q → st'.data.dmem.get? q = st.data.dmem.get? q) → (∀ i < 576, i < 96 * t ∨ 96 * t + 96 ≤ i → st'.data.dmem.get? (arr + BitVec.ofNat 64 i) = st.data.dmem.get? (arr + BitVec.ofNat 64 i)) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have spl : ∀ t < 6, ((limOk 576 (eStore t) = true ∧ ((cStore t).words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true) ∧ ((eStore t).all fun e ↦ e.words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true) := by decide
  obtain ⟨-, wa, -, -, -, -⟩ := own_live h ha
  have wa' : arr.toNat + 576 ≤ 2 ^ 64 := wa
  refine go H hpl h (okStore t ht) [arr, BitVec.ofNat 64 (L.sta t), fr m0 1344, L.slices, BitVec.ofNat 64 (L.wid t), BitVec.ofNat 64 (L.tau t), L.spans, L.pow, 0, 0, 0, 0,
      BitVec.ofNat 64 (L.wid t), cp, BitVec.ofNat 64 (L.wid t), BitVec.ofNat 64 cap, pp, BitVec.ofNat 64 f.prods.length, lim f.constant 0, lim f.constant 1, lim f.constant 2] 576 (spl t ht).1.1 rfl hpc
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_seen H h ha) (List.pairwise_singleton _ _) (.inr ⟨_, rfl, le_rfl, fun q hq ↦ ⟨_, ha, hq⟩⟩) hs ⟨r4, r6, r1, trivial⟩
    (allOf_append (fws_in F fun i hi ↦ ?_) ⟨Z.slices, ptr_word (o := 0) (by rfl) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact w80), w2, w1, Z.spanp, Z.pow0, trivial⟩)
    (spl t ht).1.2 trivial trivial trivial ⟨by show Stop.RetOk _ _ (.at _); trivial, trivial⟩ (spl t ht).2 ⟨fun st1 G hk ↦ ?_, trivial⟩
  · have hi : i < 9 := hi
    interval_cases i <;> rfl
  have hW := G.words
  have hreg := G.regs
  have a1 := mem_of_allOf hreg (List.mem_append_right _ (List.mem_cons_self (a := ((.rbx : Reg64), Sym.var 24))))
  have a2 := mem_of_allOf hreg (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self (a := ((.rdi : Reg64), Sym.var 25)))))
  have a3 := mem_of_allOf hreg (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self (a := ((.r13 : Reg64), Sym.var 20))))))
  have a4 := mem_of_allOf hreg (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self (a := ((.r12 : Reg64), fp 848)))))))
  have hoff : ∀ q, ¬ scratchRet m0 S q → ¬ (arr.toNat + 96 * t ≤ q.toNat ∧ q.toNat < arr.toNat + (96 * t + 96)) → st1.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ G.off q h1 fun p hp hp1 b n hb ↦ by
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact absurd hp1 (by decide)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact h2
  have hw12 := mem_of_allOf hW (List.mem_append_right _ List.mem_cons_self)
  have hw13 := mem_of_allOf hW (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hw14 := mem_of_allOf hW (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine cont st1 G.pc hk (fun e ↦ ?_) (fun e ↦ ?_) a1 a2 a3 (a4.trans (fp_eval H rfl 848)) ⟨fun i hi ↦ ?_, ?_, hw13, hw14⟩ (G.frame.mono rfl) (fun b hb hne q hq ↦ hoff q (h.own_stk H hb hq) fun hx ↦ hne (own_eq h hb ha hq ((inRange_iff wa).mpr (by simp only; omega))))
    (fun i hi hx ↦ ?_) G.reach
  · have hm : ((.r14 : Reg64), Sym.ptr 1 0) ∈ if t = 5 then [((.r14 : Reg64), Sym.ptr 1 0)] else [(.r15, .lit (t + 1))] := by rw [ite_eq_left e]; exact List.mem_cons_self
    exact (mem_of_allOf hreg (List.mem_append_left _ hm)).trans (BitVec.add_zero _)
  · have hm : ((.r15 : Reg64), Sym.lit (t + 1)) ∈ if t = 5 then [((.r14 : Reg64), Sym.ptr 1 0)] else [(.r15, .lit (t + 1))] := by rw [ite_eq_right e]; exact List.mem_cons_self
    exact mem_of_allOf hreg (List.mem_append_left _ hm)
  · have := rws_out (n := 9) (allOf_of_forall fun w hw ↦ mem_of_allOf hW (List.mem_append_left _ hw)) i hi
    interval_cases i <;> exact this
  · refine Eq.mp (congrArg (fun v : BitVec 64 ↦ WordAt st1.data.dmem (arr + BitVec.ofNat 64 (96 * t + 72)) 8 v.toNat) ?_) hw12
    refine (bv_add64 _ _).trans ?_
    exact congrArg (L.slices + ·) (shl4_nat (L.sta t))
  · have e : (arr + BitVec.ofNat 64 i).toNat = arr.toNat + i := toNat_add_ofNat _ _ (by omega)
    refine hoff _ (h.own_stk H ha (inRange_lt' hi)) ?_
    rw [e]
    omega

end

#guard_axioms store

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
