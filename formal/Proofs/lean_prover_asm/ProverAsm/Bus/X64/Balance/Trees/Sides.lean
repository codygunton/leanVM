module

public import ProverAsm.Bus.X64.Balance.Trees.Place
public import ProverAsm.Bus.X64.Balance.Runs.HeapCalls
import all ProverAsm.Bus.X64.Balance.Trees.T2Cuts
import ProverAsm.Bus.X64.Balance.Runs.TaskFacts
import ProverAsm.Heavy

/-!
# All sides of the trees (x86-64)

`sort_step`: from 3313 the ranges of a side are sorted (3278), by `ipnsort` from 21 ranges on and by the insertion sort below. `sides_run`: from the head of a side (3147) the run comes behind the last side (3359) with all three trees made, or an allocation was refused.
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Contract.Sort (ipnsortRangeLabel PairAt ElemsAt)
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

def cMany : SBool := .not (.cmp .ult .W64 (va 0) (.lit 21))

def U0 : Prop := ∃ S0 S1, run code jtT [3334] s0.i s0.S = some [⟨[(cMany, true)], S0, .call ipnsortRangeLabel 3358⟩, ⟨[(cMany, false)], S1, .at 3334⟩] ∧
  lfOk [] 0 s0 0 [(0, 0, 8)] [(.rdi, va 1), (.rsi, va 0), (.r14, .reg .r14), (.r12, .reg .r12)] [] S0 = true ∧
  lfOk [] 0 s0 8 [] [(.rdi, va 1), (.rsi, p16 (va 1)), (.rax, .bin .add .W64 (va 1) (.bin .shl .W64 (va 0) (.lit 4))), (.rcx, .lit 16), (.r14, .reg .r14), (.r12, .reg .r12)] [] S1 = true

def U1 : Prop := ∃ S0, run code jtT [3278] s1.i s1.S = some [⟨[], S0, .at 3278⟩] ∧ lfOk [] 0 s1 8 [] [(.r14, .reg .r14), (.r12, .reg .r12)] [] S0 = true

/-- **What `ipnsort` of a side's ranges gives**: it returns. A layout of an honest run has at most 201 blocks, so no side has more ranges. -/
def RangeSorts [Host] (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ xs, xs.length ≤ 201 → SortReturns ipnsortRangeLabel rt Sr PairAt 16 21 (fun _ _ ↦ True) (List.Pairwise fun x y ↦ x.1 ≤ y.1) xs

end

public section

theorem u0_ok : U0 := ⟨_, _, z0, by decide +kernel, by decide +kernel⟩
theorem u1_ok : U1 := ⟨_, z1, by decide +kernel⟩

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' σ'' : RtState} {lines : Nat → BitVec 64 × Nat} {O : Nat → BitVec 64 × Nat} {s0 st : MachineState} {k l j i q : Nat} {b : BitVec 64 × Nat}
  {rs rs' ys zs : List (Nat × Nat)} {w : Nat × Nat} {m m' : MachineData}

/-- **Other ranges in the same buffer**, across a step that leaves all but the buffer. -/
theorem Rng.swap (hE : AtEntry c) (h : Rng c F B V G ts s sp lines O l rs b m) (hl : l < 3) (hb : Body c σ'' lines (ownT c F B V G ts s O l ++ vb 16 b) 0 m') {L : List (Nat × Nat)} (hst : Stay c L (psRegion c :: ownT c F B V G ts s O l) m m')
    (hL : (L.all fun r ↦ Nat.ble r.2 r.1) = true) (hlen : rs'.length = rs.length) (hrs : RangesAt m'.dmem b.1 rs') : Rng c F B V G ts s sp lines O l rs' b m' ∧ ∀ {o v}, FW c m o v → o + 8 ≤ 2528 → FW c m' o v := by
  have h0 : Stay c [] (psRegion c :: ownT c F B V G ts s O l) m m' := ⟨hst.fr.mono (List.all_eq_true.mpr fun r hr ↦ Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp hL r hr))), hst.own⟩
  have fw : ∀ {o v}, FW c m o v → o + 8 ≤ 2528 → FW c m' o v := fun h ho ↦ h0.fw h rfl ho
  obtain ⟨⟨σ1, h1⟩, h2, h3, h4, -, h6, h7, h8, h9⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, -⟩ := h6
  exact ⟨⟨⟨σ'', h1.step hE (by omega) hb ⟨h0.fr.mono rfl, h0.own⟩⟩, h2, h3, by rw [hlen]; exact h4, hrs, ⟨fw w1 (by omega), fw w2 (by omega), fw w3 (by omega), fw w4 (by omega), fw w5 (by omega), fw w6 (by omega), fw w7 (by omega), fw w8 (by omega), fw w9 (by omega),
    fw w10 (by omega), trivial⟩, fw h7 (by omega), fw h8 (by omega), by rw [hlen]; exact fw h9 (by omega)⟩, fw⟩

/-- **The ranges of a side are sorted.** -/
theorem sort_step {Sr : Nat} (hp : Placed code k) (hE : AtEntry c) (hSr : Sr + 2464 ≤ c.S) (hsort : RangeSorts c.rt Sr) (h : AtSort k c F B V G ts s sp lines O l b st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtSorted k c F B V G ts s sp lines O l b st' ∧ Reaches s0 st') st := by
  obtain ⟨hR, h2, hpc, r1, r2, w16⟩ := h
  have hS : 2464 ≤ c.S := by omega
  obtain ⟨σ', h⟩ := hR.tr
  have bd := h.body
  obtain ⟨S0, S1, hw, n1, n2⟩ := u0_ok
  obtain ⟨A, hA⟩ : ∃ A, acc c.a s l (lbsOf c.a s).length = A := ⟨_, rfl⟩
  have hA201 : A.length ≤ 201 := hA ▸ acc_len.trans (lbs_length hE.call.inputs.bounded)
  rw [hA] at hR h2
  have hlen := hR.len.2
  have hwr := hR.wrap
  let vs : List (BitVec 64) := [N A.length, b.1]
  have tst : ∀ {r}, (!CmpOp.ult.apply .W64 (N A.length) (BitVec.ofNat 64 21)) = r → r = !decide (A.length < 21) := fun {r} h ↦ by
    rw [← h, ult_dec (x := N A.length) (y := BitVec.ofNat 64 21) rfl, ofNat_nat (by omega)]; rfl
  have e0 : off b.1 (16 * 0) = b.1 := BitVec.add_zero b.1
  refine tm_walk hE bd hS hp [] [] vs hw hpc rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨rfl, trivial, trivial⟩ ⟨fun st1 hl1 hr1 hk1 ↦ ?_, fun st1 hl1 hr1 hk1 ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨rfl, fw_in hR.wLen (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in w16 rfl⟩
  · -- 21 ranges or more
    obtain ⟨K, ⟨g1, g2, g3, g4, -⟩, -⟩ := lf_out (rw := []) (rr := []) (vs := vs) hl1 hk1 n1
    have h21 : ¬ A.length < 21 := by simpa using (tst hl1.2.1.1).symm
    have hst : Stay c [(0, 0)] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE bd (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have hrs1 : RangesAt st1.data.dmem b.1 A := rangesAt_keep hR.ranges (hst.held (.inr ⟨_, List.mem_cons_of_mem _ hR.own, rfl, Nat.mul_le_mul_left _ hlen⟩))
    have hnd := own_nodup bd.call
    have hnb : ∀ y ∈ ownT c F B V G ts s O l, y ≠ (b.1, 16 * b.2) := fun y hy e ↦ (List.nodup_append.mp hnd).2.2 y hy _ hR.held e
    refine Body.sorts (b := (b.1, 16 * b.2)) (hsort A hA201) trivial hE K.body hSr hl1.2.2.1 hR.own g1 ((congrArg BitVec.toNat g2).trans (ofNat_nat (by omega))) (fun i hi ↦ ⟨(hrs1.2 i hi).1, by rw [off_off]; exact (hrs1.2 i hi).2⟩) (by omega) (by omega)
      (show 16 * A.length ≤ 16 * b.2 by omega) (hr.trans hr1) fun σ2 st2 ys p2 b2 t2 v2 e2 q1 q2 hr2 ↦ ?_
    have t2' := t2 (ownT c F B V G ts s O l) fun y hy ↦ ⟨List.mem_append_left _ hy, hnb y hy⟩
    have hst2 : Stay c [(0, 0)] (psRegion c :: ownT c F B V G ts s O l) st.data st2.data :=
      ⟨(hst.fr.trans t2'.fr).mono rfl, (hst.own.sub fun _ hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)).trans t2'.own⟩
    have hrs2 : RangesAt st2.data.dmem b.1 ys := ⟨show b.1.toNat + 16 * ys.length ≤ 2 ^ 64 by rw [q1.length_eq]; omega, fun i hi ↦ ⟨(e2 i hi).1, by have := (e2 i hi).2; rwa [off_off] at this⟩⟩
    obtain ⟨hR2, fw2⟩ := hR.swap hE hl b2 hst2 rfl q1.length_eq hrs2
    obtain ⟨S2, hw2, n3⟩ := u1_ok
    refine tm_walk hE b2 hS hp [] [] [] hw2 (p2.trans hl1.2.2.2) rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial⟩ ⟨fun st3 hl3 hr3 hk3 ↦ .done _ ⟨?_, hr2.trans hr3⟩, trivial⟩
    obtain ⟨K3, ⟨f1, f2, -⟩, -⟩ := lf_out (rw := []) (rr := []) (vs := []) hl3 hk3 n3
    have hst3 : Stay c [] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st2.data st3.data := K3.stay0 hE b2 (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have eo : ys = onesM c.a s l := ones_sorted (by rw [hA]; exact q1) q2
    exact ⟨eo ▸ hR2.keep hE hl K3.body hst3 rfl rfl, hl3.2.2, f1.trans ((v2 _ rfl).trans (g3.trans r1)), f2.trans ((v2 _ rfl).trans (g4.trans r2)), hst3.fw (fw2 w16 (by omega)) rfl (by omega)⟩
  · -- fewer
    obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, -⟩, -⟩ := lf_out (rw := []) (rr := []) (vs := vs) hl1 hk1 n2
    have hst : Stay c [] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE bd (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    refine ins_run hp hE hS hl _ 1 A st1 (Nat.le_refl _) ⟨hR.keep hE hl K.body hst rfl rfl, by rw [hA], fun a b' g1 g2 ↦ absurd g1 (by omega), ⟨Nat.le_refl _, by omega⟩, hl1.2.2, g1.trans e0.symm, g2.trans (add_off b.1 16), ?_, g4, g5.trans r1, g6.trans r2, hst.fw w16 rfl (by omega)⟩ (hr.trans hr1)
    exact g3.trans ((congrArg (BinOp.apply .add .W64 b.1) (shl4_N A.length)).trans (add_off _ _))

/-- **Behind the last side**: the three trees are made. -/
@[expose] def AtTrees (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  (∃ σ', Tr c F B V G ts s sp O 3 [] σ' lines st.data) ∧ st.pc = Host.addrOf (k + 3359)

section
variable {Sr kr kg : Nat} (hp : Placed code k) (hE : AtEntry c) (hSr : Sr + 2592 ≤ c.S) (hj' : ∃ calls, leafJobAllocs calls) (hpr : Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr) (hpg : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kg)
  (hmal : MallocSpec c.rt Sr) (hre : ReallocSpec c.rt Sr) (hsort : RangeSorts c.rt Sr)
include hp hE hSr hj' hpr hpg hmal hre hsort

/-- **All sides.** -/
theorem sides_run : ∀ (d l : Nat) (O : Nat → BitVec 64 × Nat) (st : MachineState), 3 - l ≤ d → AtHd k c F B V G ts s sp lines O l st → Reaches s0 st →
    Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ ∃ O', AtTrees k c F B V G ts s sp lines O' st' ∧ Reaches s0 st') st := by
  intro d
  induction d with
  | zero => exact fun l O st hd h hr ↦ h.2.elim (fun h ↦ absurd h.1 (by omega)) fun ⟨e, hpc⟩ ↦ .done _ (.inr ⟨O, ⟨e ▸ h.1, hpc⟩, hr⟩)
  | succ d ih =>
    intro l O st hd h hr
    rcases h.2 with ⟨hl, -⟩ | ⟨e, hpc⟩
    swap
    · exact .done _ (.inr ⟨O, ⟨e ▸ h.1, hpc⟩, hr⟩)
    have fin : ∀ b st, AtEnd k c F B V G ts s sp lines O l b st → Reaches s0 st → Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ ∃ O', AtTrees k c F B V G ts s sp lines O' st' ∧ Reaches s0 st') st := fun b st h hr ↦
      (tree_step hp hE (by omega) h hl hr).bind fun st' ⟨h, hr⟩ ↦ ih (l + 1) _ st' (by omega) h hr
    have srt : ∀ b st, AtSorted k c F B V G ts s sp lines O l b st → Reaches s0 st → Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ ∃ O', AtTrees k c F B V G ts s sp lines O' st' ∧ Reaches s0 st') st := fun b st h hr ↦
      (sorted_step hp hE (by omega) h hl hr).bind fun st' ⟨h, hr⟩ ↦ fin b st' h hr
    refine (side_scan hp hE hSr hj' hpr hpg hmal hre hl h hr).bind fun st1 h ↦ ?_
    rcases h with h | ⟨⟨b, h | h⟩, hr⟩
    · exact .done _ (.inl h)
    · exact fin b st1 h hr
    refine (found_step hp hE (by omega) h hl hr).bind fun st2 ⟨h, hr⟩ ↦ h.elim (fun h ↦ ?_) fun h ↦ srt b st2 h hr
    exact (sort_step hp hE (by omega) hsort h hl hr).bind fun st3 ⟨h, hr⟩ ↦ srt b st3 h hr

end

end

#guard_axioms sort_step
#guard_axioms sides_run

end

end ProverAsm.Bus.X64.Balance.Trees
