module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.AccStart
import ProverAsm.Heavy

/-!
# `open`'s loop over the slots: each vector is added to the accumulator, and freed (x86-64)

- `SumAt.turn`: one slot; `sum_slots`: the loop, from directive 2333 to 2395.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.KeccakGkr.Stage (StepState)
open ProverX64V3Clmul.Mle.MleEval (bytesVal)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums (workerId)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (TaskEnv JobIn slotOf lits rodMasks)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.SlotSlices (sliceCalls slotK slotW SlotVec valE accOf slots_total)

set_option Elab.async false

@[expose] public section

/-- The loop's head, with the registers of its bounds. -/
structure SumLp [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP ptP : BitVec 64) (Q : TabPtrs) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (sl acc : BitVec 64) (v : Nat → Option (BitVec 64)) (a : Nat → Nat → UInt8) (w : Nat) (d0 : DataMem)
    (s st : MachineState) : Prop where
  sum : SumAt k c lines inP ptP Q sp pf pv sl acc v a w 2333 d0 st
  r12 : reg st.data .r12 = slotOf sl w
  rbx : reg st.data .rbx = sl + BitVec.ofNat 64 (128 * c.X.T)
  r14 : reg st.data .r14 = acc + BitVec.ofNat 64 196608
  re : Reaches s st

abbrev lpKn : List (Reg64 × Sym) := [(.rsp, .ptr 0 16), (.r12, .var 1)]
/-- At a slot without a vector; at one with a vector at `.var 4`. -/
def lpN : SState := withB [] (withV [] (vS [24] [1] lpKn [⟨1, 0, 8, .lit 18446744073709551615⟩] [] [(.var 1, 1, 0)]))
def lpS : SState := withB [] (withV [] (vS [24] [1] lpKn [fwV 32 2, ⟨1, 0, 8, .lit 64⟩, ⟨1, 8, 8, .var 4⟩, ⟨1, 16, 8, .lit 64⟩] [] [(.var 1, 1, 0)]))
/-- After a slot: the next one, or the end. -/
def lpF : SState := withB [] (withV [] (vS [] [] lpKn []))
abbrev lpC : SBool := .cmp .eq .W64 (.bin .sub .W64 (.var 1) (.lit 18446744073709551488)) (.reg .rbx)
def toSlotEnd (i : Nat) (b : Bool) : To := { stop := .at i, regs := (.r12, .bin .sub .W64 (.var 1) (.lit 18446744073709551488)) :: same [.rbx, .rbp, .r14], conds := [(lpC, b)] }
def toLpS : To := { stop := .at 2362, regs := [(.rax, .lit 64), (.rdi, .var 4), (.rsi, .var 4), (.rdx, .var 2), (.r10, .lit 0), (.r15, .lit 0), (.rcx, .bin .add .W64 (.var 4) (.lit 196608)), (.r12, .var 1)] ++ same [.rbx, .rbp, .r14] }
def lpG : SState := withB [] (withV [] (libS "free" [] [(.rax, .lit 64)]))
def toLpG : To := { stop := .call "free" 2394, rsp := 8, regs := same [.rdi, .rbx, .rbp, .r12, .r14] }

end

public section

theorem oklpN : walkOk [2333, 2395] 2333 lpN [] [toSlotEnd 2333 false, toSlotEnd 2395 true] = true := by decide +kernel
theorem oklpF : walkOk [2333, 2395] 2394 lpF [] [toSlotEnd 2333 false, toSlotEnd 2395 true] = true := by decide +kernel
theorem oklpS : walkOk [2362] 2333 lpS [] [toLpS] = true := by decide +kernel
theorem oklpG : walkOk [] 2389 lpG [] [toLpG] = true := by decide +kernel

/-- The slot after slot `w`. -/
theorem slotOf_next (sl : BitVec 64) (w : Nat) : BinOp.apply .sub .W64 (slotOf sl w) (BitVec.ofNat 64 18446744073709551488) = slotOf sl (w + 1) := by
  have e : BinOp.apply .sub .W64 (slotOf sl w) (BitVec.ofNat 64 18446744073709551488) = slotOf sl w - BitVec.ofNat 64 18446744073709551488 := by simp [BinOp.apply, low_W64, ext_W64]
  rw [e]
  show sl + BitVec.ofNat 64 (128 * w) - _ = sl + BitVec.ofNat 64 (128 * w + 128)
  rw [BitVec.ofNat_add]
  bv_omega

section
variable [Host] {k S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st s1 : MachineState} {inP ptP sl acc : BitVec 64} {Q : TabPtrs} {v : Nat → Option (BitVec 64)} {a : Nat → Nat → UInt8} {w : Nat}
  {d0 : DataMem} {R : MachineState → Prop}

/-- **One slot**, and then the next slot or the end. -/
theorem SumLp.turn (hp : Placed openCode k) (he : OEntry c) (L : Lib c S) (hT : 128 * c.X.T < 2 ^ 63) (hw : w < c.X.T) (H : SumLp k c lines inP ptP Q sp pf pv sl acc v a w d0 s st)
    (next : ∀ s1, w + 1 < c.X.T → SumLp k c lines inP ptP Q sp pf pv sl acc v a (w + 1) d0 s s1 → Eventually (step1 Host.exe) R s1)
    (last : ∀ s1, w + 1 = c.X.T → SumAt k c lines inP ptP Q sp pf pv sl acc v a (w + 1) 2395 d0 s1 → Reaches s s1 → Eventually (step1 Host.exe) R s1) : Eventually (step1 Host.exe) R st := by
  obtain ⟨σ, A0⟩ := H.sum.at_
  have hn : c.X.T - w = (c.X.T - (w + 1)) + 1 := by omega
  rw [hn] at A0
  -- What follows a slot.
  have fin : ∀ {i : Nat} {b : Bool} {s1 : MachineState} {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} {ro : List Nat} {s2 : MachineState} {σ2 : RtState}, (i = 2333 ∧ b = false ∨ i = 2395 ∧ b = true) → vs 1 = slotOf sl w →
      AtL k c lines ((acc, 196608) :: vecsB v (w + 1) (c.X.T - (w + 1)) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) sp pf pv σ2 i s2 →
      Went k c lines ((acc, 196608) :: vecsB v (w + 1) (c.X.T - (w + 1)) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) sp pf pv σ2 (VEnv s1.data c.dc rs ro vs ret) (toSlotEnd i b) s1 s2 →
      reg s1.data .rbx = sl + BitVec.ofNat 64 (128 * c.X.T) → reg s1.data .rbp = 64#64 → reg s1.data .r14 = acc + BitVec.ofNat 64 196608 → Reaches s s1 →
      Stay c (vecsB v (w + 1) (c.X.T - (w + 1)) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) [(0, 16)] st.data.dmem s2.data.dmem → (∀ i < 196608, s2.data.dmem.get? (acc + BitVec.ofNat 64 i) = some (accF a (w + 1) i)) →
      Eventually (step1 Host.exe) R s2 := fun {i b s1 rs vs ret ro s2 σ2} hib hv A W e1 e2 e3 hre Y hb ↦ by
    have g1 : reg s2.data .r12 = slotOf sl (w + 1) := by
      refine (W.regs (.r12, .bin .sub .W64 (.var 1) (.lit 18446744073709551488)) (by simp [toSlotEnd])).trans ?_
      show BinOp.apply .sub .W64 (vs 1) _ = _
      rw [hv]; exact slotOf_next sl w
    have g2 : reg s2.data .rbx = sl + BitVec.ofNat 64 (128 * c.X.T) := W.sam e1 (by simp [toSlotEnd, same])
    have sum : SumAt k c lines inP ptP Q sp pf pv sl acc v a (w + 1) i d0 s2 :=
      { at_ := ⟨σ2, A⟩
        rbp := W.sam e2 (by simp [toSlotEnd, same])
        words := ⟨Y.fw (by decide) H.sum.words.1, Y.fw (by decide) H.sum.words.2.1, Y.fw (by decide) H.sum.words.2.2.1, Y.fw (by decide) H.sum.words.2.2.2⟩
        slots := fun u h1 h2 ↦ (H.sum.slots u (by omega) h2).keep h2 (fun q hq ↦ Y.bl (sl, 128 * c.X.T) (List.mem_append_right _ (List.mem_cons_self ..)) q hq) fun p hp q hq ↦ Y.bl (p, 196608) (List.mem_append_left _ (vec_mem hp _ _ h1 (by omega))) q hq
        bytes := hb
        stay := H.sum.stay.trans (Y.fit (fun _ h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)) (by decide)) }
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (vs 1) (BitVec.ofNat 64 18446744073709551488)) (reg s1.data .rbx) = b := W.conds (lpC, b) (by simp [toSlotEnd])
    rw [hv, slotOf_next, e1] at hc
    rcases hib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hne : w + 1 ≠ c.X.T := fun e ↦ by
        rw [show slotOf sl (w + 1) = sl + BitVec.ofNat 64 (128 * c.X.T) by rw [← e]; rfl, ceq_self] at hc
        cases hc
      exact next s2 (by omega) ⟨sum, g1, g2, W.sam e3 (by simp [toSlotEnd, same]), hre.trans W.reach⟩
    · refine last s2 (Classical.byContradiction fun hne ↦ ?_) sum (hre.trans W.reach)
      rw [ceq (show slotOf sl (w + 1) ≠ _ from off_ne sl (by omega) (by omega) (by omega))] at hc
      cases hc
  have hslr : Reg1 c.dc st.data (slotOf sl w, 24) := (A0.run.block_reg he (b := (sl, 128 * c.X.T)) (List.mem_append_right _ (List.mem_cons_self ..))).sub (o := 128 * w) (by decide) (by show 128 * w + 24 ≤ 128 * c.X.T; omega)
  have al : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (VEnv st.data c.dc [(slotOf sl w, 24)] [1] (vals [0#64, slotOf sl w, acc, 0#64, 0#64]) 0) = (VEnv st.data c.dc [(slotOf sl w, 24)] [1] (vals [0#64, slotOf sl w, acc, 0#64, 0#64]) 0).base p.2.1 + BitVec.ofInt 64 p.2.2) [(.var 1, 1, 0)] :=
    ⟨(BitVec.add_zero _).symm, trivial⟩
  rcases H.sum.slots w (Nat.le_refl _) hw with ⟨h1, h2, h3⟩ | ⟨p, h1, h2⟩
  · -- No vector.
    have eb : vecsB v w (c.X.T - (w + 1) + 1) = vecsB v (w + 1) (c.X.T - (w + 1)) := by rw [vecsB, h1]; rfl
    rw [eb] at A0
    have go : ∀ {i : Nat} {b : Bool} (s2 : MachineState), (i = 2333 ∧ b = false ∨ i = 2395 ∧ b = true) → Went k c lines _ sp pf pv σ (VEnv st.data c.dc [(slotOf sl w, 24)] [1] (vals [0#64, slotOf sl w, acc, 0#64, 0#64]) 0) (toSlotEnd i b) st s2 → Eventually (step1 Host.exe) R s2 := fun s2 hib W ↦ by
      have B := W.blocks he A0.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
      refine fin hib rfl (W.at he A0 (ours0 rfl) (.inl rfl) rfl) W H.rbx H.sum.rbp H.r14 H.re ⟨fun j hj ho ↦ W.lst.frame j hj ho, B.sub fun _ h ↦ List.mem_cons_of_mem _ h⟩ fun i hi ↦ ?_
      rw [B _ (List.mem_cons_self ..) _ (inRange_of_lt _ hi), H.sum.bytes i hi]
      show some (accF a w i) = some (accF a w i ^^^ a w i)
      rw [h3]; simp
    exact A0.goB hp he [(slotOf sl w, 24)] [1] (vals [0#64, slotOf sl w, acc, 0#64, 0#64]) 0 (known := [(.r12, .var 1)]) (dead := []) (walkOk.ex oklpN) ⟨rfl, trivial⟩ ⟨hslr, trivial⟩ (ap_ro (by simp)) ⟨H.r12, trivial⟩ ⟨h2, trivial⟩ trivial al trivial trivial
      ⟨trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s2 W _ ↦ go s2 (.inl ⟨rfl, rfl⟩) W, fun s2 W _ ↦ go s2 (.inr ⟨rfl, rfl⟩) W, trivial⟩
  · -- A vector at `p`.
    have eb : vecsB v w (c.X.T - (w + 1) + 1) = (p, 196608) :: vecsB v (w + 1) (c.X.T - (w + 1)) := by rw [vecsB, h1]; rfl
    rw [eb] at A0
    have A0 : AtL k c lines ((acc, 196608) :: (p, 196608) :: (vecsB v (w + 1) (c.X.T - (w + 1)) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q)) sp pf pv σ 2333 st := A0
    have mA : (acc, 196608) ∈ (acc, 196608) :: (p, 196608) :: (vecsB v (w + 1) (c.X.T - (w + 1)) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) := List.mem_cons_self ..
    have mP : (p, 196608) ∈ (acc, 196608) :: (p, 196608) :: (vecsB v (w + 1) (c.X.T - (w + 1)) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) := List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have mR : ∀ b ∈ vecsB v (w + 1) (c.X.T - (w + 1)) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q, b ∈ (acc, 196608) :: (p, 196608) :: (vecsB v (w + 1) (c.X.T - (w + 1)) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    have hap := (List.pairwise_cons.mp A0.run.blApart).1
    refine A0.goB hp he [(slotOf sl w, 24)] [1] (vals [0#64, slotOf sl w, acc, 0#64, p]) 0 (known := [(.r12, .var 1)]) (dead := []) (walkOk.ex oklpS) ⟨rfl, trivial⟩ ⟨hslr, trivial⟩ (ap_ro (by simp)) ⟨H.r12, trivial⟩ ⟨H.sum.words.2.1.at, h2.cap, h2.ptr, h2.len, trivial⟩ trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial ⟨trivial, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s1 W1 _ ↦ ?_, trivial⟩
    have A1 : AtL k c lines ((acc, 196608) :: (p, 196608) :: (vecsB v (w + 1) (c.X.T - (w + 1)) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q)) sp pf pv σ 2362 s1 := W1.at he A0 (ours0 rfl) (.inl rfl) rfl
    have B1 := W1.blocks he A0.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
    have g1 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toLpS.regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
    have hne : acc ≠ p := fun e ↦ apart_ne (hap (p, 196608) (List.mem_cons_self ..)) (show 0 < 196608 by decide) (by rw [e])
    refine xor_vec hp he mA mP hne A1 (b := accF a w) (a := a w) (g1 (v := .var 2) (by simp [toLpS, same])) (g1 (v := .var 4) (by simp [toLpS, same])) (g1 (v := .lit 0) (by simp [toLpS, same])) (g1 (v := .lit 0) (by simp [toLpS, same]))
      (W1.sam H.r14 (by simp [toLpS, same])) ((g1 (v := .bin .add .W64 (.var 4) (.lit 196608)) (by simp [toLpS, same])).trans (addW _ _))
      (fun i hi ↦ (B1 _ mA _ (inRange_of_lt _ hi)).trans (H.sum.bytes i hi)) (fun i hi ↦ (B1 _ mP _ (inRange_of_lt _ hi)).trans (h2.bytes i hi)) fun s2 A2 z2 K2 R2 ↦ ?_
    have B2 : BlSame (vecsB v (w + 1) (c.X.T - (w + 1)) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) s1.data.dmem s2.data.dmem := K2.blk he A1.run mR fun b hb q hq ↦
      ⟨id, fun h ↦ ProverX64V3Clmul.Runtime.not_inRange_of_apart (hap b (List.mem_cons_of_mem _ hb)) (A1.run.block_reg he mA).2.2.1 (A1.run.block_reg he (mR b hb)).2.2.1 hq h⟩
    have g := A2.got he (f := "free") (by decide)
    refine A2.goB hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 2394)).toBitVec (known := [(.rax, .lit 64)]) (dead := []) (walkOk.ex oklpG) ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) ⟨(K2.regs .rax (by simp)).trans (g1 (v := .lit 64) (by simp [toLpS, same])), trivial⟩
      ⟨g.2, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s3 W3 _ ↦ ?_, trivial⟩
    have C3 := W3.call he A2 (ours0 rfl) (l := "free") (j := 2394) rfl rfl
    have B3 := W3.blocks he A2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
    have t3 : ∀ {r : Reg64} {x : BitVec 64}, r ∈ xvKept → (r, Sym.reg r) ∈ toLpG.regs → reg s1.data r = x → reg s3.data r = x := fun h1 h2 h ↦ W3.sam ((K2.regs _ h1).trans h) h2
    refine AtCall.freeTo (l1 := [(acc, 196608)]) (l2 := vecsB v (w + 1) (c.X.T - (w + 1)) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) (b := (p, 196608)) L he (((H.re.trans W1.reach).trans R2).trans W3.reach) C3 (t3 (by simp) (by simp [toLpG, same]) (g1 (v := .var 4) (by simp [toLpS, same]))) fun s4 σ4 A4 r4 Y4 R4 ↦ ?_
    have t4 : ∀ {r : Reg64} {x : BitVec 64}, calleeSaved r = true → r ∈ xvKept → (r, Sym.reg r) ∈ toLpG.regs → reg s1.data r = x → reg s4.data r = x := fun h0 h1 h2 h ↦ (r4 _ h0).trans (t3 h1 h2 h)
    have e12 : reg s4.data .r12 = slotOf sl w := t4 rfl (by simp) (by simp [toLpG, same]) (g1 (v := .var 1) (by simp [toLpS, same]))
    have Y04 : Stay c (vecsB v (w + 1) (c.X.T - (w + 1)) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) [(0, 16)] st.data.dmem s4.data.dmem :=
      (⟨fun j hj ho ↦ W1.lst.frame j hj ho, B1.sub mR⟩ : Stay c _ [(0, 16)] _ _).trans ((⟨fun j hj ho ↦ K2.lst.frame j hj ho, B2⟩ : Stay c _ [(0, 16)] _ _).trans
        ((⟨fun j hj ho ↦ W3.lst.frame j hj ho, B3.sub mR⟩ : Stay c _ [(0, 16)] _ _).trans (Y4.fit (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide))))
    have go : ∀ {i : Nat} {b : Bool} (s5 : MachineState), (i = 2333 ∧ b = false ∨ i = 2395 ∧ b = true) → Went k c lines _ sp pf pv σ4 (VEnv s4.data c.dc [] [] (vals [0#64, slotOf sl w]) 0) (toSlotEnd i b) s4 s5 → Eventually (step1 Host.exe) R s5 := fun s5 hib W ↦ by
      have B := W.blocks he A4.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
      refine fin hib rfl (W.at he A4 (ours0 rfl) (.inl rfl) rfl) W (t4 rfl (by simp) (by simp [toLpG, same]) (W1.sam H.rbx (by simp [toLpS, same]))) (t4 rfl (by simp) (by simp [toLpG, same]) (W1.sam H.sum.rbp (by simp [toLpS, same])))
        (t4 rfl (by simp) (by simp [toLpG, same]) (W1.sam H.r14 (by simp [toLpS, same]))) R4 (Y04.trans ⟨fun j hj ho ↦ W.lst.frame j hj ho, B.sub fun _ h ↦ List.mem_cons_of_mem _ h⟩) fun i hi ↦ ?_
      rw [B _ (List.mem_cons_self ..) _ (inRange_of_lt _ hi), Y4.bl _ (List.mem_cons_self ..) _ (inRange_of_lt _ hi), B3 _ mA _ (inRange_of_lt _ hi)]
      exact z2 i hi
    exact A4.goB hp he [] [] (vals [0#64, slotOf sl w]) 0 (known := [(.r12, .var 1)]) (dead := []) (walkOk.ex oklpF) trivial trivial ap_nil ⟨e12, trivial⟩ trivial trivial trivial trivial trivial
      ⟨trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s2 W _ ↦ go s2 (.inl ⟨rfl, rfl⟩) W, fun s2 W _ ↦ go s2 (.inr ⟨rfl, rfl⟩) W, trivial⟩

/-- **The loop over the slots**: the accumulator has them all. -/
theorem sum_slots (hp : Placed openCode k) (he : OEntry c) (L : Lib c S) (hT : 128 * c.X.T < 2 ^ 63) (cont : ∀ s1, SumAt k c lines inP ptP Q sp pf pv sl acc v a c.X.T 2395 d0 s1 → Reaches s s1 → Eventually (step1 Host.exe) R s1) :
    ∀ (n w : Nat) (st : MachineState), w + n + 1 = c.X.T → SumLp k c lines inP ptP Q sp pf pv sl acc v a w d0 s st → Eventually (step1 Host.exe) R st
  | 0, w, _, hw, H => H.turn hp he L hT (by omega) (fun _ h _ ↦ absurd h (by omega)) fun s1 h A re ↦ cont s1 (h ▸ A) re
  | n + 1, w, _, hw, H => H.turn hp he L hT (by omega) (fun s1 _ H1 ↦ sum_slots hp he L hT cont n (w + 1) s1 (by omega) H1) fun _ h ↦ absurd h (by omega)

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.sum_slots
