module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.AccReduce
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.Model
import ProverAsm.Heavy

/-!
# `open`'s slices, from the accumulator to their vector (x86-64)

- `SumAt.out`: the slots are freed, the slices' vector is allocated, the accumulator is reduced into it (directives 2395 to 2473);
- `slices_free`: the accumulator and the tables are freed (to directive 2497).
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
open ProverX64V3Clmul.Mle.EqEval (EAt)

set_option Elab.async false

@[expose] public section

def tlA : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16), (.rbp, .lit 64)] [fwV 408 0]))
def toTlA : To where
  stop := .call rustAllocLabel 2412
  rsp := 8
  regs := [(.rdi, .lit 98304), (.rsi, .lit 8), (.rbp, .lit 64), (.r15, .var 0)]
def tlB : SState := withB [alignFact 1 16] (withV [] (vS [16] [1] [(.rsp, .ptr 0 16), (.rbp, .lit 64)] [⟨1, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨1, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩, fwV 376 0, fwV 32 1] [] [(.label ".LCPI227_0", 1, 0)]))
def dTlB : List (SBool × Bool) := [(.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0), true)]
def toTlB : To where
  stop := .at 2432
  regs := [(.rax, .bin .add .W64 (.lit 16) (.reg .rax)), (.rbx, .var 0), (.rcx, .bin .add .W64 (.lit 32) (.var 1)), (.rdx, .lit 0), (.rsi, .bin .add .W64 (.lit 16) (.reg .rax)), (.rdi, .lit 0), (.r13, .lit 64), (.rbp, .lit 64), (.r15, .reg .r15)]
  words := [(0, 24, .reg .rax), (0, 128, .lit 4096)]
  fr := [(24, 32), (128, 136)]
  more := nrm [] rdMm

/-- What the stretch writes of the frame. -/
def tlR : List (Nat × Nat) := [(0, 16), (24, 32), (128, 136)]

/-- **The slices are in their vector** at `slP` (directive 2473); the accumulator is at `acc`. -/
structure RedDone [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP ptP : BitVec 64) (Q : TabPtrs) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (acc slP : BitVec 64) (a : Nat → UInt8) (d0 : DataMem) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k c lines ((slP, 98304) :: (acc, 196608) :: tabsBl c inP ptP Q) sp pf pv σ 2473 st
  rbx : reg st.data .rbx = c.ps
  r13 : reg st.data .r13 = 4096#64
  r15 : reg st.data .r15 = 4096#64
  acc : FW c st.data 48 64 ∧ FW c st.data 16 acc.toNat
  ptr : FW c st.data 8 slP.toNat ∧ FW c st.data 112 4096
  slices : EsF st.data.dmem slP 4096 (valE a)
  stay : Stay c (tabsBl c inP ptP Q) tlR d0 st.data.dmem

end

public section

theorem oktlF : walkOk [2401] 2395 (libS "free" [fwV 128 0, fwV 24 1]) zero0 [toFree 2401 (same [.rbp])] = true := by decide +kernel
theorem oktlA : walkOk [] 2401 tlA [] [toTlA] = true := by decide +kernel
theorem oktlN : walkOk [] 2412 (vS [] [] ((.rsp, .ptr 0 16) :: (.rax, .lit 0) :: []) []) [] [toErr 3790 8] = true := by decide +kernel
theorem oktlB : walkOk [3786, 2432] 2412 tlB dTlB [toTlB] = true := by decide +kernel
theorem call2411 : (2411, some rustAllocLabel) ∈ callsIn openCode 0 openCode.length := by decide +kernel
theorem oktl1 : walkOk [2479] 2473 (libS "free" [fwV 64 0, fwV 32 1]) zero0 [toFree 2479 (same [.rbx, .r13, .r15])] = true := by decide +kernel
theorem oktl2 : walkOk [2485] 2479 (libS "free" [fwV 416 0, fwV 424 1]) zero0 [toFree 2485 (same [.rbx, .r13, .r15])] = true := by decide +kernel
theorem oktl3 : walkOk [2491] 2485 (libS "free" [fwV 192 0, fwV 200 1]) zero0 [toFree 2491 (same [.rbx, .r13, .r15])] = true := by decide +kernel
theorem oktl4 : walkOk [2497] 2491 (libS "free" [fwV 216 0, fwV 224 1]) zero0 [toFree 2497 (same [.rbx, .r13, .r15])] = true := by decide +kernel

section
variable [Host] {k S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {inP ptP sl acc slP : BitVec 64} {Q : TabPtrs} {v : Nat → Option (BitVec 64)} {a : Nat → Nat → UInt8} {a1 : Nat → UInt8}
  {d0 : DataMem} {A R : MachineState → Prop}

/-- **A `Vec` in the middle is freed**, and how far the run is. -/
theorem AtL.freeVec (hp : Placed openCode k) (L : Lib c S) (he : OEntry c) {i n o p : Nat} {rs : List Reg64} {cuts : List Nat} (hw : walkOk cuts i (libS "free" [fwV (o + 16) 0, fwV (p + 16) 1]) zero0 [toFree n (same rs)] = true)
    {l1 l2 : List Region} {b : Region} (H : AtL k c lines (l1 ++ b :: l2) sp pf pv σ i st) (h0 : Reaches s st) {x0 : Nat} (hx : 0 < x0) (hx' : x0 < 2 ^ 64) (f0 : FW c st.data o x0) (f1 : FW c st.data p b.1.toNat) (hrs : (rs.all calleeSaved) = true)
    (cont : ∀ st' σ', AtL k c lines (l1 ++ l2) sp pf pv σ' n st' → (∀ r ∈ rs, reg st'.data r = reg st.data r) → Stay c (l1 ++ l2) [(0, 16)] st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  (eventually_reaches (free_vec hp L he (rs := rs) hw H (x0 := BitVec.ofNat 64 x0) (fun e ↦ by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx'] at this
    exact absurd this (Nat.ne_of_gt hx)) (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact f0.atv hx'
      · exact f1.at) hrs)).bind fun st' ⟨⟨σ', H', K, B⟩, hre⟩ ↦ cont st' σ' H' K.regs ⟨fun j hj ho ↦ K.lst.frame j hj ho, B⟩ (h0.trans hre)

/-- **From the last slot to the reduced slices.** -/
theorem SumAt.out {Sr : Nat} (hp : Placed openCode k) (he : OEntry c) (L : Lib c S) (hra : RustAllocSpec c.rt Sr) (hSr : Fits c Sr) (hT0 : 0 < c.X.T) (hT : 128 * c.X.T < 2 ^ 63) (h0 : Reaches s st)
    (H : SumAt k c lines inP ptP Q sp pf pv sl acc v a c.X.T 2395 d0 st) (w1 : FW c st.data 392 4096) (w2 : FW c st.data 360 c.ps.toNat)
    (cont : ∀ st' slP, RedDone k c lines inP ptP Q sp pf pv acc slP (accF a c.X.T) st.data.dmem st' → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  obtain ⟨σ, A0⟩ := H.at_
  rw [Nat.sub_self] at A0
  refine AtL.freeVec (o := 112) (p := 8) hp L he oktlF (l1 := [(acc, 196608)]) (l2 := tabsBl c inP ptP Q) (b := (sl, 128 * c.X.T)) A0 h0 hT0 (by omega) H.words.2.2.2 H.words.1 rfl fun s1 σ1 A1 r1 Y1 re1 ↦ ?_
  have A1 : AtL k c lines ((acc, 196608) :: tabsBl c inP ptP Q) sp pf pv σ1 2401 s1 := A1
  have Y1 : Stay c ((acc, 196608) :: tabsBl c inP ptP Q) [(0, 16)] st.data.dmem s1.data.dmem := Y1
  have bp1 : reg s1.data .rbp = 64#64 := (r1 _ (by simp)).trans H.rbp
  -- The allocation.
  refine A1.goB hp he [] [] (vals [4096#64]) (Host.addrOf (k + 2412)).toBitVec (known := [(.rbp, .lit 64)]) (dead := []) (walkOk.ex oktlA) trivial trivial ap_nil ⟨bp1, trivial⟩ ⟨(Y1.fw (by decide) w1).at, trivial⟩ trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩
    ⟨fun s2 W2 _ ↦ ?_, trivial⟩
  have C2 := W2.call he A1 (ours0 rfl) (l := rustAllocLabel) (j := 2411 + 1) rfl rfl
  have B2 := W2.blocks he A1.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have Y2 : Stay c ((acc, 196608) :: tabsBl c inP ptP Q) [(0, 16)] st.data.dmem s2.data.dmem := Y1.trans ⟨fun j hj ho ↦ W2.lst.frame j hj ho, B2⟩
  refine C2.rustAlloc hra hSr hp he (re1.trans W2.reach) (n := 98304) (al := 8) (by rw [W2.regs (.rdi, .lit 98304) (by simp [toTlA])]; rfl) (by rw [W2.regs (.rsi, .lit 8) (by simp [toTlA])]; rfl) ⟨3, rfl⟩ (by decide) call2411 (cuts := []) (e := 3790) (v := 8) (by decide)
    (kn := []) (fun _ _ ↦ trivial) oktlN fun s3 σ3 A3 n3 _ K3 B3 re3 ↦ ?_
  obtain ⟨slP, hsl⟩ : ∃ slP, reg s3.data .rax = slP := ⟨_, rfl⟩
  rw [hsl] at A3 n3
  have Y3 : Stay c ((acc, 196608) :: tabsBl c inP ptP Q) [(0, 16)] st.data.dmem s3.data.dmem := Y2.trans (K3.stay B3)
  have bp3 : reg s3.data .rbp = 64#64 := (K3.regs _ rfl).trans (W2.regs (.rbp, .lit 64) (by simp [toTlA]))
  have e15 : reg s3.data .r15 = 4096#64 := (K3.regs _ rfl).trans (W2.regs (.r15, .var 0) (by simp [toTlA]))
  have mA : (acc, 196608) ∈ (slP, 98304) :: (acc, 196608) :: tabsBl c inP ptP Q := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have mS : (slP, 98304) ∈ (slP, 98304) :: (acc, 196608) :: tabsBl c inP ptP Q := List.mem_cons_self ..
  have hap := (List.pairwise_cons.mp A3.run.blApart).1
  have hne : acc ≠ slP := fun e ↦ by
    have := hap (acc, 196608) (List.mem_cons_self ..)
    unfold Apart at this
    simp only [e] at this
    omega
  -- The loop's start.
  obtain ⟨t1, t2, t3, t4⟩ := A3.run.red_tab he
  refine A3.goB hp he [(addrOf ".LCPI227_0", 16)] [1] (vals [c.ps, acc]) 0 (known := [(.rbp, .lit 64)]) (walkOk.ex oktlB) ⟨rfl, trivial⟩ ⟨t1, trivial⟩ (ap_ro (by simp)) ⟨bp3, trivial⟩ ⟨t2, t3, (Y3.fw (by decide) w2).at, (Y3.fw (by decide) H.words.2.1).at, trivial⟩ trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩ ⟨?_, trivial⟩ ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s4 W4 _ ↦ ?_, trivial⟩
  · show (BinOp.apply .and .W64 (addrOf ".LCPI227_0" + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, t4]
    decide
  · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg s3.data .rax) (reg s3.data .rax)) _ ≠ true
    rw [hsl]
    exact fun e ↦ absurd ((ctz n3).symm.trans e) (by decide)
  have A4 : AtL k c lines ((slP, 98304) :: (acc, 196608) :: tabsBl c inP ptP Q) sp pf pv σ3 2432 s4 := W4.at he A3 (ours0 rfl) (.inl rfl) rfl
  have B4 := W4.blocks he A3.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have Y4 : Stay c ((acc, 196608) :: tabsBl c inP ptP Q) tlR st.data.dmem s4.data.dmem := (Y3.fit (fun _ h ↦ h) (by decide)).trans ⟨fun j hj ho ↦ W4.lst.frame j hj ho, B4.sub fun _ h ↦ List.mem_cons_of_mem _ h⟩
  have g4 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toTlB.regs → reg s4.data r = v.eval _ := fun h ↦ W4.regs _ h
  have e16 : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg s3.data .rax) = slP + BitVec.ofNat 64 16 := by rw [addW, hsl, BitVec.add_comm]
  refine red_loop hp he mA mS hne A4.run (a := accF a c.X.T) (fun i hi ↦ (Y4.bl _ (List.mem_cons_self ..) _ (inRange_of_lt _ hi)).trans (H.bytes i hi)) (fun s5 A5 b13 z5 K5 R5 ↦ ?_) 4095 0 s4 rfl
    { at_ := A4
      rdi := g4 (v := .lit 0) (by simp [toTlB])
      rcx := (g4 (r := .rcx) (v := .bin .add .W64 (.lit 32) (.var 1)) (by simp [toTlB])).trans ((addW _ _).trans (BitVec.add_comm _ _))
      rdx := g4 (v := .lit 0) (by simp [toTlB])
      rsi := (g4 (r := .rsi) (v := .bin .add .W64 (.lit 16) (.reg .rax)) (by simp [toTlB])).trans e16
      r13 := g4 (v := .lit 64) (by simp [toTlB])
      rax := (g4 (r := .rax) (v := .bin .add .W64 (.lit 16) (.reg .rax)) (by simp [toTlB])).trans e16
      rbp := g4 (v := .lit 64) (by simp [toTlB])
      mm := W4.lanes (rg := []) (vr := rdMm) rfl (r := .mm0) (ls := tabS) (List.mem_singleton_self _)
      ke := (Ke.refl he A4 _).mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h.elim
      re := .refl _ } fun _ h ↦ absurd h (Nat.not_lt_zero _)
  have mR : ∀ b ∈ (acc, 196608) :: tabsBl c inP ptP Q, b ∈ (slP, 98304) :: (acc, 196608) :: tabsBl c inP ptP Q := fun _ h ↦ List.mem_cons_of_mem _ h
  have Y5 : Stay c ((acc, 196608) :: tabsBl c inP ptP Q) [(0, 16)] s4.data.dmem s5.data.dmem := ⟨fun j hj ho ↦ K5.lst.frame j hj ho, K5.blk he A4.run mR fun b hb q hq ↦
    ⟨id, fun h ↦ ProverX64V3Clmul.Runtime.not_inRange_of_apart (hap b hb) (A4.run.block_reg he mS).2.2.1 (A4.run.block_reg he (mR b hb)).2.2.1 hq h⟩⟩
  refine cont s5 slP
    { at_ := ⟨σ3, A5⟩
      rbx := (K5.regs _ (by simp)).trans (g4 (v := .var 0) (by simp [toTlB]))
      r13 := b13
      r15 := (K5.regs _ (by simp)).trans ((g4 (v := .reg .r15) (by simp [toTlB])).trans e15)
      acc := ⟨Y5.fw (by decide) (Y4.fw (by decide) H.words.2.2.1), Y5.fw (by decide) (Y4.fw (by decide) H.words.2.1)⟩
      ptr := ⟨Y5.fw (by decide) (fwOf (W4.fw (o := 24) (v := .reg .rax) (by simp [toTlB]) hsl)), Y5.fw (by decide) (fwOf (W4.fw (o := 128) (v := .lit 4096) (x := 4096#64) (by simp [toTlB]) rfl))⟩
      slices := z5
      stay := (Y4.trans (Y5.fit (fun _ h ↦ h) (by decide))).fit (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide) } ((re3.trans W4.reach).trans R5)

/-- **The accumulator and the tables are freed.** -/
theorem slices_free (hp : Placed openCode k) (he : OEntry c) (L : Lib c S) {rs : List E} (h0 : Reaches s st) (H : RedDone k c lines inP ptP Q sp pf pv acc slP a1 d0 st) (T : TabsKept c Q rs st.data)
    (cont : ∀ st' σ', AtL k c lines ((slP, 98304) :: c.baseB inP ptP) sp pf pv σ' 2497 st' → reg st'.data .rbx = c.ps → reg st'.data .r13 = 4096#64 → reg st'.data .r15 = 4096#64 → FW c st'.data 8 slP.toNat ∧ FW c st'.data 112 4096 → EsF st'.data.dmem slP 4096 (valE a1) →
      Stay c (c.baseB inP ptP) tlR d0 st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨σ, A0⟩ := H.at_
  have hn58 := point_lt he
  have h2 : 2 ^ (c.nv - 8) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  refine AtL.freeVec (o := 48) (p := 16) hp L he oktl1 (l1 := [(slP, 98304)]) (l2 := tabsBl c inP ptP Q) (b := (acc, 196608)) A0 h0 (by decide) (by decide) H.acc.1 H.acc.2 rfl fun s1 σ1 A1 r1 Y1 re1 ↦ ?_
  have T1 := T.keep Y1 (fun _ h ↦ List.mem_append_right _ (List.mem_append_left _ h)) (by decide)
  refine AtL.freeVec (o := 400) (p := 408) hp L he oktl2 (l1 := [(slP, 98304)]) (l2 := (Q.nbP, 49152) :: (Q.tbP, 198912) :: c.baseB inP ptP) (b := (Q.hiP, 24 * 2 ^ (c.nv - 8))) A1 re1 (Nat.two_pow_pos _) h2 T1.high.1 T1.high.2.1 rfl fun s2 σ2 A2 r2 Y2 re2 ↦ ?_
  have Y12 : Stay c ((slP, 98304) :: (Q.nbP, 49152) :: (Q.tbP, 198912) :: c.baseB inP ptP) [(0, 16)] st.data.dmem s2.data.dmem :=
    (Y1.fit (fun b h ↦ (List.mem_cons.mp h).elim (fun h ↦ h ▸ List.mem_cons_self ..) fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (by decide)).trans Y2
  refine AtL.freeVec (o := 176) (p := 184) hp L he oktl3 (l1 := [(slP, 98304), (Q.nbP, 49152)]) (l2 := c.baseB inP ptP) (b := (Q.tbP, 198912)) A2 re2 (by decide) (by decide) (Y12.fw (by decide) T.fold.1) (Y12.fw (by decide) T.fold.2.1) rfl fun s3 σ3 A3 r3 Y3 re3 ↦ ?_
  have Y13 : Stay c ((slP, 98304) :: (Q.nbP, 49152) :: c.baseB inP ptP) [(0, 16)] st.data.dmem s3.data.dmem :=
    (Y12.fit (fun b h ↦ by simp only [List.mem_cons] at h ⊢; tauto) (by decide)).trans Y3
  refine AtL.freeVec (o := 200) (p := 208) hp L he oktl4 (l1 := [(slP, 98304)]) (l2 := c.baseB inP ptP) (b := (Q.nbP, 49152)) A3 re3 (by decide) (by decide) (Y13.fw (by decide) T.fold.2.2.2.1) (Y13.fw (by decide) T.fold.2.2.2.2.1) rfl fun s4 σ4 A4 r4 Y4 re4 ↦ ?_
  have Y14 : Stay c ((slP, 98304) :: c.baseB inP ptP) [(0, 16)] st.data.dmem s4.data.dmem := (Y13.fit (fun b h ↦ by simp only [List.mem_cons] at h ⊢; tauto) (by decide)).trans Y4
  have rg : ∀ {r : Reg64} {x : BitVec 64}, r ∈ [Reg64.rbx, .r13, .r15] → reg st.data r = x → reg s4.data r = x := fun h e ↦ (r4 _ h).trans ((r3 _ h).trans ((r2 _ h).trans ((r1 _ h).trans e)))
  exact cont s4 σ4 A4 (rg (by simp) H.rbx) (rg (by simp) H.r13) (rg (by simp) H.r15) ⟨Y14.fw (by decide) H.ptr.1, Y14.fw (by decide) H.ptr.2⟩ (H.slices.same Y14.bl (List.mem_cons_self ..) (Nat.le_refl _))
    ((H.stay.fit (fun _ h ↦ List.mem_append_right _ h) (by decide)).trans (Y14.fit (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide))) re4

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.SumAt.out
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slices_free
