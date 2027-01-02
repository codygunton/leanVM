module

public import ProverAsm.Bus.X64.Products.Two.Disp
public import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Split.Run
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Heavy

/-!
# The sum over the slots of the first messages

`ran_tree`: `IN_TASK` is cleared and the accumulators are zero (3651 to 3679). `sum_turns`: the loop adds up the values of the slots that are not empty. `gather_tree`: the sum goes to the gathered message, the slots' block is
freed, and the turn of the loop ends at 3192.
-/

namespace ProverAsm.Bus.X64.Products.Two

open ProverAsm.Statement.TranscriptTier (VecHdr)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Round (ofNat_of_toNat shl_apply joinS_eval)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverAsm.Model.Gkr (SplitEq Msg add4)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The block is freed** (3776): ghost 20 is the word at 272. -/
def LoopW.freed : Cut2 where
  i := 3776
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 272 (.var 20)]

def LoopW.wFreed : List Want := [{ stop := some (.at 3192), regs := (.r14, .var 20) :: Split.SpC.both }]

/-- **The sum so far**: word `i` of the accumulator is `v i`, in a register or at 160 (`i = 4`) and 128 (`i = 9`). -/
structure AccAt (m0 m : MachineData) (v : Nat → BitVec 64) : Prop where
  regs : ∀ x ∈ LoopW.accRegs, reg m x.2 = v x.1
  w4 : FW m0 m 160 (v 4).toNat
  w9 : FW m0 m 128 (v 9).toNat

end

public section

theorem LoopW.freed_ok : walkOk code jumpTargets [3192] LoopW.freed LoopW.wFreed = true ∧ stays LoopW.wr LoopW.wFreed = true := by decide +kernel

theorem shl7_eval (x : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * x) := by
  rw [shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 7 = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "it" => tb + addrOf inTaskDtpoffLabel

set_option maxHeartbeats 1000000 in
/-- **`IN_TASK` is cleared.** -/
theorem ran_tree (H : Home') (hp : Placed productsCode k) {u : MachineData} (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes u) (tw : Twin it st.data u) (iso : (st.data.dmem.get? it).isSome) (hpc : st.pc = Host.addrOf (k + 3651))
    {p e : Nat} (hT : p + e = T) (h1 : 1 ≤ T) (hT56 : T < 2 ^ 56) (rbx : reg st.data .rbx = BitVec.ofNat 64 e) (r14 : reg st.data .r14 = BitVec.ofNat 64 T) (w72 : FW m0 u 72 (it).toNat) (w128 : FW m0 u 128 p) (hs : Reaches s0 st)
    (cont : ∀ st1, st1.pc = Host.addrOf (k + 3679) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st1.data → FrSame m0 [(128, 136), (160, 168)] u.dmem st1.data.dmem → (∀ x, ¬ scratchRet m0 S x → st1.data.dmem.get? x = u.dmem.get? x) →
      reg st1.data .r12 = 0 → reg st1.data .rcx = BitVec.ofNat 64 (128 * T) → AccAt m0 st1.data (fun _ ↦ 0) → Reaches s0 st1 → Eventually (step1 Host.exe) Q st1) : Eventually (step1 Host.exe) Q st := by
  have back : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 u o v → FW m0 st.data o v := fun ho h ↦ h.of_agree fun i hi ↦ (tw.same _ fun e ↦ H.taskOff.1 (e ▸ (by rw [← gf_add]; exact gf_slot H (by omega)))).symm
  let vs : List (BitVec 64) := [it, 0] ++ List.replicate 10 0 ++ [BitVec.ofNat 64 p, BitVec.ofNat 64 e, BitVec.ofNat 64 T]
  have hrs : LoopW.ran.regions (ghosts m0 vs) = frameReg m0 :: (it, 1) :: [] := rfl
  have b1 : (LoopW.ran.envAt k (ghosts m0 vs) st.data).base 1 = it := base_at (i := 0) hrs rfl
  refine task_walk H P.kept tw iso hp LoopW.ran_ok (v := 0) (by decide +kernel) (by decide) ⟨rfl, rfl, rfl⟩ hrs (fun _ h ↦ nomatch h) .nil hpc (fun x hx ↦ ?_) (fun w hw ↦ ?_) (fun _ h ↦ nomatch h) hs ⟨fun st1 _ c1 _ _ ↦ ?_, fun st1 p1 _ s1 hlv ↦ ?_, trivial⟩
  · simp only [LoopW.ran, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [(tw.rsp.symm.trans (P.kept.rsp.trans H.gf0.symm)).trans (frame_ptr H hrs 0).symm, rbx, r14]
  · simp only [LoopW.ran, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · refine frame_in H hrs (.of (back (by decide) w72) ?_)
      refine congrArg BitVec.toNat ((ptr_eval 1 0).trans ?_)
      rw [b1, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    · exact frame_in H hrs (.ofNat (back (by decide) w128))
  · exfalso
    have := of_decide_eq_true (zeroS_eval (env := LoopW.ran.envAt k (ghosts m0 vs) st.data) (a := .var 32) (x := T) rfl (by omega) c1.1).symm
    omega
  obtain ⟨r1, wd, i1, z1⟩ := hlv rfl
  obtain ⟨a1, a2, a3, a4, acc⟩ := r1
  have tw1 : Twin it st1.data st1.data := ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, i1.trans rfl⟩
  obtain ⟨k1, f1, q1⟩ := z1 _ tw1
  have P1 := P.twin H (psIn g m0) k1 ((show reg st1.data .rbp = reg st.data .rbp from a3).trans (tw.regs _).symm) ((show reg st1.data .r13 = reg st.data .r13 from a4).trans (tw.regs _).symm) f1 (by decide) q1
  refine cont st1 (p1 _ rfl) P1 f1 q1 a2 (a1.trans ?_) ⟨fun x hx ↦ mem_of_allOf acc (List.mem_map.mpr ⟨x, hx, rfl⟩), wd.2.1, wd.1⟩ s1
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 7)) (BinOp.apply .shl .W64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 7)) = _
  rw [shl7_eval, shl7_eval, Lin.add_apply, ← BitVec.ofNat_add, ← hT, Nat.mul_add, Nat.add_comm]

set_option maxHeartbeats 2000000 in
/-- **A turn of the sum**, over the slot `w`. -/
theorem sum_turn (H : Home') (hp : Placed productsCode k) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {q : BitVec 64} {w : Nat} (hT56 : T < 2 ^ 56) (hq : (q, 128 * T) ∈ l1 ++ l2) (hw : w < T)
    (tags : TagsOk (msgView m0 q T) st.data.dmem) {v : Nat → BitVec 64} (hpc : st.pc = Host.addrOf (k + 3679)) (r12 : reg st.data .r12 = BitVec.ofNat 64 (128 * w)) (rcx : reg st.data .rcx = BitVec.ofNat 64 (128 * T)) (A : AccAt m0 st.data v)
    (w224 : FW m0 st.data 224 q.toNat) (hs : Reaches s0 st)
    (cont : ∀ st1, st1.pc = Host.addrOf (k + if w + 1 = T then 3747 else 3679) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st1.data → FrSame m0 [(128, 136), (160, 168)] st.data.dmem st1.data.dmem →
      (∀ x, ¬ scratchRet m0 S x → st1.data.dmem.get? x = st.data.dmem.get? x) → reg st1.data .r12 = BitVec.ofNat 64 (128 * (w + 1)) → reg st1.data .rcx = BitVec.ofNat 64 (128 * T) →
      AccAt m0 st1.data (fun i ↦ if i < 12 then v i ^^^ slotWord (msgView m0 q T) st.data.dmem i w else 0) → Reaches s0 st1 → Eventually (step1 Host.exe) Q st1) : Eventually (step1 Host.exe) Q st := by
  have mid : (q, 128 * T) ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hq).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have sB := own_seen H P.kept mid
  let a := off q (128 * w)
  have s1 : Seen S m0 st.data.dmem (a, 128) := sB.part (by simp only; omega) (by decide)
  let d := st.data.dmem
  let vs : List (BitVec 64) := [a, 0, BitVec.ofNat 64 (128 * w), BitVec.ofNat 64 (128 * T)] ++ ((List.range 12).map fun i ↦ BitVec.ofNat 64 (wordOf d (off a (8 + 8 * i)) 8)) ++ (List.range 12).map v ++ [BitVec.ofNat 64 (wordOf d a 8), q]
  have g1 : ∀ i < 12, ghosts m0 vs (22 + i) = BitVec.ofNat 64 (wordOf d (off a (8 + 8 * i)) 8) := fun i hi ↦ by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
  have g2 : ∀ i < 12, ghosts m0 vs (34 + i) = v i := fun i hi ↦ by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
  have hrs : LoopW.sum.regions (ghosts m0 vs) = frameReg m0 :: [(a, 128)] := rfl
  have b1 : (LoopW.sum.envAt k (ghosts m0 vs) st.data).base 1 = a := base_at (i := 0) hrs rfl
  have mw : ∀ o, o + 8 ≤ 128 → ByteWord d (a + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 (wordOf d (off a o) 8)) := fun o ho ↦ .ofNat ⟨fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact s1.map (o + i) (by simp only; omega), rfl⟩
  have htag : BitVec.ofNat 64 (wordOf d a 8) = BitVec.ofNat 64 0 ∨ BitVec.ofNat 64 (wordOf d a 8) = BitVec.ofNat 64 1 := (tags w hw).imp (fun h ↦ congrArg _ h) fun h ↦ congrArg _ h
  have vn : (Sym.bin .sub .W64 (.var 20) (.lit 18446744073709551488)).eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (128 * (w + 1)) := by
    show BinOp.apply .sub .W64 (BitVec.ofNat 64 (128 * w)) (BitVec.ofNat 64 18446744073709551488) = _
    rw [Round.sub_apply]
    refine ofNat_of_toNat ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have vl : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.var 21) (.bin .sub .W64 (.var 20) (.lit 18446744073709551488))).eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) = b → b = decide (w + 1 = T) := fun {b} h ↦ by
    have h : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (128 * T)) ((Sym.bin .sub .W64 (.var 20) (.lit 18446744073709551488)).eval (LoopW.sum.envAt k (ghosts m0 vs) st.data)) = b := h
    rw [vn] at h
    rw [cmp_eq (by omega) (by omega) h]
    exact decide_eq_decide.mpr (by omega)
  have slot : ∀ i < 12, slotWord (msgView m0 q T) d i w = if wordOf d a 8 % 2 = 1 then BitVec.ofNat 64 (wordOf d (off a (8 + 8 * i)) 8) else 0 := fun i hi ↦ accW_vals _ _ _ (show i < 3 * 4 from hi)
  have none' : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.var 46) (.lit 1))).eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) = b → b = decide (wordOf d a 8 = 0) := fun {b} h ↦ by
    have h : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (wordOf d a 8)) (BitVec.ofNat 64 1)) = b := h
    rcases tags w hw with ht | ht
    · have ht : wordOf d a 8 = 0 := ht
      rw [ht] at h ⊢; rw [← h]; decide
    · have ht : wordOf d a 8 = 1 := ht
      rw [ht] at h ⊢; rw [← h]; decide
  have accE : ∀ i < 12, (LoopW.sumS i).eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) = v i ^^^ BitVec.ofNat 64 (wordOf d (off a (8 + 8 * i)) 8) := fun i hi ↦ by
    have hx : ∀ x y : Sym, (Sym.bin .xor .W64 x y).eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) = y.eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) ^^^ x.eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) := fun x y ↦ by
      show BinOp.apply .xor .W64 _ _ = _
      rw [Lin.xor_apply, BitVec.xor_comm]
    have hj : ∀ x : Sym, (LoopW.joinW x).eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) = x.eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) := fun x ↦ joinS_eval x
    unfold LoopW.sumS
    rw [hx]
    have e2 : (Sym.var (34 + i)).eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) = v i := g2 i hi
    have e1 : (Sym.var (22 + i)).eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (wordOf d (off a (8 + 8 * i)) 8) := g1 i hi
    rw [e2]
    split
    · rw [e1]
    · rw [hj, e1]
  refine P.walk H (psIn g m0) hp LoopW.sum_ok (bs := []) (xs := [(.r12, .var 20), (.rcx, .var 21), (.rbx, .var 34), (.r10, .var 35), (.rdi, .var 36), (.r15, .var 37), (.r11, .var 39), (.r9, .var 40), (.r14, .var 41), (.rdx, .var 42), (.r8, .var 44), (.rsi, .var 45)])
    (fs := [(224, .var 47), (160, .var 38), (128, .var 43)]) (ms := ⟨1, 0, 8, .var 46⟩ :: (List.range 12).map fun i ↦ ⟨1, 8 + 8 * i, 8, .var (22 + i)⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s1) (List.pairwise_singleton _ _) hpc
    ⟨r12, rcx, A.regs (0, .rbx) (by simp [LoopW.accRegs]), A.regs (1, .r10) (by simp [LoopW.accRegs]), A.regs (2, .rdi) (by simp [LoopW.accRegs]), A.regs (3, .r15) (by simp [LoopW.accRegs]), A.regs (5, .r11) (by simp [LoopW.accRegs]), A.regs (6, .r9) (by simp [LoopW.accRegs]), A.regs (7, .r14) (by simp [LoopW.accRegs]), A.regs (8, .rdx) (by simp [LoopW.accRegs]), A.regs (10, .r8) (by simp [LoopW.accRegs]), A.regs (11, .rsi) (by simp [LoopW.accRegs]), trivial⟩
    ⟨w224, A.w4, A.w9, trivial⟩ (allOf_intro fun x hx ↦ ?_) trivial ⟨?_, trivial⟩ (c := (0, 0)) (.inl rfl) (fun w' hw' p hp' ↦ ?_) hs ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · simp only [b1]
      have := mw 0 (by decide)
      rwa [show off a 0 = a by rw [off]; exact BitVec.add_zero _] at this
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi := List.mem_range.mp hi
      simp only [b1]
      have := mw (8 + 8 * i) (by omega)
      rw [← g1 i hi] at this
      exact this
  · show BinOp.apply .add .W64 q (BitVec.ofNat 64 (128 * w)) = (LoopW.sum.envAt k (ghosts m0 vs) st.data).base 1 + BitVec.ofInt 64 0
    rw [b1, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, Lin.add_apply]
  · simp only [LoopW.wSum, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl <;> cases hp'
  all_goals
    obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, wd, -⟩ := G.live rfl
    obtain ⟨a1, a2, -, -, acc⟩ := r1
    have e1 := (vl G.conds.1).symm
    have e2 := (none' G.conds.2.1).symm
    have q2 : ∀ x, ¬ scratchRet m0 S x → st1.data.dmem.get? x = st.data.dmem.get? x := fun x hx ↦ q1 x hx fun h ↦ (h rfl).elim
  · have t0 := of_decide_eq_true e2
    have z : ∀ i < 12, (if i < 12 then v i ^^^ slotWord (msgView m0 q T) st.data.dmem i w else 0) = v i := fun i hi ↦ by rw [ite_eq_left hi, slot i hi, t0, ite_eq_right (by decide)]; exact BitVec.xor_zero
    refine cont st1 (by rw [ite_eq_left (of_decide_eq_true e1)]; exact G.stop _ rfl) P1 (f1.mono (by decide)) q2 (a1.trans vn) a2 ⟨fun x hx ↦ ?_, ?_, ?_⟩ hs1
    · have hx12 := (by decide : ∀ x ∈ LoopW.accRegs, x.1 < 12) x hx
      exact (mem_of_allOf acc (List.mem_map.mpr ⟨x, hx, rfl⟩)).trans ((g2 _ hx12).trans (z _ hx12).symm)
    · rw [z 4 (by decide)]; exact f1.word rfl (by decide) A.w4
    · rw [z 9 (by decide)]; exact f1.word rfl (by decide) A.w9
  · have t0 := of_decide_eq_true e2
    have z : ∀ i < 12, (if i < 12 then v i ^^^ slotWord (msgView m0 q T) st.data.dmem i w else 0) = v i := fun i hi ↦ by rw [ite_eq_left hi, slot i hi, t0, ite_eq_right (by decide)]; exact BitVec.xor_zero
    refine cont st1 (by rw [ite_eq_right (of_decide_eq_false e1)]; exact G.stop _ rfl) P1 (f1.mono (by decide)) q2 (a1.trans vn) a2 ⟨fun x hx ↦ ?_, ?_, ?_⟩ hs1
    · have hx12 := (by decide : ∀ x ∈ LoopW.accRegs, x.1 < 12) x hx
      exact (mem_of_allOf acc (List.mem_map.mpr ⟨x, hx, rfl⟩)).trans ((g2 _ hx12).trans (z _ hx12).symm)
    · rw [z 4 (by decide)]; exact f1.word rfl (by decide) A.w4
    · rw [z 9 (by decide)]; exact f1.word rfl (by decide) A.w9
  · have t0 : wordOf d a 8 = 1 := (tags w hw).resolve_left (of_decide_eq_false e2)
    have z : ∀ i < 12, (if i < 12 then v i ^^^ slotWord (msgView m0 q T) st.data.dmem i w else 0) = (LoopW.sumS i).eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) := fun i hi ↦ by rw [ite_eq_left hi, slot i hi, t0, ite_eq_left (by decide), accE i hi]
    refine cont st1 (by rw [ite_eq_left (of_decide_eq_true e1)]; exact G.stop _ rfl) P1 (f1.mono (by decide)) q2 (a1.trans vn) a2 ⟨fun x hx ↦ ?_, by rw [z 4 (by decide)]; exact wd.1, by rw [z 9 (by decide)]; exact wd.2.1⟩ hs1
    exact (mem_of_allOf acc (List.mem_map.mpr ⟨x, hx, rfl⟩)).trans (z _ ((by decide : ∀ x ∈ LoopW.accRegs, x.1 < 12) x hx)).symm
  · have t0 : wordOf d a 8 = 1 := (tags w hw).resolve_left (of_decide_eq_false e2)
    have z : ∀ i < 12, (if i < 12 then v i ^^^ slotWord (msgView m0 q T) st.data.dmem i w else 0) = (LoopW.sumS i).eval (LoopW.sum.envAt k (ghosts m0 vs) st.data) := fun i hi ↦ by rw [ite_eq_left hi, slot i hi, t0, ite_eq_left (by decide), accE i hi]
    refine cont st1 (by rw [ite_eq_right (of_decide_eq_false e1)]; exact G.stop _ rfl) P1 (f1.mono (by decide)) q2 (a1.trans vn) a2 ⟨fun x hx ↦ ?_, by rw [z 4 (by decide)]; exact wd.1, by rw [z 9 (by decide)]; exact wd.2.1⟩ hs1
    exact (mem_of_allOf acc (List.mem_map.mpr ⟨x, hx, rfl⟩)).trans (z _ ((by decide : ∀ x ∈ LoopW.accRegs, x.1 < 12) x hx)).symm

/-- **The loop over the slots**, with `n + 1` turns left. -/
theorem sum_turns (H : Home') (hp : Placed productsCode k) {q : BitVec 64} {d0 : MachineData} (hT56 : T < 2 ^ 56) (hq : (q, 128 * T) ∈ l1 ++ l2) (tags : TagsOk (msgView m0 q T) d0.dmem)
    (cont : ∀ st1, st1.pc = Host.addrOf (k + 3747) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st1.data → FrSame m0 [(128, 136), (160, 168)] d0.dmem st1.data.dmem → (∀ x, ¬ scratchRet m0 S x → st1.data.dmem.get? x = d0.dmem.get? x) →
      AccAt m0 st1.data (fun i ↦ if i < 12 then xorAll (slotWord (msgView m0 q T) d0.dmem i) (List.range T) else 0) → Reaches s0 st1 → Eventually (step1 Host.exe) Q st1) : ∀ (n w : Nat) (st : MachineState), w + (n + 1) = T → st.pc = Host.addrOf (k + 3679) →
      Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data → FrSame m0 [(128, 136), (160, 168)] d0.dmem st.data.dmem → (∀ x, ¬ scratchRet m0 S x → st.data.dmem.get? x = d0.dmem.get? x) → reg st.data .r12 = BitVec.ofNat 64 (128 * w) →
      reg st.data .rcx = BitVec.ofNat 64 (128 * T) → AccAt m0 st.data (fun i ↦ if i < 12 then xorAll (slotWord (msgView m0 q T) d0.dmem i) (List.range w) else 0) → FW m0 st.data 224 q.toNat → Reaches s0 st → Eventually (step1 Host.exe) Q st
  | n, w, st, hn, hpc, P, f, o, r12, rcx, A, w224, hs => by
    have mid : (q, 128 * T) ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hq).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
    have sl : ∀ w < T, ∀ x, InRange ((msgView m0 q T).slot w) (8 + 24 * 4) x → st.data.dmem.get? x = d0.dmem.get? x := fun w hw x hx ↦ o x (P.kept.own_stk H mid (slots_sub (o := 128 * w) (n := 8 + 24 * 4) (by omega) x hx))
    have tg : TagsOk (msgView m0 q T) st.data.dmem := fun w hw ↦ by
      rw [wordOf_congr fun i hi ↦ sl w hw _ (inRange_lt' (by omega))]
      exact tags w hw
    refine sum_turn H hp P hT56 hq (by omega) tg hpc r12 rcx A w224 hs fun st1 pc1 P1 f1 o1 r1 c1 A1 hs1 ↦ ?_
    have e : (fun i ↦ if i < 12 then (if i < 12 then xorAll (slotWord (msgView m0 q T) d0.dmem i) (List.range w) else 0) ^^^ slotWord (msgView m0 q T) st.data.dmem i w else 0) =
        fun i ↦ if i < 12 then xorAll (slotWord (msgView m0 q T) d0.dmem i) (List.range (w + 1)) else 0 := funext fun i ↦ by
      by_cases hi : i < 12
      · simp only [hi, ↓reduceIte]
        rw [List.range_succ, xorAll_append, xorAll_cons, show xorAll (slotWord (msgView m0 q T) d0.dmem i) [] = 0 from rfl, show slotWord (msgView m0 q T) d0.dmem i w ^^^ 0 = _ from BitVec.xor_zero, slotWord,
          SlotView.vals_congr fun p hp ↦ sl w (by omega) p hp]
        rfl
      · simp only [hi, ↓reduceIte]
    rw [e] at A1
    have o2 := fun x hx ↦ (o1 x hx).trans (o x hx)
    have f2 := (f.trans f1).mono (L' := [(128, 136), (160, 168)]) (by decide)
    match n with
    | 0 =>
      have hw : w + 1 = T := by omega
      rw [ite_eq_left hw] at pc1
      rw [hw] at A1
      exact cont st1 pc1 P1 f2 o2 A1 hs1
    | n + 1 =>
      rw [ite_eq_right (by omega)] at pc1
      exact sum_turns H hp hT56 hq tags cont n (w + 1) st1 (by omega) pc1 P1 f2 o2 r1 c1 A1 (f1.word rfl (by decide) w224) hs1

set_option maxHeartbeats 1000000 in
/-- **The sum is the gathered message, and the block is freed.** -/
theorem gather_tree (H : Home') (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) {q : BitVec 64} (h1 : 1 ≤ T) (hT56 : T < 2 ^ 56)
    (P : Path' LoopW.wr hold h0 lines (depth m0) l1 ((q, 128 * T) :: l2) σ' pv sp bytes st.data) (hh : ∀ b ∈ hold, b ∈ l1 ++ l2) {f : Msg} {v : Nat → BitVec 64} (A : AccAt m0 st.data v) (hv : ∀ i < 12, v i = msgW f i) {r : BitVec 64}
    (hpc : st.pc = Host.addrOf (k + 3747)) (w224 : FW m0 st.data 224 q.toNat) (w96 : FW m0 st.data 96 T) (w272 : FW m0 st.data 272 r.toNat) (hs : Reaches s0 st)
    (cont : ∀ st1 σ1, st1.pc = Host.addrOf (k + 3192) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ1 pv sp bytes st1.data → FrSame m0 [(1088, 1184)] st.data.dmem st1.data.dmem → OwnSame hold st.data.dmem st1.data.dmem → reg st1.data .r14 = r →
      Gathered m0 st1.data f → Reaches s0 st1 → Eventually (step1 Host.exe) Q st1) : Eventually (step1 Host.exe) Q st := by
  have hfr : "free" ∈ runtimeSyms := by decide
  let vs : List (BitVec 64) := [gotAddr "free", 0, BitVec.ofNat 64 T] ++ List.replicate 13 0 ++ (List.range 12).map v ++ [0, q, r]
  have g2 : ∀ i < 12, ghosts m0 vs (34 + i) = v i := fun i hi ↦ by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
  have hrs : LoopW.gather.regions (ghosts m0 vs) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  have b1 : (LoopW.gather.envAt k (ghosts m0 vs) st.data).base 1 = gotAddr "free" := base_at (i := 0) hrs rfl
  have w96' : FW m0 st.data 96 (BitVec.ofNat 64 T).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact w96
  refine P.walk H (psIn g m0) hp LoopW.gather_ok (bs := [(1088, 32), (1120, 32), (1152, 32)]) (xs := [(.rbx, .var 34), (.r10, .var 35), (.rdi, .var 36), (.r15, .var 37), (.r11, .var 39), (.r9, .var 40), (.r14, .var 41), (.rdx, .var 42), (.r8, .var 44), (.rsi, .var 45)])
    (fs := [(224, .var 47), (160, .var 38), (128, .var 43), (96, .var 20), (272, .var 48)]) (ms := [⟨1, 0, 8, .label "free"⟩]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hfr) (List.pairwise_singleton _ _) hpc
    ⟨A.regs (0, .rbx) (by simp [LoopW.accRegs]), A.regs (1, .r10) (by simp [LoopW.accRegs]), A.regs (2, .rdi) (by simp [LoopW.accRegs]), A.regs (3, .r15) (by simp [LoopW.accRegs]), A.regs (5, .r11) (by simp [LoopW.accRegs]), A.regs (6, .r9) (by simp [LoopW.accRegs]), A.regs (7, .r14) (by simp [LoopW.accRegs]), A.regs (8, .rdx) (by simp [LoopW.accRegs]), A.regs (10, .r8) (by simp [LoopW.accRegs]),
      A.regs (11, .rsi) (by simp [LoopW.accRegs]), trivial⟩ ⟨w224, A.w4, A.w9, w96', w272, trivial⟩ ⟨?_, trivial⟩ ⟨b1, trivial⟩ trivial (c := (0, 0)) (.inl rfl) (fun w' hw' p hp' ↦ ?_) hs ⟨fun st1 G _ _ ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · simp only [b1]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label P.kept hfr
  · simp only [LoopW.wGather, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;> cases hp'
  · exfalso
    have h : CmpOp.eq.apply .W64 (BitVec.ofNat 64 T) (BitVec.ofNat 64 0) = true := G.conds.1
    have := of_decide_eq_true (cmp_eq (by omega) (by decide) h).symm
    omega
  obtain ⟨P1, q1⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, wd, -⟩ := G.live rfl
  obtain ⟨p1, p2⟩ := G.stop _ rfl
  have o1 : OwnSame hold st.data.dmem st1.data.dmem := fun x hx y hy ↦ q1 y (P.kept.own_stk H (P.mem hx) hy) fun h ↦ (h rfl).elim
  refine P1.free_call H (psIn g m0) hfree hSr p1 r1.1 (fun _ h ↦ h) hh hop hs1 fun st2 σ2 hpc2 P2 f2 o2 r2 hs2 ↦ ?_
  have G2 : Gathered m0 st2.data f := fun i hi ↦ by
    have h := mem_of_allOf wd (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    have h' : FW m0 st1.data (LoopW.accOff.getD i 0) (ghosts m0 vs (34 + i)).toNat := h
    rw [g2 i hi, hv i hi] at h'
    exact f2.word ((by decide : ∀ i < 12, clear [] (LoopW.accOff.getD i 0) 8 = true) i hi) ((by decide : ∀ i < 12, LoopW.accOff.getD i 0 + 8 ≤ 3072) i hi) h'
  have hrs3 : LoopW.freed.regions (ghosts m0 [0, 0, r]) = frameReg m0 :: [] := rfl
  refine P2.walk H (psIn g m0) hp LoopW.freed_ok (bs := []) (xs := []) (fs := [(272, .var 20)]) (ms := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs3 (fun _ h ↦ by cases h) .nil (hpc2.trans p2) trivial ⟨f2.word rfl (by decide) (f1.word rfl (by decide) w272), trivial⟩ trivial trivial trivial
    (c := (0, 0)) (.inl rfl) (fun w' hw' p hp' ↦ by rw [List.mem_singleton.mp hw'] at hp'; cases hp') hs2 ⟨fun st3 G3 hs3 hlv3 ↦ ?_, trivial⟩
  obtain ⟨P3, q3⟩ := hlv3 rfl
  obtain ⟨-, f3, -, r3, -, -⟩ := G3.live rfl
  refine cont st3 σ2 (G3.stop _ rfl) P3 ((f1.trans (f2.trans f3)).mono (by decide)) (o1.trans (OwnSame.trans (fun x hx ↦ o2 x ?_) fun x hx y hy ↦ q3 y (P2.kept.own_stk H (P2.mem hx) hy) fun h ↦ (h rfl).elim)) r3.1
    (fun i hi ↦ f3.word ((by decide : ∀ i < 12, clear [] (LoopW.accOff.getD i 0) 8 = true) i hi) ((by decide : ∀ i < 12, LoopW.accOff.getD i 0 + 8 ≤ 3072) i hi) (G2 i hi)) hs3
  exact P2.mem hx

end

end

#guard_axioms ran_tree
#guard_axioms sum_turns
#guard_axioms gather_tree
#guard_axioms sum_turn

end ProverAsm.Bus.X64.Products.Two
