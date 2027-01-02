module

public import ProverAsm.Bus.X64.Products.Two.Serial
public import ProverAsm.Bus.X64.Products.Two.Sum
import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Model.Gkr.Vertical.Message
import ProverAsm.Heavy

/-!
# The parallel vertical path of a turn

`parallel_tree`: from 3235 to 3192, with the message of the tree gathered: the block for the slots, their clearing, the job, the sum, the free. Its one end is a refused allocation of the slots' block.
-/

namespace ProverAsm.Bus.X64.Products.Two

open ProverAsm.Statement.TranscriptTier (VecHdr)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Runtime.X64.DispSite
open ProverAsm.Model.Gkr (SplitEq Msg add4)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

public section

/-- A message's words, as the slots have them. -/
theorem accW_msg (f : Msg) {i : Nat} (hi : i < 12) : accW (List.ofFn f) i = msgW f i := by
  unfold accW msgW Round.limbWord
  rw [show (List.ofFn f).getD (i / 3) 0 = f ⟨i / 3 % 4, Nat.mod_lt _ (by decide)⟩ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by omega)]; exact congrArg f (Fin.ext (by simp only; omega))]

/-- The tasks' words add up to those of the sum. -/
theorem msgW_sum (f : Nat → Msg) (i : Nat) : ∀ n, xorAll (fun j ↦ msgW (f j) i) (List.range n) = msgW (ProverAsm.Model.Gkr.sumTasks n f) i
  | 0 => (msgW_zero i).symm
  | n + 1 => by
    rw [List.range_succ, xorAll_append, msgW_sum f i n, xorAll_cons, show xorAll (fun j ↦ msgW (f j) i) [] = 0 from rfl, show msgW (f n) i ^^^ 0 = _ from BitVec.xor_zero, ← msgW_add]
    unfold ProverAsm.Model.Gkr.sumTasks
    rw [List.range_succ, List.foldl_append]
    rfl

section
variable [Host] {rt : Runtime} {S Sr Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {W : EqBufs} {eq : SplitEq} {t : Nat} {b : TreeBufs} {s : Layer} {u : Array E} {i : Nat}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 2000000 in
/-- **The parallel vertical path.** -/
theorem parallel_tree (H : Home') (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k) (hT : TablesAt m0 S productsRodata) (hVt : VtablesAt m0.dmem gkrVtables)
    (hpm : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hd : DrainSpecMachine rt Sd cell sc.off) (hrun : VMessageRunIn rt Sd cell) (hjob : VMessageJobSpec rt Sd sc.off cell) (hbud : rt.budget ≤ Sd + drainFrame)
    (hSd : Sd + drainFrame + 3192 ≤ S) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (ht : t < 3) (A : AtTree m0 W eq t b s u i st.data) (hpc : st.pc = Host.addrOf (k + 3235)) (hn : 2048 < s.values.size)
    (hfit : EqFits eq ((s.values.size + 63) / 64) ∧ LoFits eq ((s.values.size + 63) / 64)) (henv : ∀ j < 6, FW m0 st.data (1728 + 8 * j) ((envW m0 b s).getD j 0).toNat) (hg : FW m0 st.data 1680 ((s.values.size + 63) / 64))
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (((s.values.size + 63) / 64 + 31) / 32)) (w72 : FW m0 st.data 72 (tb + addrOf inTaskDtpoffLabel).toNat) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ x ∈ b.blocks, x ∈ hold) (hs : Reaches s0 st)
    (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ1 lines1, st'.pc = Host.addrOf (k + 3192) → Path' LoopW.wr hold h0 lines1 (depth m0) l1 l2 σ1 pv sp bytes st'.data → AtTree m0 W eq t b s u i st'.data → (∀ o, o = 368 ∨ o = 416 ∨ o = 72 → ∀ v, FW m0 st.data o v → FW m0 st'.data o v) →
      reg st'.data .r14 = BitVec.ofNat 64 eq.loBits → Gathered m0 st'.data (ProverAsm.Model.Gkr.Vertical.message s.values s.ones eq) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hfew : T < 2 ^ 56 := hC.threads
  refine par_tree H hop hp hpm hSr hC.threads P hpc hs stop fun st1 σ1 q p e hpe h1 hal P1 f1 o1 R1 c1 a1 h41 w96 w128 w2128 s1 ↦ ?_
  have mq : (q, 128 * T) ∈ l1 ++ ((q, 128 * T) :: l2) := List.mem_append_right _ List.mem_cons_self
  have hnd := (List.perm_middle.nodup_iff).mp (own_nodup P1.kept)
  have hh : (q, 128 * T) ∉ hold := fun h ↦ (List.nodup_cons.mp hnd).1 (P.mem h)
  refine clear_tree H hp P1 hfew mq hh h1 R1 c1 a1 h41 s1 fun st2 pc2 P2 f2 o2 R2 C2 s2 ↦ ?_
  -- The job's environment.
  let vs : List (BitVec 64) := [tb + addrOf inTaskDtpoffLabel, 0, 0, 0, 0, q] ++ List.replicate 8 0 ++ [BitVec.ofNat 64 T]
  have hrs : LoopW.job.regions (ghosts m0 vs) = frameReg m0 :: [(tb + addrOf inTaskDtpoffLabel, 1)] := rfl
  have b1 : (LoopW.job.envAt k (ghosts m0 vs) st2.data).base 1 = tb + addrOf inTaskDtpoffLabel := base_at (i := 0) hrs rfl
  have nat : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  refine P2.walk H (psIn g m0) hp LoopW.job_ok (bs := []) (xs := [(.r8, .var 23), (.r14, .var 32)]) (fs := [(72, .ptr 1 0)]) (ms := [⟨1, 0, 1, .lit 0⟩]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact task_seen H P2.kept) (List.pairwise_singleton _ _)
    pc2 ⟨R2.r8, R2.r14, trivial⟩ ⟨?_, trivial⟩ ⟨?_, trivial⟩ trivial trivial (c := (0, 0)) (.inl rfl) (fun w' hw' p hp' ↦ by rw [List.mem_singleton.mp hw'] at hp'; cases hp') s2 ⟨fun st3 G s3 hlv ↦ ?_, trivial⟩
  · show FW m0 st2.data 72 ((Sym.ptr 1 0).eval _).toNat
    rw [ptr_eval, b1, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    exact f2.word rfl (by decide) (f1.word rfl (by decide) w72)
  · simp only [b1]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact ByteWord.of P2.kept.inTask rfl
  obtain ⟨P3, q3⟩ := hlv rfl
  obtain ⟨-, f3, -, r3, wd, -⟩ := G.live rfl
  obtain ⟨ra, r14, rb, r12, -⟩ := r3
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := wd
  have o3 : OwnSame hold st2.data.dmem st3.data.dmem := fun x hx y hy ↦ q3 y (P2.kept.own_stk H (P2.mem hx) hy) fun h ↦ (h rfl).elim
  have f13 := f1.trans (f2.trans f3)
  have o13 := o1.trans (o2.trans o3)
  have A3 : AtTree m0 W eq t b s u i st3.data := A.keep ht (f13.mono (by decide)) o13 hW hb
  have St3 := stored_of A3.state A3.small A3.groups
  have V3 : ViewAt m0 q T st3.data := by
    refine ⟨⟨?_, ?_⟩, ⟨d4, ?_, ?_⟩, f3.word rfl (by decide) (f2.word rfl (by decide) w2128)⟩
    · rw [← frame_ptr (k := k) (st := st2) H hrs 1472]; exact d2
    · rw [← frame_ptr (k := k) (st := st2) H hrs 2128]; exact d3
    · exact d5
    · have h : FW m0 st3.data 1488 (BitVec.ofNat 64 T).toNat := d6
      rwa [nat (by omega)] at h
  have hsz := St3.wrap
  have hol : s.ones.length < 2 ^ 64 := by
    obtain ⟨-, -, -, ⟨q, ⟨c', -, -, hon, -⟩, -⟩, -⟩ := A.state.layer
    exact (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hon).2 ▸ wordOf_lt_pow _ _ 8
  have e1 : ∀ j < 6, FW m0 st3.data (1728 + 8 * j) ((envW m0 b s).getD j 0).toNat := fun j hj ↦
    f13.word ((by decide : ∀ j < 6, clear ([(96, 104), (128, 136), (1472, 1480), (2128, 2144)] ++ ([] ++ [(224, 232), (992, 1008), (1472, 1496)])) (1728 + 8 * j) 8 = true) j hj) (by omega) (henv j hj)
  have e13 : FW m0 st3.data (1728 + 24) (BitVec.ofNat 64 s.ones.length).toNat := e1 3 (by decide)
  have e15 : FW m0 st3.data (1728 + 40) (BitVec.ofNat 64 s.values.size).toNat := e1 5 (by decide)
  rw [nat hol] at e13
  rw [nat (by omega)] at e15
  have env := v_env H (o := 1728) (by decide) A3.first.weights St3 hW hb (e1 0 (by decide)) (e1 1 (by decide)) (e1 2 (by decide)) e13 (e1 4 (by decide)) e15 (f13.word rfl (by decide) hg)
  have mid : (q, 128 * T) ∈ l1 ++ pv.block 1 ++ ((q, 128 * T) :: l2) := List.mem_append_right _ List.mem_cons_self
  have C3 : Cleared st3.data.dmem q T := fun w hw ↦ (C2 w hw).of_agree fun j hj ↦ q3 _ (P2.kept.own_stk H mid (slots_sub (o := 128 * w) (n := 8) (by omega) _ (inRange_lt' hj))) fun h ↦ (h rfl).elim
  have ra' : reg st3.data .rax = tb + addrOf inTaskDtpoffLabel := ra.trans ((ptr_eval 1 0).trans (by rw [b1, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]))
  refine msg_disp H hC hop hp hT hVt hd hrun hjob hbud hSd P3 mq hh (G.stop _ rfl) ra' (r12.trans (R2.r12.trans h12)) (by omega) V3 env C3 hsz hfit.1 hfit.2 A.state.ok.sorted s3 fun st4 w4 σ4 lines4 pc4 tw4 i4 P4 f4 o4 rb4 r144 SH s4 ↦ ?_
  have k72 : FW m0 w4 72 (tb + addrOf inTaskDtpoffLabel).toNat := f4.word rfl (by decide) (f13.word rfl (by decide) w72)
  refine ran_tree H hp P4 tw4 i4 pc4 hpe h1 hfew (rb4.trans (rb.trans R2.rbx)) (r144.trans (r14.trans rfl)) k72 (f4.word rfl (by decide) (f3.word rfl (by decide) (f2.word rfl (by decide) w128))) s4 fun st5 pc5 P5 f5 o5 r125 rcx5 Acc5 s5 ↦ ?_
  have tg5 : TagsOk (msgView m0 q T) st5.data.dmem ∧ ∀ w < 12, xorAll (slotWord (msgView m0 q T) st5.data.dmem w) (List.range T) = xorAll (fun j ↦ accW (msgVal s eq j) w) (List.range' 0 (((s.values.size + 63) / 64 + 31) / 32)) := by
    have sl : ∀ w < T, ∀ x, InRange ((msgView m0 q T).slot w) (8 + 24 * 4) x → st5.data.dmem.get? x = w4.dmem.get? x := fun w hw x hx ↦ o5 x (P4.kept.own_stk H mid (slots_sub (o := 128 * w) (n := 8 + 24 * 4) (by omega) x hx))
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [wordOf_congr fun i hi ↦ sl w hw _ (inRange_lt' (by omega))]
      exact SH.1 w hw
    · rw [← SH.2 w hw]
      exact xorAll_congr fun w' hw' ↦ by rw [slotWord, slotWord, SlotView.vals_congr fun p hp ↦ sl w' (List.mem_range.mp hw') p hp]
  have k224 : FW m0 st5.data 224 q.toNat := f5.word rfl (by decide) (f4.word rfl (by decide) d1)
  refine sum_turns H hp hfew mq tg5.1 (fun st6 pc6 P6 f6 o6 Acc6 s6 ↦ ?_) (T - 1) 0 st5 (by omega) pc5 P5 (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) r125 rcx5 ⟨fun x hx ↦ (Acc5.regs x hx).trans ?_, ?_, ?_⟩ k224 s5
  · have f16 := f13.trans (f4.trans (f5.trans f6))
    have k272 : FW m0 st6.data 272 (BitVec.ofNat 64 eq.loBits).toNat := by rw [nat (by have := A.first.bits.2; omega)]; exact f16.word rfl (by decide) A.first.bits.1
    refine gather_tree H hop hp hfree hSr h1 hfew P6 (fun x hx ↦ P.sub x hx) Acc6 (f := ProverAsm.Model.Gkr.Vertical.message s.values s.ones eq) (fun i hi ↦ ?_) pc6 (f6.word rfl (by decide) k224)
      (f6.word rfl (by decide) (f5.word rfl (by decide) (f4.word rfl (by decide) (f3.word rfl (by decide) (f2.word rfl (by decide) w96))))) k272 s6 fun st7 σ7 pc7 P7 f7 o7 r7 G7 s7 ↦ ?_
    · rw [ite_eq_left hi, tg5.2 i hi, ← List.range_eq_range']
      exact (xorAll_congr (f := fun j ↦ accW (msgVal s eq j) i) (g := fun j ↦ msgW (ProverAsm.Model.Gkr.Vertical.messageTask s.values s.ones eq j) i) fun j _ ↦ accW_msg _ hi).trans (msgW_sum _ i _)
    · have f17 := f16.trans f7
      have o57 : OwnSame hold w4.dmem st6.data.dmem := fun x hx y hy ↦ (o6 y (P4.kept.own_stk H (P4.mem hx) hy)).trans (o5 y (P4.kept.own_stk H (P4.mem hx) hy))
      refine cont st7 σ7 lines4 pc7 P7 (A.keep ht (f17.mono (by decide)) (o13.trans (o4.trans (o57.trans o7))) hW hb) (fun o ho v h ↦ ?_) r7 G7 s7
      rcases ho with rfl | rfl | rfl <;> exact f17.word rfl (by decide) h
  · simp [xorAll]
  · have := Acc5.w4; simpa [xorAll] using this
  · have := Acc5.w9; simpa [xorAll] using this

end

end

#guard_axioms parallel_tree

end ProverAsm.Bus.X64.Products.Two
