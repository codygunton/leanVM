module

public import ProverAsm.Bus.X64.Products.Two.Job
public import ProverAsm.Bus.X64.Products.Two.ParCuts
public import ProverAsm.Bus.X64.Products.Two.Par
public import ProverAsm.Bus.X64.Products.Slots.Sum
public import ProverAsm.Bus.X64.Products.Kit.PathLone
import ProverAsm.Bus.X64.Products.Two.VmsgOk
public import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Kit.PathSite
import ProverAsm.Bus.X64.Products.Kit.Jobs
import ProverAsm.Bus.X64.Products.Kit.SiteEntry
import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Slots.Contract
import ProverAsm.Runtime.X64.NoStop
import ProverAsm.Runtime.Hole
import ProverAsm.Heavy

/-!
# The dispatch of the first messages

`msg_disp`: from 3524, where `IN_TASK` is set, over the job to its end at 3651, where the byte is still set: by the pool with two threads or more (`vmsgSite`), by the trampoline itself with one. Then the slots' values add up
to the tasks' messages, and no slot has another tag than `0` and `1`.
-/

namespace ProverAsm.Bus.X64.Products.Two

open ProverAsm.Statement.TranscriptTier (VecHdr)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Runtime.X64.DispSite
open ProverAsm.Model.Gkr (SplitEq Msg add4)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The tasks' messages, as the job's contract takes them. -/
def msgVal (s : Layer) (eq : SplitEq) (i : Nat) : List E := List.ofFn (ProverAsm.Model.Gkr.Vertical.messageTask s.values s.ones eq i)

/-- **The slots in the memory `d` hold the `N` tasks' messages**, in parts. -/
def SlotsHold (m0 : MachineData) (q : BitVec 64) (T : Nat) (s : Layer) (eq : SplitEq) (N : Nat) (d : DataMem) : Prop :=
  TagsOk (msgView m0 q T) d ∧ ∀ w < 12, xorAll (slotWord (msgView m0 q T) d w) (List.range T) = xorAll (fun j ↦ accW (msgVal s eq j) w) (List.range' 0 N)

end

public section

/-- From empty slots, over the job's claims. -/
theorem slots_hold {m0 : MachineData} {q : BitVec 64} {T N : Nat} {s : Layer} {eq : SplitEq} {cs : List Claim} {d d' : DataMem} (hw : q.toNat + 128 * T < 2 ^ 64) (hc : Tiles T 0 N cs) (h0 : ∀ w < T, WordAt d (off q (128 * w)) 8 0)
    (hd : ∀ x, (msgView m0 q T).Slots x → d'.get? x = (runClaims (slotJobEff (msgView m0 q T) (msgVal s eq) fun _ d ↦ d) cs d).get? x) : SlotsHold m0 q T s eq N d' := by
  have hv : ∀ j, (msgVal s eq j).length = 4 := fun j ↦ List.length_ofFn
  have t0 : TagsOk (msgView m0 q T) d := fun w hw' ↦ .inl (h0 w hw').2
  obtain ⟨t1, k1⟩ := slots_sum (y := msgView m0 q T) (by decide : 8 + 24 * 4 ≤ 128) hw hv hc (Nat.zero_le _) t0
  have sl : ∀ {w : Nat}, w < T → ∀ x, InRange ((msgView m0 q T).slot w) (8 + 24 * 4) x → d'.get? x = (runClaims (slotJobEff (msgView m0 q T) (msgVal s eq) fun _ d ↦ d) cs d).get? x := fun hw' x hx ↦
    hd x (SlotView.slotB_in (y := msgView m0 q T) (by decide : 8 + 24 * 4 ≤ 128) hw' hx)
  refine ⟨fun w hw' ↦ ?_, fun w hw12 ↦ ?_⟩
  · rw [wordOf_congr fun i hi ↦ sl hw' _ (inRange_lt' (by omega))]
    exact t1 w hw'
  · rw [xorAll_congr fun w' hw' ↦ show slotWord (msgView m0 q T) d' w w' = slotWord (msgView m0 q T) (runClaims (slotJobEff (msgView m0 q T) (msgVal s eq) fun _ d ↦ d) cs d) w w' by
      rw [slotWord, slotWord, SlotView.vals_congr fun p hp ↦ sl (List.mem_range.mp hw') p hp]]
    refine (k1 w hw12).trans ?_
    rw [xorAll_zero (f := slotWord (msgView m0 q T) d w) fun w' hw' ↦ ?_]
    · exact BitVec.zero_xor
    · have e : wordOf d ((msgView m0 q T).slot w') 8 = 0 := (h0 w' (List.mem_range.mp hw')).2
      rw [slotWord, accW_vals _ _ _ (show w < 3 * 4 from hw12), e]
      rfl

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {W : EqBufs} {eq : SplitEq} {b : TreeBufs} {s : Layer}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "it" => tb + addrOf inTaskDtpoffLabel

set_option maxHeartbeats 2000000 in
/-- **The dispatch of `vertical::message`**, from the store that sets `IN_TASK`. -/
theorem msg_disp (H : Home') (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k) (hT : TablesAt m0 S productsRodata) (hVt : VtablesAt m0.dmem gkrVtables)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hrun : VMessageRunIn rt Sd cell) (hjob : VMessageJobSpec rt Sd sc.off cell) (hbud : rt.budget ≤ Sd + drainFrame) (hSd : Sd + drainFrame + 3192 ≤ S)
    (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {q : BitVec 64} (hq : (q, 128 * T) ∈ l1 ++ l2) (hh : (q, 128 * T) ∉ hold) (hpc : st.pc = Host.addrOf (k + 3524)) (rax : reg st.data .rax = it)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (((s.values.size + 63) / 64 + 31) / 32)) (h2 : 2 ≤ ((s.values.size + 63) / 64 + 31) / 32) (V : ViewAt m0 q T st.data)
    (env : Reads (TaskIn m0 hold (vIn 1728)) (fun d ↦ VMessageEnvAt (TaskIn m0 hold (vIn 1728)) d (gf m0 1728) s.values s.ones eq) st.data.dmem) (C : Cleared st.data.dmem q T)
    (hw : 24 * s.values.size < 2 ^ 63) (hf : EqFits eq ((s.values.size + 63) / 64)) (hl : LoFits eq ((s.values.size + 63) / 64)) (hso : ProverAsm.Model.Gkr.Sorted s.ones) (hs : Reaches s0 st)
    (cont : ∀ st1 u σ1 lines1, st1.pc = Host.addrOf (k + 3651) → Twin it st1.data u → (st1.data.dmem.get? it).isSome → Path' LoopW.wr hold h0 lines1 (depth m0) l1 l2 σ1 pv sp bytes u → FrSame m0 [(40, 64), (160, 168)] st.data.dmem u.dmem →
      OwnSame hold st.data.dmem u.dmem → reg st1.data .rbx = reg st.data .rbx → reg st1.data .r14 = reg st.data .r14 → SlotsHold m0 q T s eq (((s.values.size + 63) / 64 + 31) / 32) u.dmem → Reaches s0 st1 → Eventually (step1 Host.exe) Q st1) :
    Eventually (step1 Host.exe) Q st := by
  have hdp := H.depth
  have k0 := P.kept
  have hroom := H.room
  generalize hN : ((s.values.size + 63) / 64 + 31) / 32 = N at h12 h2 cont
  have hN62 : N < 2 ^ 62 := by omega
  have mid : (q, 128 * T) ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hq).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have sT := task_seen H k0
  have tw0 : Twin it st.data st.data := ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, by
    have h := k0.inTask.byte (i := 0) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h⟩
  have it1 : (st.data.dmem.get? it).isSome := by rw [tw0.zero]; rfl
  obtain ⟨p, e, hTe, h1, sTopo, w0, w1, w2⟩ := topo_at H k0
  obtain ⟨R, O, G⟩ := jobRo_at hC
  have mv : (vmsgSite.vt, trampoline 3) ∈ gkrVtables := by decide +kernel
  have VT := siteHome_of hC mv
  let vs : List (BitVec 64) := [it, addrOf topologyLabel] ++ List.replicate 10 0 ++ [BitVec.ofNat 64 p, BitVec.ofNat 64 e, 0, BitVec.ofNat 64 N]
  have hrs : LoopW.enter.regions (ghosts m0 vs) = frameReg m0 :: (it, 1) :: [(addrOf topologyLabel, 20)] := rfl
  have b1 : (LoopW.enter.envAt k (ghosts m0 vs) st.data).base 1 = it := base_at (i := 0) hrs rfl
  have b2 : (LoopW.enter.envAt k (ghosts m0 vs) st.data).base 2 = addrOf topologyLabel := base_at (i := 1) hrs rfl
  have hfew : T < 2 ^ 56 := hC.threads
  have vT : (Sym.bin .add .W64 (.var 31) (.var 30)).eval (LoopW.enter.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 T := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 p) = _
    rw [Lin.add_apply, ← BitVec.ofNat_add, hTe, Nat.add_comm]
  have v33 : (Sym.var 33).eval (LoopW.enter.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 N := rfl
  have vone : ∀ {b : Bool}, (SBool.or (.cmp .ult .W64 (.bin .add .W64 (.var 31) (.var 30)) (.lit 1)) (.cmp .eq .W64 (.bin .add .W64 (.var 31) (.var 30)) (.lit 1))).eval (LoopW.enter.envAt k (ghosts m0 vs) st.data) = b → b = decide (T ≤ 1) :=
    fun h ↦ leC_eval vT (by omega) (by decide) h
  have hNt : ((s.values.size + 63) / 64 + ProverAsm.Model.Gkr.Vertical.TASK - 1) / ProverAsm.Model.Gkr.Vertical.TASK = N := hN
  -- The job at the twin `m'` of a state `s'` after the store.
  have good : ∀ {f' : Nat} {m' : MachineData} {s' : MachineData}, 8 ≤ f' → f' ≤ S → KeptAt rt S σ T pool wp tb cell sc f' (taken g) (g.regions m0) m0 σ' lines (l1 ++ pv.block 1 ++ l2) m' → FrSame m0 [] st.data.dmem m'.dmem →
      (∀ x, ¬ scratchRet m0 S x → m'.dmem.get? x = st.data.dmem.get? x) → TaskStep it m' s' →
      (msgView m0 q T).Good (fun d ↦ VMessageEnvAt (TaskIn m0 hold (vIn 1728)) d (gf m0 1728) s.values s.ones eq) (TaskIn m0 hold (vIn 1728)) (fun _ ↦ False) s'.dmem ∧ Cleared s'.dmem q T := fun {f' m' s'} h8 hfS k1 f1 q1 hst ↦ by
    have V1 : ViewAt m0 q T m' := ⟨⟨f1.word rfl (by decide) V.data.1, f1.word rfl (by decide) V.data.2⟩, ⟨f1.word rfl (by decide) V.slots.1, f1.word rfl (by decide) V.slots.2.1, f1.word rfl (by decide) V.slots.2.2⟩, f1.word rfl (by decide) V.rc⟩
    have E1 : Reads (TaskIn m0 hold (vIn 1728)) (fun d ↦ VMessageEnvAt (TaskIn m0 hold (vIn 1728)) d (gf m0 1728) s.values s.ones eq) m'.dmem := fun d hd ↦ env d fun x hx ↦ (hd x hx).trans <| by
      rcases hx with ⟨b, hb, hx⟩ | ⟨r, hr, hx⟩
      · exact q1 x (k0.own_stk H (P.mem hb) hx)
      · obtain ⟨i, hi, rfl, -, -⟩ := gf_in hx ((by decide : ∀ r ∈ vIn 1728, r.1 + r.2 ≤ 3072) r hr)
        exact f1 i (by omega) fun _ h ↦ nomatch h
    refine ⟨job_good (Sd := Sd) H k1 (by omega) h8 hfS R hT hC.workerId.1 hst mid (fun b hb ↦ P.mem hb) hh V1 E1, fun w hw' ↦ (C w hw').of_agree fun i hi ↦ ?_⟩
    have hx : InRange q (128 * T) (off q (128 * w) + BitVec.ofNat 64 i) := slots_sub (o := 128 * w) (n := 8) (by omega) _ (inRange_lt' hi)
    exact (hst.same _ (k1.mine H (by omega) (.inr (.inr ⟨_, mid, hx⟩))).2.2.2.2).trans (q1 _ (k0.own_stk H mid hx))
  have hwq : q.toNat + 128 * T < 2 ^ 64 := (own_live k0 mid).2.2.2.2.2
  refine task_walk H k0 tw0 it1 hp LoopW.enter_ok (v := 1) (by decide +kernel) (by decide) ⟨rfl, rfl, rfl⟩ hrs (fun r hr ↦ ?_) (List.pairwise_singleton _ _) hpc (fun x hx ↦ ?_) (fun w hw' ↦ ?_) (fun x hx ↦ ?_) hs
    ⟨fun st1 _ c1 _ _ ↦ ?_, fun st1 _ c1 _ _ ↦ ?_, fun st1 p1 c1 s1 hlv ↦ ?_, fun st1 p1 c1 s1 hlv ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hr]
    exact ⟨sTopo, fun hx ↦ (H.task_shared VT.reads) (.inl (.inr (.inl hx)))⟩
  · simp only [LoopW.enter, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (k0.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · refine rax.trans ?_
      refine Eq.trans ?_ (ptr_eval 1 0).symm
      rw [b1, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    · exact h12
  · simp only [LoopW.enter, LoopW.topoR, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> simp only [b2]
    · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact .ofNat w0
    · exact .ofNat w1
    · exact ByteWord.of w2 rfl
  · simp only [LoopW.enter, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]
    exact b2
  · -- There are two tasks.
    exfalso
    have h : CmpOp.ult.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 2) = true := c1.1
    have := of_decide_eq_true (cmp_ult (by omega) (by decide) h).symm
    omega
  · exfalso
    have := of_decide_eq_true (zeroS_eval v33 (by omega) c1.1).symm
    omega
  · -- One thread: the trampoline runs all tasks.
    have hT1 : T = 1 := by have := of_decide_eq_true (vone c1.1).symm; omega
    obtain ⟨r1, -, i1, z1⟩ := hlv rfl
    obtain ⟨adi, asi, adx, -, a3, abp, a13, a14, -⟩ := r1
    have iso : (st1.data.dmem.get? it).isSome := by rw [i1]; rfl
    have tw := zeroTwin_twin it st1.data
    obtain ⟨k1, f1, q1⟩ := z1 _ tw
    replace k1 : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) (taken g) (g.regions m0) m0 σ' lines (l1 ++ pv.block 1 ++ l2) (zeroTwin it st1.data) := k1
    have P1 := P.twin H (psIn g m0) k1 ((tw.regs _).trans abp) ((tw.regs _).trans a13) f1 rfl q1
    have hst := (tw.step iso).1
    obtain ⟨G1, C1⟩ := good (f' := depth m0 + 8) (by omega) (by omega) k1 f1 q1 hst
    have hS : Sd + drainFrame + 8 + depth m0 ≤ S := by omega
    have spec := hjob (msgView m0 q T) (addrOf vmsgSite.vt) s.values s.ones eq (TaskIn m0 hold (vIn 1728)) rfl rfl hw hf hso hl sc.tbs
    rw [hNt] at spec
    have own1 : ∀ {x}, ((msgView m0 q T).Slots x ∨ (∃ w ∈ (msgView m0 q T).words, InRange w.1 8 x) ∨ TaskIn m0 hold (vIn 1728) x) → Mine S (Kit.written g m0) (l1 ++ pv.block 1 ++ l2) m0 x ∧ ¬ scratchRet (zeroTwin it st1.data) Sd x := fun {x} hx ↦ by
      obtain ⟨u1, u2, -⟩ := job_mine (Sd := Sd) H k1 hS mid (fun b hb ↦ P.mem hb) hx
      refine ⟨u1, fun hy ↦ u2 ?_⟩
      have e0 : (rspOf (zeroTwin it st1.data)).toNat = (rspOf m0).toNat - (depth m0 + 8) := by rw [k1.rsp]; exact H.sub (by omega)
      have e1 : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
      have e2 := H.rsp
      have e3 : (rspOf (zeroTwin it st1.data) - BitVec.ofNat 64 Sd).toNat = (rspOf m0).toNat - (depth m0 + 8) - Sd := by
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e0]
      unfold scratchRet at hy
      rw [inRange_iff (by rw [e3]; omega), e3] at hy
      omega
    have offM : ∀ {x}, Mine S (Kit.written g m0) (l1 ++ pv.block 1 ++ l2) m0 x → OffRt σ' T sc.tbs sc.off lines x := fun {x} hx ↦ by
      obtain ⟨u1, u2, u3, -, -⟩ := k1.mine H (by omega) hx
      exact ⟨fun hy ↦ u2 (.inl hy), fun l hl i hi hy ↦ u3 l hl i hi (BarFix.one hy).symm, fun i hi hy ↦ hy.elim (fun hy ↦ u1 (.inr (.inr ⟨i, hi, hy⟩))) fun hy ↦ u2 (.inr (.inr ⟨i, hi, hy⟩))⟩
    have offR : ∀ {x}, InRegions jobRo x → ¬ scratchRet (zeroTwin it st1.data) Sd x ∧ OffRt σ' T sc.tbs sc.off lines x := fun {x} hx ↦ by
      obtain ⟨-, -, u3, u4, -, u6⟩ := R.now H k1 hx
      refine ⟨fun hy ↦ u6 (stk_ret H (k1.callee_ret H (by omega) (show Sd + (depth m0 + 8) ≤ S by omega) hy)), u3, fun l hl i hi hy ↦ ?_, fun i hi hy ↦ u4 (hy.elim (fun hy ↦ cell_region (sc := { sc with lines := lines }) hi hy) fun hy ↦ line_region (sc := { sc with lines := lines }) hi hy)⟩
      obtain ⟨r, hr, hx⟩ := hx
      exact G r hr l hl i hi (by rwa [BarFix.one hy])
    have offC : ∀ {x}, InRange cell 8 x → ¬ scratchRet (zeroTwin it st1.data) Sd x ∧ OffRt σ' T sc.tbs sc.off lines x := fun {x} hx ↦ by
      have hx' : DispatchReads pool wp T cell m0.dmem x := .inr (.inr (.inr (.inl hx)))
      obtain ⟨u1, u2, u3⟩ := H.shared x (.inl hx')
      have hp0 := H.poolByte (.inl hx')
      have nrt : ¬ RtMem σ' T lines (zeroTwin it st1.data).dmem x := fun hy ↦ (k1.back hy).elim hp0.2.1 fun hy ↦ hp0.2.2 (inr_reg hy)
      refine ⟨fun hy ↦ u1 (stk_ret H (k1.callee_ret H (by omega) (show Sd + (depth m0 + 8) ≤ S by omega) hy)), fun hy ↦ nrt (.inl hy), H.got x (.inl hx'), fun i hi hy ↦ hy.elim (fun hy ↦ u3 (inl_reg (cell_region hi hy))) fun hy ↦ nrt (.inr (.inr ⟨i, hi, hy⟩))⟩
    have hInv := G1
    obtain ⟨g1, g2, g3, g4, g5⟩ := hInv
    have bd : ∀ {c : Claim}, c.worker < T → ∀ (d : DataMem) x, ¬ (msgView m0 q T).Slots x → ((msgView m0 q T).slotEff (msgVal s eq) c (loopEff (fun _ d ↦ d) c d)).get? x = d.get? x := fun {c} hc d x hx ↦ by
      have e : (msgView m0 q T).slotEff (msgVal s eq) c (loopEff (fun _ d ↦ d) c d) = (msgView m0 q T).slotEff (msgVal s eq) c d := slotJobEff_none c d
      rw [e]
      exact SlotView.slotEff_same (by decide : 8 + 24 * 4 < 2 ^ 64) _ _ _ fun hy ↦ hx (SlotView.slotB_in (y := msgView m0 q T) (by decide : 8 + 24 * 4 ≤ 128) hc hy)
    refine (eventually_reaches (P1.lone H (psIn g m0) hop VT hT1 (by omega) tw iso spec (p1 _ rfl).1 (adi.trans (frame_ptr H hrs 992)) (by rw [asi]; rfl) (by rw [adx, v33, BitVec.toNat_ofNat]; show N % 2 ^ 64 = N; omega) (show 0 < N by omega)
      ⟨g1, g2, g3, fun x hx ↦ g4 x (hx.elim (fun hx ↦ .inr (.inr (.inr hx))) fun hx ↦ .inr (.inr (.inl hx))), fun _ h ↦ h.elim, fun x hx ↦ hst.kept x (k1.mine_map H (own1 (.inr (.inr (hx.resolve_right id)))).1)⟩ (fun x hx ↦ ?_) (Wr := (msgView m0 q T).Slots)
      (fun x hx ↦ bd (show 0 < T by omega) _ x hx) hq hh fun _ hx ↦ hx)).bind fun st2 ⟨⟨e1, e2, e3, e4, σ1, lines1, e5⟩, hr2⟩ ↦ ?_
    · rcases hx with (hx | hx | hx | hx) | hx | hx | hx
      · have := own1 (.inl hx); exact ⟨this.2, offM this.1⟩
      · have := own1 (.inr (.inl hx)); exact ⟨this.2, offM this.1⟩
      · exact offR ⟨(addrOf tlsIndex, 16), List.mem_append_right _ (List.mem_singleton.mpr rfl), hx⟩
      · exact offC hx
      · obtain ⟨r, hr, hx⟩ := hx
        exact offR ⟨r, List.mem_append_left _ hr, hx⟩
      · have := own1 (.inr (.inr hx)); exact ⟨this.2, offM this.1⟩
      · exact hx.elim
    have tw2 := zeroTwin_twin it st2.data
    obtain ⟨P2, f2, o2⟩ := e5 _ tw2
    have o1 : OwnSame hold st.data.dmem (zeroTwin it st1.data).dmem := fun x hx y hy ↦ q1 y (k0.own_stk H (P.mem hx) hy)
    have hti : Tiles T 0 N [⟨0, N, 0⟩] := ⟨rfl, by show 0 < N; omega, Nat.le_refl _, by show 0 < T; omega, Nat.le_refl _⟩
    have hho := slots_hold (d := st1.data.dmem) (d' := (zeroTwin it st2.data).dmem) hwq hti C1 fun x hx ↦ by
      obtain ⟨m1, m2⟩ := own1 (x := x) (.inl hx)
      exact (tw2.same x (k1.mine H (by omega) m1).2.2.2.2).trans (e4 x m1 fun hy ↦ m2 (by unfold scratch InRange at hy; unfold scratchRet InRange; omega))
    exact cont st2 _ σ1 lines1 (e1.trans (p1 _ rfl).2) tw2 e3 P2 ((f1.trans f2).mono (by decide)) (o1.trans o2) ((e2 .rbx rfl).trans a3) ((e2 .r14 rfl).trans a14) hho (s1.trans hr2)
  · -- The pool.
    have hT2 : 2 ≤ T := by have := of_decide_eq_false (vone c1.1).symm; omega
    obtain ⟨r1, -, i1, z1⟩ := hlv rfl
    obtain ⟨a12, a3, abp, a13, a14, -⟩ := r1
    have iso : (st1.data.dmem.get? it).isSome := by rw [i1]; rfl
    have tw := zeroTwin_twin it st1.data
    obtain ⟨k1, f1, q1⟩ := z1 _ tw
    replace k1 : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines (l1 ++ pv.block 1 ++ l2) (zeroTwin it st1.data) := k1
    have P1 := P.twin H (psIn g m0) k1 ((tw.regs _).trans abp) ((tw.regs _).trans a13) f1 rfl q1
    have hst := (tw.step iso).1
    obtain ⟨G1, C1⟩ := good (f' := depth m0) (by omega) (by omega) k1 f1 q1 hst
    have hS : Sd + drainFrame + 8 + depth m0 ≤ S := by omega
    have pt := k1.pt H (C := vmsgSite) VT hT2 hS rfl rfl hst
    have hhu : HoleUnmapped st1.data.dmem := HoleUnmapped.of_sameOutside (HoleUnmapped.of_kept hC.hole k1.hole) hst.same fun x hx ↦ by
      subst hx
      exact (tw.step iso).2.kept _ iso
    have run : SlotRunIn rt Sd cell 3 (msgView m0 q T) (addrOf vmsgSite.vt) N (fun d ↦ VMessageEnvAt (TaskIn m0 hold (vIn 1728)) d (gf m0 1728) s.values s.ones eq) (TaskIn m0 hold (vIn 1728)) (msgVal s eq) (fun _ d ↦ d) (fun _ ↦ [])
        (fun _ ↦ False) := by
      have run := hrun (msgView m0 q T) (addrOf vmsgSite.vt) s.values s.ones eq (TaskIn m0 hold (vIn 1728)) rfl rfl hw hf hso hl
      rw [hNt] at run
      exact run
    have hent : VtableSlotAt (topOf m0 (zeroTwin it st1.data)).dmem (addrOf vmsgSite.vt) vtableCall (Kraken.label! (trampoline 3)) :=
      ⟨VT.ro.word H k1 (r := (addrOf vmsgSite.vt, vtableCall + 8)) (o := vtableCall) (List.mem_singleton_self _) (Nat.le_refl _) (hVt _ mv).1, (hVt _ mv).2⟩
    have hnw : ∀ w < T, NoWrap (sc.tbs w + addrOf workerIdDtpoffLabel) 8 := fun w hw' ↦ by
      by_cases h0 : w = 0
      · subst h0
        have := H.ready.1.2.2.2.2
        rw [← this.1]
        exact this.2.1
      · exact (H.start hT2).2.1.2 w (by omega) hw'
    have hdat : (msgView m0 q T).data = gf m0 0 + BitVec.ofNat 64 vmsgSite.env := by show gf m0 992 = gf m0 0 + BitVec.ofNat 64 992; rw [← gf_add, Nat.zero_add]
    have jt := slots_job (C := vmsgSite) (y := msgView m0 q T) (i := 3) (tasks := N) (val := msgVal s eq) (stop := fun _ ↦ False) (sc := { sc with lines := lines }) (σ0 := σ') (mE := topOf m0 (zeroTwin it st1.data)) (F := gf m0 0) (S := 3072 + (Sd + drainFrame + 8)) (l := lines)
      (σ := σ') hd run (outsOk_none _ _ _ _ fun _ ↦ List.length_ofFn) (fun _ _ _ _ _ _ h ↦ absurd h.choose_spec.1 List.not_mem_nil) G1 hhu hnw (show 0 < T by omega) (show 0 < N by omega) hN62
      hdat hent (by show N = (reg st1.data .r12).toNat; rw [a12, v33, BitVec.toNat_ofNat]; omega) (job_byte H k1 k1 hS R O G hst mid fun b hb ↦ P.mem hb) fun x hx ↦ own_free H k1 VT hT2 hS mid (hx.resolve_right id)
    have hsp : rspOf st1.data = gf m0 0 := tw.rsp.symm.trans (k1.rsp.trans H.gf0.symm)
    refine (eventually_reaches (site_to (stop := fun _ ↦ False) vmsgSite_ok hp pt (p1 _ rfl) hsp (tw.df.symm.trans k1.df) hbud stopsOk_none jt)).bind fun st2 ⟨hx, hr2⟩ ↦ ?_
    obtain ⟨σ1, lines1, E⟩ := hx.resolve_left id
    obtain ⟨t1, t2, t3, -⟩ := task_off H k1 VT (by omega)
    have iso2 : (st2.data.dmem.get? it).isSome := E.kept _ (fun hx ↦ hx.elim t2 fun hx ↦ hx.elim (not_none_of_some iso) fun ⟨i, hi, hx⟩ ↦ t3 (line_region (sc := { sc with lines := lines }) hi hx)) iso
    have tw2 := zeroTwin_twin it st2.data
    obtain ⟨P2, f2, o2⟩ := P1.site H (psIn g m0) hop VT vmsgSite_ok hT2 hS rfl (by simp [vmsgSite]) (by simp [vmsgSite]) hst ⟨(tw.regs _).symm, (tw.regs _).symm⟩ E (tw2.step iso2).2 tw2.word tw2.rsp (tw2.df.trans E.df) ⟨tw2.regs _, tw2.regs _⟩ hq hh (fun x hx ↦ hx.resolve_right id) (by decide)
    obtain ⟨cs, d, hti, hd1, hd2⟩ := slots_ran (y := msgView m0 q T) (inputs := TaskIn m0 hold (vIn 1728)) (W := fun _ ↦ False) (out := fun _ d ↦ d) E
    have o1 : OwnSame hold st.data.dmem (zeroTwin it st1.data).dmem := fun x hx y hy ↦ q1 y (k0.own_stk H (P.mem hx) hy)
    have hho := slots_hold (d := d) (d' := (zeroTwin it st2.data).dmem) hwq hti (fun w hw' ↦ (C1 w hw').of_agree fun i hi ↦ hd1 _ (.inl (show InRange q (128 * T) _ from slots_sub (o := 128 * w) (n := 8) (by omega) _ (inRange_lt' hi)))) fun x hx ↦
      (tw2.same x (k1.mine H (by omega) (.inr (.inr ⟨_, mid, hx⟩))).2.2.2.2).trans (hd2 x (.inl hx))
    refine cont st2 _ σ1 lines1 E.pc tw2 iso2 P2 ((f1.trans f2).mono (by decide)) (o1.trans fun x hx ↦ o2 x (P.mem hx) fun e ↦ hh (e ▸ hx)) ?_ ?_ hho (s1.trans hr2)
    · exact (E.regs (.rbx, .wsav 40 0) (by simp [vmsgSite])).trans a3
    · exact (E.regs (.r14, .sav 56) (by simp [vmsgSite])).trans a14

end

end

#guard_axioms msg_disp

end ProverAsm.Bus.X64.Products.Two
