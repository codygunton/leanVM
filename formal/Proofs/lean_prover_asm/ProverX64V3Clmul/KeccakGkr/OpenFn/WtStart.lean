module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.WtLoop
public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotRound
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Claim
import ProverAsm.Model.KeccakGkr.Open.Open
import ProverAsm.Bus.X64.FoldWindow.Inv
import ProverAsm.Heavy

/-!
# `open`: the slots' weights, from cut to cut (x86-64)

- `wt_start`: from `2497` to `2560`: the block of the weights, the words and the registers of the loop;
- `slicesCut_slots`: from `SlicesCut` at `2497` to `SlotCut 0` at `2748`, or to the refused allocation of the weights;
- **`slicesCut_return`**: from `SlicesCut` to `open`'s return.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize DuplexSpec addScalarStack)
open ProverAsm.Runtime.X64.GrowOneCopies (f192GrowOneSym)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldSpec)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr
open ProverAsm.Model.KeccakGkr.Stage
open ProverAsm.FieldE (F192 mul)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.KeccakGkr.Prove (drive inRange_of_lt vecBlock OpenKPost)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr

set_option Elab.async false

public section

/-! ## The specification's weights -/

/-- The inputs' weights, by the slot and the slice. -/
theorem inputsT_at (c : OCall) {t : Nat} (ht : t < 4096) : c.inputsT.getD t 0 = c.input.inputW (t / 64) (t % 64) := by
  have h : ∀ o < 64, ∀ z < 64, c.inputsT.getD (64 * o + z) 0 = c.input.inputW o z := by
    intro o ho z hz
    show (slotWeights (shapeOf c.P) c.cl 0 (shapeOf c.P).segments).getD (64 * o + z) 0 = _
    rw [slotWeights_getD _ _ _ _ (by rw [slotLog_shapeOf]; exact ho) hz, packVars_shapeOf, segments_shapeOf]
    show _ = LeanVM.Prover.KeccakGkr.slotWeightOf _ _ 0 _ o z
    rw [keccakSegments_eq]
    rfl
  have := h (t / 64) (by omega) (t % 64) (by omega)
  rwa [Nat.div_add_mod] at this

/-- The weight of entry `t` where the rounds over the slot start. -/
@[expose] def wt0 (c : OCall) (x : StepState) : Nat → E :=
  swF ((x.rows 1).getD 0 0) ((x.rows 1).getD 1 0) x.gamma (fun i ↦ c.inputsT.getD i 0) (fun i ↦ c.mv.ai.blockWeights.getD i 0) (fun i ↦ c.mv.ai.committedWeights.getD i 0)

/-- The first tables of the pairs, at one slot. -/
theorem fsts (W V : Nat → Nat → E) (o : Nat) :
    ((List.range 64).map fun z ↦ (Array.ofFn (n := 64) fun o ↦ W o.val z, Array.ofFn (n := 64) fun o ↦ V o.val z)).map (fun p ↦ p.1.getD o 0) = (List.range 64).map fun z ↦ (Array.ofFn (n := 64) fun o ↦ W o.val z).getD o 0 := by
  simp only [List.map_map, Function.comp_def]

/-- **The weights that the rounds over the slot start with** are the code's. -/
theorem slot0_weights (c : OCall) (x : StepState) (hi : InstanceAt c.input c.mv.ai) {N : Nat} (hN : N = 4096) : (c.slot0 x).slotWeights 64 = (Array.ofFn (n := N) fun t ↦ wt0 c x t.val).toList := by
  obtain ⟨W, hW⟩ : ∃ W : Nat → Nat → E, W = fun o z ↦ ((x.st.pairs.getD 0 (#[], #[])).1).getD 0 0 * c.input.inputW o z + ((x.st.pairs.getD 1 (#[], #[])).1).getD 0 0 * x.gamma * (c.input.committedW o z + x.gamma * c.input.blockW o z) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Nat → Nat → E, V = fun o z ↦ ((sliceTable c.input.col (c.input.P + 4) x.rs).getD o #[]).getD z 0 := ⟨_, rfl⟩
  have hp : (c.slot0 x).st.pairs = (List.range 64).map fun z ↦ (Array.ofFn (n := 64) fun o ↦ W o.val z, Array.ofFn (n := 64) fun o ↦ V o.val z) := by
    rw [hW, hV]
    rfl
  have h1 : (c.slot0 x).slotWeights 64 = (List.range 64).flatMap fun o ↦ (List.range 64).map fun z ↦ (Array.ofFn (n := 64) fun o ↦ W o.val z).getD o 0 := by
    unfold SlotState.slotWeights
    rw [hp]
    exact congrArg (fun f ↦ (List.range 64).flatMap f) (funext fun o ↦ fsts W V o)
  rw [h1]
  refine flat_eq (n := 64) (φ := fun o z ↦ (Array.ofFn (n := 64) fun o ↦ W o.val z).getD o 0) (by rw [Array.size_ofFn, hN]) fun o ho z hz ↦ ?_
  obtain ⟨w1, w2⟩ := hi.weights o ho z hz
  have ht : 64 * o + z < 4096 := by omega
  have hin := inputsT_at c ht
  rw [show (64 * o + z) / 64 = o by omega, show (64 * o + z) % 64 = z by omega] at hin
  rw [ofFn_getD ho, ofFn_getD (by omega)]
  unfold wt0 swF
  dsimp only
  rw [hin, w1, w2, hW]
  show ((x.st.pairs.getD 0 (#[], #[])).1).getD 0 0 * _ + ((x.st.pairs.getD 1 (#[], #[])).1).getD 0 0 * _ * _ = ((x.st.pairs.getD 1 (#[], #[])).1).getD 0 0 * _ * _ + ((x.st.pairs.getD 0 (#[], #[])).1).getD 0 0 * _
  ring

end

public section

section
variable [Host] {k S Sr : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState} {inP : BitVec 64} {x y g : E}

/-- **The block of the weights and the loop's start**: `2497` to `2560`. -/
theorem wt_start (hp : Placed openCode k) (he : OEntry c) (hra : RustAllocSpec c.rt Sr) (hSr : Fits c Sr) (w : Nat → E) (H : AtL k c lines bl sp pf pv σ 2497 st) (r13 : reg st.data .r13 = 4096#64) (r15 : reg st.data .r15 = 4096#64)
    (fw : FWs c st.data.dmem [(688, 4096#64), (680, inP), (80, (lE x).c0), (88, (lE x).c1), (184, (lE x).c2), (256, (lE y).c0), (264, (lE y).c1), (584, (lE y).c2), (752, (lE g).c0), (760, (lE g).c1), (768, (lE g).c2)]) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ out σ', SwIn k c lines bl sp pf pv σ' out inP x y g w st' 0 st' ∧ Stay c bl [(0, 16), (32, 48), (64, 80), (480, 496), (560, 576)] st.data.dmem st'.data.dmem ∧
      ∀ p ∈ swM, WordAt st'.data.dmem (c.l + BitVec.ofNat 64 p.1) 8 (p.2.eval (swR c st'.data x y g)).toNat) st := by
  refine H.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 2507)).toBitVec (known := []) (walkOk.ex okswA) trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial ⟨fw.get 0 rfl, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H (ours0 rfl) (l := rustAllocLabel) (j := 2507) rfl rfl
  have Y1 := W1.stay he H.run
  refine H1.rustAlloc (i := 2506) hra hSr hp he W1.reach (n := 98304) (al := 8) (by rw [W1.reg (v := .lit 98304) (by simp [toSwA]) rfl]; rfl) (by rw [W1.reg (v := .lit 8) (by simp [toSwA]) rfl]; rfl) ⟨3, rfl⟩ (by decide) call2506 (v := 8) (by decide) (kn := []) (fun _ _ ↦ trivial) okswErr
    fun s2 σ2 H2 hne _ K2 B2 hre ↦ ?_
  generalize hob : reg s2.data .rax = out at H2 hne
  have Y2 : Stay c bl [(0, 16)] s1.data.dmem s2.data.dmem := ⟨fun j hj ho ↦ K2.lst.frame j hj ho, B2⟩
  have f2 := Y2.fws (Y1.fws fw)
  obtain ⟨t1, t2, t3, t4⟩ := H2.run.red_tab he
  have hv : ∀ (f : Nat → BitVec 64) (b : Nat → BitVec 64) (m m' : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat) (ret : BitVec 64), ∀ g, 100 ≤ g → g < 109 → (VEnv m c.dc rs ro (slNv f b) ret).vars g = (VEnv m' c.dc [] [] (slNv (fun _ ↦ 0) b)).vars g := fun f b m m' rs ro ret g h1 h2 ↦ by
    rw [env_var, env_var]
    unfold slNv
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  refine H2.goW hp he [(addrOf ".LCPI227_0", 16)] (slNv (fun _ ↦ inP) (limbN (swEl (lE x) (lE y) (lE g) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩))) okswB ⟨rfl, trivial⟩ rfl ⟨t1, trivial⟩ (ap_ro (by simp))
    ⟨(K2.regs .r12 rfl).trans (W1.reg (v := .lit 4096) (by simp [toSwA]) rfl), (K2.regs .r15 rfl).trans (W1.sam r15 (by simp [toSwA, OpenFn.same])), trivial⟩
    ⟨t2, t3, f2.get 1 rfl, f2.get 2 rfl, f2.get 3 rfl, f2.get 4 rfl, f2.get 5 rfl, f2.get 6 rfl, f2.get 7 rfl, f2.get 8 rfl, f2.get 9 rfl, f2.get 10 rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial ⟨frAl_ok he, ?_, trivial⟩ ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s3 H3 W3 ↦ ?_, trivial⟩
  · show (BinOp.apply .and .W64 (addrOf ".LCPI227_0" + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, t4]
    decide
  · dsimp only
    simp only [ev_cmp, ev_bin, ev_reg, env_reg, ev_lit, and_self_ap, hob]
    intro h
    exact hne (by simpa [CmpOp.apply, low] using h)
  have Y3 := (W3.stay he H2.run).mono (bl' := bl) (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ h ↦ h)
  obtain ⟨S3, m3, h3⟩ := W3.raw
  have h3 := Bool.and_eq_true_iff.mp (show (nrm [] swV S3 && rT .r8 (redT [1] [2] 2) S3) = true from h3)
  have voV : ∀ p ∈ swV, ∀ s ∈ p.2, voS s = true := by decide +kernel
  have voM : ∀ p ∈ swM, voS p.2 = true := by decide +kernel
  have hr8 := rT_sound m3 rfl h3.2
  rw [den_redT _ _ (by decide), sumE_one, sumE_one] at hr8
  refine .done _ (.inl ⟨out, σ2, ⟨H3, ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩, W3.sam hob (by simp [toSwB, OpenFn.same]), W3.reg (v := .lit 16) (by simp [toSwB]) rfl, W3.reg (v := .var 0) (by simp [toSwB]) rfl, W3.reg (v := .lit 0) (by simp [toSwB]) rfl, hr8,
    W3.reg (v := .lit 4096) (by simp [toSwB]) rfl, W3.sam ((K2.regs .r13 rfl).trans (W1.sam r13 (by simp [toSwA, OpenFn.same]))) (by simp [toSwB, OpenFn.same]), W3.reg (v := .lit 4096) (by simp [toSwB]) rfl, fun p hp ↦ ?_, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    ((Y1.trans Y2).cover).trans Y3, fun p hp ↦ ?_⟩)
  · have h := nrm_lanes m3 h3.1 hp
    rwa [List.map_congr_left fun s hs ↦ voS_eval (hv _ _ _ s3.data _ _ _) (voV p hp s hs)] at h
  · unfold swR
    rw [← voS_eval (hv (fun _ ↦ inP) _ s2.data s3.data [(addrOf ".LCPI227_0", 16)] [1] 0) (voM p hp)]
    have hs : p ∈ swM.take 8 ++ swM.drop 8 := by rw [List.take_append_drop]; exact hp
    rcases List.mem_append.mp hs with h | h
    · exact W3.words (0, p.1, p.2) (List.mem_map_of_mem (f := fun p : Nat × Sym ↦ (0, p.1, p.2)) h)
    · have f3 := Y3.fws f2
      have h : p = (80, .var 100) ∨ p = (88, .var 101) := by simpa [swM] using h
      rcases h with rfl | rfl
      · exact f3.get 2 rfl
      · exact f3.get 3 rfl

end

section
variable [Host] {k S Sr : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {inP ptP slP : BitVec 64} {x : StepState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}

/-- **From the slices to the rounds over the slot.** -/
theorem slicesCut_slots (hp : Placed openCode k) (he : OEntry c) (hra : RustAllocSpec c.rt Sr) (hSr : Fits c Sr) (Q : SlicesCut c lines inP ptP slP x sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 2497)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ P σ', SlotCut c 0 lines P (c.slot0 x) sp pf pv σ' st'.data ∧ st'.pc = Host.addrOf (k + 2748)) st := by
  have B := Q.body
  have H : AtL k c lines ((inP, 98304) :: (ptP, 24 * c.nv) :: (slP, 98304) :: c.tabs) sp pf pv σ 2497 st := B.atL hpc
  obtain ⟨n9, n56⟩ := nv_lt he H.run (ptP := ptP) (by simp)
  have cap : ∀ b : BitVec 64 × Nat, vecBlock b ∈ c.tabs → 24 * b.2 < 2 ^ 56 := fun b hb ↦ (H.run.frame.2.2.1.2.2 _ (H.run.blocks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))).1).2.2.2.1
  have nat : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have c2 := cap c.mv.cb (by simp [OCall.tabs])
  have c3 := cap c.mv.bb (by simp [OCall.tabs])
  have hinst := he.facts.inst
  -- The words.
  have hg : EAt st.data.dmem (c.l + BitVec.ofNat 64 752) x.gamma := by
    have h := esF_of Q.gamma 0 (by simp)
    rw [of_eq, show c.l + BitVec.ofNat 64 (736 + 16) + BitVec.ofNat 64 (24 * 0) = c.l + BitVec.ofNat 64 752 from BitVec.add_zero _] at h
    exact h
  have fg := fws_of_eAt hg
  have fw : FWs c st.data.dmem ([(688, 4096#64), (680, inP), (80, (lE ((x.rows 1).getD 0 0)).c0), (88, (lE ((x.rows 1).getD 0 0)).c1), (184, (lE ((x.rows 1).getD 0 0)).c2), (256, (lE ((x.rows 1).getD 1 0)).c0), (264, (lE ((x.rows 1).getD 1 0)).c1),
      (584, (lE ((x.rows 1).getD 1 0)).c2), (752, (lE x.gamma).c0), (760, (lE x.gamma).c1), (768, (lE x.gamma).c2)]) :=
    .cons (fw_of Q.inLen rfl) (.cons (fw_of Q.wordsA.inPtr rfl) (.cons (fw_of Q.onInputs.1 rfl) (.cons (fw_of Q.onInputs.2.1 rfl) (.cons (fw_of Q.onInputs.2.2 rfl) (.cons (fw_of Q.onInstance.1 rfl) (.cons (fw_of Q.onInstance.2.1 rfl) (.cons (fw_of Q.onInstance.2.2 rfl) fg)))))))
  have fz : FWs c st.data.dmem ([(24, slP), (56, c.mv.cb.1), (144, c.mv.bb.1), (376, c.ps), (408, 4096#64), (664, 4096#64)] ++ Wen c inP ptP (slP, 4096)) := fun w hw ↦ by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fw_of Q.slPtr.1 rfl
    · exact fw_of Q.wordsC.cwPtr rfl
    · exact fw_of Q.wordsC.bwPtr rfl
    · exact fw_of Q.wordsA.ps rfl
    · exact fw_of Q.cwLen rfl
    · exact fw_of Q.bwLen rfl
    · exact fw_of Q.wordsA.ps rfl
    · exact fw_of Q.wordsA.out rfl
    · exact fw_of Q.wordsA.inCap rfl
    · exact fw_of Q.wordsA.inPtr rfl
    · exact fw_of Q.wordsA.lim rfl
    · exact fw_of Q.wordsC.cwPtr rfl
    · exact fw_of Q.wordsC.cwCap (nat (by omega))
    · exact fw_of Q.wordsC.bwPtr rfl
    · exact fw_of Q.wordsC.bwCap (nat (by omega))
    · exact fw_of Q.point.cap (nat (by omega))
    · exact fw_of Q.point.ptr rfl
    · exact fw_of Q.point.len (nat (by omega))
    · exact fw_of Q.slPtr.2 rfl
  -- The tables.
  have tab : ∀ {b : BitVec 64 × Nat} {xs : Array E} {a : BitVec 64}, vecBlock b ∈ c.tabs → xs.size = 4096 → ProverAsm.Statement.VecEAt (fun _ ↦ True) c.m0.dmem a xs.toList → WordAt c.m0.dmem a 8 b.2 → WordAt c.m0.dmem (a + 8#64) 8 b.1.toNat →
      4096 ≤ b.2 ∧ EsF st.data.dmem b.1 4096 fun i ↦ xs.getD i 0 := fun {b xs a} hb hx h1 h2 h3 ↦ by
    obtain ⟨-, v1, -, -, v2⟩ := vec_of h1 h2 h3
    rw [Array.length_toList, hx] at v1
    refine ⟨v1, fun i hi ↦ ?_⟩
    have e := v2 i (by rw [Array.length_toList, hx]; exact hi)
    rw [Array.getElem_toList] at e
    show EAt _ _ (xs.getD i 0)
    rw [show xs.getD i 0 = xs[i]'(by omega) by simp [Array.getD_eq_getD_getElem?, show i < xs.size by omega]]
    refine eAt_move e fun t ht ↦ ?_
    rw [Prove.add_add_ofNat]
    exact Q.held _ hb _ (inRange_of_lt _ (by show _ < 24 * b.2; omega))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a1, a2, a3, a4, a5, a6, -⟩ := he.pre
  obtain ⟨tc1, tc2⟩ := tab (b := c.mv.cb) (by simp [OCall.tabs]) hinst.sizes.1 a1 a2 (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; show WordAt _ (c.ia + BitVec.ofNat 64 24 + _) _ _; rw [Prove.add_add_ofNat]; exact a3)
  obtain ⟨tb1, tb2⟩ := tab (b := c.mv.bb) (by simp [OCall.tabs]) hinst.sizes.2 a4 a5 (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; show WordAt _ (c.ia + BitVec.ofNat 64 48 + _) _ _; rw [Prove.add_add_ofNat]; exact a6)
  have tin : EsF st.data.dmem inP 4096 fun i ↦ c.inputsT.getD i 0 := by
    have h := esF_of Q.inputs
    rw [Array.length_toList, show c.inputsT.size = 4096 from by show (slotWeights (shapeOf c.P) c.cl 0 (shapeOf c.P).segments).size = _; rw [size_slotWeights, slotLog_shapeOf]; rfl] at h
    exact h.congr fun i _ ↦ by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have T : SwTabs ((inP, 98304) :: (ptP, 24 * c.nv) :: (slP, 98304) :: c.tabs) (inP, 4096) c.mv.bb c.mv.cb (fun i ↦ c.inputsT.getD i 0) (fun i ↦ c.mv.ai.blockWeights.getD i 0) (fun i ↦ c.mv.ai.committedWeights.getD i 0) st.data.dmem :=
    ⟨List.mem_cons_self .., by simp [OCall.tabs], by simp [OCall.tabs], ⟨Nat.le_refl _, tb1, tc1⟩, tin, tb2, tc2⟩
  -- The run.
  refine bindR (wt_start hp he hra hSr (wt0 c x) H Q.r13 Q.r15 fw) fun s1 ⟨out, σ1, I, Y1, fM⟩ _ ↦ ?_
  have f1 := Y1.fws fz
  refine (wt_loop hp he (T.same Y1.bl) fM (f1.pick [0, 1, 2, 3, 4, 5] rfl) 4095 0 rfl I).mono fun s2 D ↦ .inl ⟨⟨inP, ptP, (slP, 4096), (out, 4096), (8#64, 0)⟩, σ1, ?_, D.at_.pc⟩
  have g0 : FWs c s1.data.dmem (Wen c inP ptP (slP, 4096)) := f1.pick [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] rfl
  have f2 := D.stay.fws g0
  have pm : (SlotPtrs.blocks ⟨inP, ptP, (slP, 4096), (out, 4096), (8#64, 0)⟩ c).Perm ((out, 98304) :: (inP, 98304) :: (ptP, 24 * c.nv) :: (slP, 98304) :: c.tabs) := List.perm_middle (l₁ := [(inP, 98304), (ptP, 24 * c.nv), (slP, 98304)])
  have H5 := D.at_.perm pm
  have hrs := Q.point.vals
  have hsz : ((c.slot0 x).slotSlices 64).length = 4096 := by simp [SlotState.slotSlices, OCall.slot0, OpenInput.slotStart, List.length_flatMap]
  have Yb := Y1.bl.trans D.stay.bl
  have nw : ∀ {b : Region} {n : Nat}, b ∈ (out, 98304) :: (inP, 98304) :: (ptP, 24 * c.nv) :: (slP, 98304) :: c.tabs → n ≤ b.2 → NoWrap b.1 n := fun {b n} hb hn ↦ Nat.le_trans (Nat.add_le_add_left hn _) (D.at_.run.block_reg he hb).2.2.1
  have hpl : x.rs.length = c.nv := ProverAsm.Model.KeccakGkr.Stage.openSteps_length Q.drive
  have FWof : ∀ {o v : Nat} {y : BitVec 64}, WordAt s2.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 y.toNat → y.toNat = v → FW c s2.data o v := fun h hy ↦ by rw [← hy]; unfold FW; rw [of_eq]; exact h
  exact {
    lt := by decide
    body := H5.body
    rax := D.rax
    rcx := D.rcx
    r12 := D.r12
    r13 := D.r13
    r14 := D.r14
    wordsA := ⟨FWof (f2.get 0 rfl) rfl, FWof (f2.get 1 rfl) rfl, FWof (f2.get 2 rfl) rfl, FWof (f2.get 3 rfl) rfl, FWof (f2.get 4 rfl) rfl⟩
    wordsC := ⟨FWof (f2.get 5 rfl) rfl, FWof (f2.get 6 rfl) (nat (by omega)), FWof (f2.get 7 rfl) rfl, FWof (f2.get 8 rfl) (nat (by omega))⟩
    stepPt := ⟨FWof (f2.get 9 rfl) (nat (by omega)), FWof (f2.get 10 rfl) rfl, FWof (f2.get 11 rfl) (nat (by omega)), ProverAsm.Bus.X64.FoldWindow.esAt_keep hrs fun i hi ↦ Yb (ptP, 24 * c.nv) (by simp) _ (inRange_of_lt _ (by have hi : i < 24 * x.rs.length := hi; rw [hpl] at hi; exact hi))⟩
    pos := FWof (D.ws.get 3 rfl) rfl
    slCap := FWof (f2.get 12 rfl) rfl
    point := ⟨FWof (D.ws.get 0 rfl) rfl, FWof (D.ws.get 1 rfl) rfl, FWof (D.ws.get 2 rfl) rfl⟩
    pointOk := ⟨(by decide : (8#64 : BitVec 64) ≠ 0), (by decide : (8#64 : BitVec 64).toNat % 8 = 0)⟩
    pointCap := ⟨Nat.le_refl _, by show 0 < 2 ^ 59; decide⟩
    caps := ⟨Nat.le_refl _, Nat.le_refl _⟩
    slices := ProverAsm.Bus.X64.FoldWindow.esAt_keep Q.slices fun i hi ↦ Yb (slP, 98304) (by simp) _ (inRange_of_lt _ (by have hi : i < 24 * ((c.slot0 x).slotSlices 64).length := hi; rw [hsz] at hi; exact hi))
    weights := by
      obtain ⟨N, hN⟩ : ∃ N, N = 4096 := ⟨_, rfl⟩
      show EsAt s2.data.dmem out ((c.slot0 x).slotWeights 64)
      rw [slot0_weights c x hinst hN]
      refine esAt_of (n := 4096) (by rw [Array.length_toList, Array.size_ofFn, hN]) (nw (b := (out, 98304)) (List.mem_cons_self ..) (Nat.le_refl _)) (D.new.congr fun i hi ↦ ?_)
      have e : ∀ f : Nat → E, f i = (Array.ofFn (n := N) fun t ↦ f t.val).toList.getD i 0 := fun f ↦ by
        rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?, ofFn_getD (by omega)]
      exact e _
    pointAt := ⟨by show NoWrap 8#64 (24 * 0); unfold NoWrap; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    drive := by
      show drive ((c.input.openSteps (c.input.P + 4)).bind _) c.sp c.pf = _
      rw [ProverX64V3Clmul.KeccakGkr.Prove.drive_bind, show drive (c.input.openSteps (c.input.P + 4)) c.sp c.pf = _ from Q.drive]
      rfl }

/-- **From the slices to the return**: `OpenKPost`, or an allocation was refused. -/
theorem slicesCut_return {SL Sa Sg Sf : Nat} (hp : Placed openCode k) (L : Lib c SL) (he : OEntry c) (hra : RustAllocSpec c.rt Sr) (hSr : Fits c Sr) (hadd : AddScalarAt c.rt Sa) (hSa : Fits c (addScalarStack Sa)) (hdup : DuplexSpec)
    (hg : GrowOneAbortFor f192GrowOneSym 24 8 c.rt Sg) (hSg : Fits c Sg) (hf : ∀ σ T cp tab ch, FoldSpec c.rt Sf σ T cp tab ch) (hSf : Fits c (Sf + 400)) (h8 : 8 ≤ Sf) (Q : SlicesCut c lines inP ptP slP x sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 2497)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧ OpenKPost c.rt c.N c.σ c.X c.lines c.shape c.col c.cl c.mv c.sp c.pf c.os c.h c.m0 st'.data) st :=
  bindR (slicesCut_slots hp he hra hSr Q hpc) fun _ ⟨_, _, Q1, p1⟩ _ ↦ bindR (slots_run hp L he hadd hSa hdup hg hSg hf hSf h8 5 rfl Q1 p1) fun _ ⟨_, _, _, _, _, _, Q2, p2⟩ _ ↦ slotsCut_return hp L hadd hSa hra hSr he Q2 p2

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slicesCut_slots
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slicesCut_return
