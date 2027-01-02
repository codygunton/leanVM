module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SumRun

/-!
# `prove_layer`: from the workers' sums to their total (x86-64)

`sums_total`: from `At741` to directive `883` (`At883`): a block has the xor of all workers' sums, and the slots and their blocks are freed; or the `calloc` of that block was refused.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.FieldE (F192Unreduced)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Layer.Buckets
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The sums of the worker `w` after the claims `cs`. -/
def slotV (E : PartEnv) (M : PartModel) (cs : List Claim) (w : Nat) : ℕ → F192Unreduced := (partSlot E M).val (cs.filter (·.worker == w))

/-- **At `883`**: the total `V` of the sums is in the block `tot`. -/
structure At883 [Host] (k : Nat) (c : LCall) (P d : Nat) (rounds wt ob sb q tot : BitVec 64) (V : ℕ → F192Unreduced) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (st : MachineState) : Prop where
  at_ : AtL k c lines ((tot, 73728) :: blG c P rounds wt ob sb) c.sp c.pf c.h.proof σc 883 st
  words : FWs c st.data.dmem (Wsm c P rounds wt ob sb q)
  r15 : reg st.data .r15 = tot
  rounds : RoundsAt d st.data.dmem rounds
  total : Arr 8 st.data.dmem tot 9216 (uW V)

end

public section

/-- A zeroed block's words of eight bytes. -/
theorem arr_zero8 {d : DataMem} {b : BitVec 64} {m n : Nat} (h : BytesAt d b (List.replicate m 0)) (hn : 8 * n ≤ m) : Arr 8 d b n fun _ ↦ 0 := fun i hi ↦ by
  refine wordAt_of_digits (show 0 < 256 ^ 8 by decide) fun t ht ↦ ?_
  have := h (8 * i + t) (by rw [List.length_replicate]; omega)
  rw [Prove.add_add_ofNat, this, List.getElem_replicate]
  simp

/-- Some words of a list, by their places. -/
theorem FWs.pick {c : LCall} {d : DataMem} {ws ws' : List (Nat × BitVec 64)} (h : FWs c d ws) (is : List Nat) (e : is.map (fun i ↦ ws[i]?) = ws'.map some) : FWs c d ws' := fun p hp ↦ by
  have hm := List.mem_map_of_mem (f := some) hp
  rw [← e] at hm
  obtain ⟨i, -, hi⟩ := List.mem_map.mp hm
  exact h p (List.mem_of_getElem? hi)

section
variable [Host] {k S : Nat} {c : LCall} {P d : Nat} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {st : MachineState} {V : WitLayer.WitV} {rounds wt ob sb q : BitVec 64} {cs : List Claim}

/-- From `741` to the first slot. -/
theorem sums_start (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (hT : 128 * c.X.T < 2 ^ 64) (Q : At741 k c P d V rounds wt ob sb q lines σc cs st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ tot σ', SumAt k c P (partE c rounds wt ob sb q) (partM c P d V) rounds wt ob sb tot lines st.data.dmem (slotV (partE c rounds wt ob sb q) (partM c P d V) cs) 766 0 0 σ' st') st := by
  have H := Q.at_
  have hT1 : 1 ≤ c.X.T := by obtain ⟨_, _, _, _, _, _, h⟩ := H.run.disp.pub.topo; exact h
  have eb : slotB (partE c rounds wt ob sb q) (partM c P d V) c.X.T st.data.dmem = restB (partE c rounds wt ob sb q) (partM c P d V) c.X.T st.data.dmem 0 := by
    unfold slotB restB; rw [List.range_eq_range', Nat.sub_zero]
  rw [eb] at H
  generalize hR : restB (partE c rounds wt ob sb q) (partM c P d V) c.X.T st.data.dmem 0 ++ ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) = R at H
  have f0 : FWs c st.data.dmem (Wsm c P rounds wt ob sb q) := (Q.it.append Q.words).pick [9, 10, 11, 12, 14, 15, 27, 28, 32, 45, 42, 26, 25, 36, 37, 0, 33, 41, 39, 34, 44, 43, 38, 35, 40, 24] (by rfl)
  have g := H.got he (f := "calloc") (by decide)
  refine H.go hp he [(gotAddr "calloc", 8)] [1] (vals [BitVec.ofNat 64 (128 * c.X.T), BitVec.ofNat 64 c.X.T]) (Host.addrOf (k + 751)).toBitVec (known := []) oksmA ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial
    ⟨g.2, Q.words (48, BitVec.ofNat 64 (128 * c.X.T)) (by simp [Wsl, Wjob]), Q.words (208, BitVec.ofNat 64 c.X.T) (by simp [Wsl]), trivial⟩ trivial ⟨got_al "calloc" (r := 1) (by decide) rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H (ours0 rfl) (l := "calloc") (j := 751) rfl rfl
  have B1 := W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  refine H1.calloc L hp he W1.reach (i := 750) (n := 73728) (by rw [W1.reg (r := .rdi) (v := .lit 73728) (x := 73728#64) (by simp [toSmA]) rfl, W1.reg (r := .rsi) (v := .lit 1) (x := 1#64) (by simp [toSmA]) rfl]; decide) (by decide) call750 (by decide) okrf751
    fun st2 σ2 H2 hne K2 Z2 B2 _ ↦ ?_
  generalize htot : reg st2.data .rax = tot at H2 hne Z2
  have f2 := K2.fw (W1.fwKeep f0)
  have r14 : reg st2.data .r14 = BitVec.ofNat 64 c.X.T := (K2.regs .r14 rfl).trans (W1.sam Q.r14 (by simp [toSmA, ProveLayer.same]))
  refine H2.goW hp he [] (vals [q]) oksmB trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial ⟨f2.get 1 rfl, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st3 H3 W3 ↦ .done _ (.inl ⟨tot, σ2, ?_⟩), trivial⟩
  · dsimp only
    simp only [ev_cmp, ev_bin, ev_reg, env_reg, ev_lit, and_self_ap, r14]
    rw [ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    simp; omega
  · dsimp only
    simp only [ev_cmp, ev_bin, ev_reg, env_reg, ev_lit, and_self_ap, htot]
    intro h
    exact hne (by simpa [CmpOp.apply, low] using h)
  have B3 := W3.blocks he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  refine ⟨by show AtL _ _ _ (_ :: (_ ++ ((q, _) :: _))) _ _ _ _ _ _; rw [hR]; exact H3, by show BlSame (_ ++ ((q, _) :: _)) _ _; rw [hR]; exact (B1.trans B2).trans (B3.sub fun _ h ↦ List.mem_cons_of_mem _ h), W3.fwKeep f2, ?_, ?_,
    W3.reg (v := .reg .rax) (by simp [toSmB]) htot, ?_⟩
  · refine W3.sam ((K2.regs .r13 rfl).trans (W1.reg (v := .bin .add .W64 (.reg .r12) (.var 0)) (by simp [toSmA]) ?_)) (by simp [toSmB, ProveLayer.same])
    rw [ev_bin, ev_reg, env_reg, Q.r12]
    exact ProverX64V3Clmul.Trace.add_apply _ _
  · rw [W3.reg (r := .r14) (v := .var 0) (x := q) (by simp [toSmB]) rfl]
    exact (BitVec.add_zero _).symm
  · exact ((arr_zero8 Z2 (n := 9216) (by decide)).same B3 (List.mem_cons_self ..) (by decide)).congr fun i _ ↦ (uW_zero i).symm

/-- **The workers' sums are added up**, `741` to `883`. -/
theorem sums_total (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (hT : 128 * c.X.T < 2 ^ 64) (Q : At741 k c P d V rounds wt ob sb q lines σc cs st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ tot σ', At883 k c P d rounds wt ob sb q tot (accF (slotV (partE c rounds wt ob sb q) (partM c P d V) cs) c.X.T) lines σ' st') st := by
  have hT1 : 1 ≤ c.X.T := by obtain ⟨_, _, _, _, _, _, h⟩ := Q.at_.run.disp.pub.topo; exact h
  refine bindR (sums_start hp L he hT Q) fun st1 ⟨tot, σ1, Q1⟩ _ ↦ bindR ((slot_loop hp L he hT (ks := fun w ↦ cs.filter (·.worker == w)) (fun _ _ ↦ rfl) Q.slots (c.X.T - 1) 0 (by omega) σ1 st1 Q1).mono fun _ h ↦ .inl h) fun st2 ⟨σ2, Q2⟩ _ ↦ ?_
  obtain ⟨H, B, f, -, -, r15, A⟩ := Q2
  rw [restB_end] at H B
  have g := H.got he (f := "free") (by decide)
  refine H.go hp he [(gotAddr "free", 8)] [1] (vals [BitVec.ofNat 64 c.X.T, q]) (Host.addrOf (k + 883)).toBitVec (known := []) oksmJ ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial
    ⟨g.2, f.get 0 rfl, f.get 1 rfl, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st3 W3 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_cmp, ev_var, env_var, ev_lit]
    show CmpOp.apply .eq .W64 (BitVec.ofNat 64 c.X.T) _ ≠ true
    rw [ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    simp; omega
  have H3 := W3.call he H (ours0 rfl) (l := "free") (j := 883) rfl rfl
  have B3 := W3.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  refine H3.freeMid (l1 := [(tot, 73728)]) (b := (q, 128 * c.X.T)) L he W3.reach (W3.reg (v := .var 1) (by simp [toSmJ]) rfl) fun st4 σ4 H4 K4 B4 ↦ .done _ (.inl ⟨tot, σ4, H4, K4.fw (W3.fwKeep f), (K4.regs .r15 rfl).trans (W3.sam r15 (by simp [toSmJ, ProveLayer.same])), ?_, ?_⟩)
  · refine ((Q.data.rounds.same B ?_).same B3 ?_).same B4 ?_ <;> simp
  · exact (A.same B3 (List.mem_cons_self ..) (by decide)).same B4 (List.mem_cons_self ..) (by decide)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.sums_total
