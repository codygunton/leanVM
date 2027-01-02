module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.StepsEnd
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.StepsGrow
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksD
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksD

/-!
# `segments::run`'s serial part (x86-64): the loop of the cursors' steps

`steps_loop`: from the loop's head (611) at the index `j` to its end (642): each cursor of iteration 2 less that of iteration 1 is pushed.
No cursor went down in a pass that dispatches.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (base_13 base_14)

@[expose] public section

/-- To 617: the step. -/
def σc : List (Nat × Sym) := [(144, .bin .sub .W64 (.load 13 0 8) (.load 14 0 8))]

/-- To 605: the step's slot. -/
def σs1 : List (Nat × Sym) := [(145, .bin .add .W64 (.var 139) (.bin .mul .W64 (.var 137) (.lit 8)))]

/-- To the next pass: the index, the cursors' windows. -/
def σl : List (Nat × Sym) :=
  [(137, .bin .add .W64 (.var 137) (.lit 1)),
    (142, .bin .add .W64 (.var 109) (.bin .mul .W64 (.bin .add .W64 (.var 137) (.lit 1)) (.lit 8))),
    (143, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .add .W64 (.var 137) (.lit 1)) (.lit 8)))]

/-- To the end: the `Vec`'s capacity and pointer. -/
def σe : List (Nat × Sym) := [(141, .var 138), (140, .var 139)]

end

public section

theorem loop_edges : (edgeOk2 σc dl dc 13 wSl.S0 Pred.limA = true ∧ (dl.dirty ++ Pred.limA).all (covered σc [] dl dc) = true) ∧
    (edgeOk2 σs1 (dc.withRet 625) ds 13 wSc.S0 Pred.limA = true ∧
      ((dc.withRet 625).dirty ++ Pred.limA).all (covered σs1 [] (dc.withRet 625) ds) = true) ∧
    (edgeOk2 σs1 dr ds 13 wSr.S0 Pred.limA = true ∧ (dr.dirty ++ Pred.limA).all (covered σs1 [] dr ds) = true) ∧
    (edgeOk2 σl ds dl 13 wSs.S2 (Pred.limA ++ [(13, 0, 8)]) = true ∧ (ds.dirty ++ Pred.limA).all (covered σl [] ds dl) = true) ∧
    (edgeOk2 σe ds dj 13 wSs.S1 (Pred.limA ++ [(13, 0, 8)]) = true ∧ (ds.dirty ++ Pred.limA).all (covered σe [] ds dj) = true) := by
  decide +kernel

/-- An entry that went down (626). -/
theorem down_edge : edgeOk2 [] dl dx 13 wSl.S0 Pred.limA = true ∧ (dl.dirty ++ Pred.limA).all (covered [] [] dl dx) = true := by
  decide +kernel

theorem loop_store : (∀ i < 8, findWrite 13 (0 + i) wSs.S1.mem = some (.var 144, i)) ∧
    ∀ i < 8, findWrite 13 (0 + i) wSs.S2.mem = some (.var 144, i) := by
  decide +kernel

theorem loop_ghosts : (∀ j ∈ 132 :: stGh, sv σc j = .var j) ∧ (∀ j ∈ 132 :: stGh, sv σs1 j = .var j) ∧
    (∀ j ∈ 132 :: stGh, sv σl j = .var j) ∧ (∀ j ∈ 132 :: stGh, sv σe j = .var j) ∧ (∀ q ∈ σc, 45 ≤ q.1) ∧ (∀ q ∈ σs1, 45 ≤ q.1) ∧
    (∀ q ∈ σl, 45 ≤ q.1) ∧ ∀ q ∈ σe, 45 ≤ q.1 := by
  decide

variable [Host] {c : Ctx} {p : Ps} {σ : RtState} {g : Nat → BitVec 64} {st st' : MachineState} {j : Nat} {cp pp : BitVec 64}
  {R : MachineState → Prop} {A : Cut2} {S : SState}

/-- **The step's slot**, to 605. -/
theorem to_ds (G : Lib c) (h : Sta c p A j cp pp σ g st) (hG : LpG j cp pp g) (hj : j < cp.toNat) (hra : A.rs = baseRs)
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (c.k + 605)) (hok : edgeOk2 σs1 A ds 13 S Pred.limA = true)
    (hcv : (A.dirty ++ Pred.limA).all (covered σs1 [] A ds) = true) :
    ∃ g', Sta c p ds j cp pp σ g' st' ∧ LpG j cp pp g' ∧ g' 144 = g 144 ∧ g' 145 = pp + BitVec.ofNat 64 (8 * j) := by
  have e145 : gOf σs1 (A.envAt c.k g st.data) 145 = pp + BitVec.ofNat 64 (8 * j) := by
    show BinOp.apply .add .W64 (g 139) (BinOp.apply .mul .W64 (g 137) (BitVec.ofNat 64 8)) = _
    rw [hG.ptr, hG.idx, off_word]
  have hg' : BaseG c (itOf c) (gOf σs1 (A.envAt c.k g st.data)) := h.bas.held.baseG.of_gOf loop_ghosts.2.2.2.2.2.1 fun _ ↦ rfl
  refine ⟨_, (h.next G (ra := []) (by rw [hra, List.append_nil]) hm (B := ds) (rest := [(145, 8)]) rfl rfl (fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      decide) (.inl (Nat.le_refl _)) hpc loop_ghosts.2.2.2.2.2.1 loop_ghosts.2.1 hok hcv (fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      dsimp only
      rw [e145]
      exact h.bas.held.core.win G.layout (N := 8 * cp.toNat) (by simp) (by decide) (by omega)) fun q hq ↦ by
      have hq' : q ∈ [(Sym.bin .add .W64 (.var 139) (.bin .mul .W64 (.var 137) (.lit 8)), 13, (0 : Int))] := hq
      rw [List.mem_singleton] at hq'
      subst hq'
      dsimp only
      rw [base_13 hg' (A := ds) (r := []) rfl]
      exact (BitVec.add_zero _).symm).1, ⟨hG.idx, hG.cap, hG.ptr⟩, rfl, e145⟩

/-- **The step stored** (605): the next pass, or the end. -/
theorem ds_step (G : Lib c) (h : Sta c p ds j cp pp σ g st) (hG : LpG j cp pp g) (hj : j < cp.toNat) (hN : j < p.N)
    (hle : curs c p.t j ≤ curs c p.u j) (h144 : g 144 = BitVec.ofNat 64 (stp c p.t p.u j)) (h145 : g 145 = pp + BitVec.ofNat 64 (8 * j))
    (kN : ∀ g' st', j + 1 < p.N → Sta c p dl (j + 1) cp pp σ g' st' → LpG (j + 1) cp pp g' →
      g' 142 = g' 109 + BitVec.ofNat 64 (8 * (j + 1)) → g' 143 = g' 65 + BitVec.ofNat 64 (8 * (j + 1)) → Eventually (step1 Host.exe) R st')
    (kE : ∀ g' st', Sta c p dj p.N cp pp σ g' st' → g' 141 = cp → g' 140 = pp → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hM := h.bas.mid
  have hg := h.bas.held.baseG
  have hn64 := hM.nLt
  have hnw := (h.bas.held.core.sofar.apart.2.2 _ (h.bas.held.core.sofar.live_of_lv (b := (pp, 8 * cp.toNat))
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))))).2.1
  have hcp : 8 * cp.toNat ≤ 2 ^ 64 := by
    unfold NoWrap at hnw
    dsimp only at hnw
    omega
  have hlt : stp c p.t p.u j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (fill_lt hM.cur hN)
  have hr : (ds.envAt c.k g st.data).regions[13]? = some (pp + BitVec.ofNat 64 (8 * j), 8) := by
    show (ds.regions g)[13]? = _
    rw [Merge.regions_of hg (C := ds) (rest := [(145, 8)]) rfl, ← h145]
    rfl
  have e1 : (Sym.bin .add .W64 (.var 137) (.lit 1)).eval (ds.envAt c.k g st.data) = BitVec.ofNat 64 (j + 1) := by
    show BinOp.apply .add .W64 (g 137) (BitVec.ofNat 64 1) = _
    rw [hG.idx, ProverX64V3Clmul.Trace.add_ofNat_apply]
  have tl := fun {b : Bool} (hc : (SBool.cmp .eq .W64 (.var 132) (.bin .add .W64 (.var 137) (.lit 1))).eval (ds.envAt c.k g st.data) = b) ↦
    eq64' (E := ds.envAt c.k g st.data) (x := .var 132) h.cnt e1 hn64 (by omega) hc
  refine At2.walkB G.placed h.bas.held.at2 wSs ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : g 138 = BitVec.ofNat 64 18446744073709551615 := by
      have : CmpOp.apply .eq .W64 (g 138) (BitVec.ofNat 64 18446744073709551615) = true := hc.1
      simpa only [CmpOp.apply, low_W64, beq_iff_eq] using this
    rw [hG.cap] at h1
    rw [h1] at hcp
    exact absurd hcp (by decide)
  · have hl : p.N = j + 1 := (tl hc.2.1).2 rfl
    have h' := h.store G (ra := [(145, 8)]) rfl hj hle hm (Nat.le_refl 8) hr loop_store.1 h144 hlt (B := dj) (rest := []) rfl rfl
      (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (.inl (Nat.zero_le _)) hpc loop_ghosts.2.2.2.2.2.2.2
      (fun i hi ↦ loop_ghosts.2.2.2.1 i (List.mem_cons_of_mem _ hi)) loop_edges.2.2.2.2.1 loop_edges.2.2.2.2.2 h.cnt
      (fun _ hq ↦ absurd hq List.not_mem_nil) fun _ hq ↦ absurd hq List.not_mem_nil
    rw [← hl] at h'
    exact kE _ st1 h' hG.cap hG.ptr
  · have hl : ¬ p.N = j + 1 := fun e ↦ absurd ((tl hc.1).1 e) nofun
    have hj1 : j + 1 < p.N := by omega
    have e142 : gOf σl (ds.envAt c.k g st.data) 142 = g 109 + BitVec.ofNat 64 (8 * (j + 1)) := by
      show BinOp.apply .add .W64 (g 109) (BinOp.apply .mul .W64 ((Sym.bin .add .W64 (.var 137) (.lit 1)).eval (ds.envAt c.k g st.data))
        (BitVec.ofNat 64 8)) = _
      rw [e1, off_word]
    have e143 : gOf σl (ds.envAt c.k g st.data) 143 = g 65 + BitVec.ofNat 64 (8 * (j + 1)) := by
      show BinOp.apply .add .W64 (g 65) (BinOp.apply .mul .W64 ((Sym.bin .add .W64 (.var 137) (.lit 1)).eval (ds.envAt c.k g st.data))
        (BitVec.ofNat 64 8)) = _
      rw [e1, off_word]
    have hg' : BaseG c (itOf c) (gOf σl (ds.envAt c.k g st.data)) := hg.of_gOf loop_ghosts.2.2.2.2.2.2.1 fun _ ↦ rfl
    have two : ∀ {i : Nat}, i < 2 → i = 0 ∨ i = 1 := fun hi ↦ by omega
    have h' := h.store G (ra := [(145, 8)]) rfl hj hle hm (Nat.le_refl 8) hr loop_store.2 h144 hlt (B := dl) (rest := [(142, 8), (143, 8)])
      rfl rfl (fun i hi ↦ by rcases two hi with rfl | rfl <;> decide) (.inr fun i hi ↦ by rcases two hi with rfl | rfl <;> decide) hpc
      loop_ghosts.2.2.2.2.2.2.1 (fun i hi ↦ loop_ghosts.2.2.1 i (List.mem_cons_of_mem _ hi)) loop_edges.2.2.2.1.1 loop_edges.2.2.2.1.2
      h.cnt (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨_, _, 8 * (j + 1), h.bas.mem.1, by decide, by dsimp only; omega, e142⟩
        · exact ⟨_, _, 8 * (j + 1), h.bas.mem.2, by decide, by dsimp only; omega, e143⟩) fun q hq ↦ by
        have hq' : q ∈ [(Sym.bin .add .W64 (.var 109) (.bin .mul .W64 (.var 137) (.lit 8)), 13, (0 : Int)),
          (Sym.bin .add .W64 (.var 65) (.bin .mul .W64 (.var 137) (.lit 8)), 14, (0 : Int))] := hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · dsimp only
          rw [base_13 hg' (A := dl) (r := [(143, 8)]) rfl]
          exact (BitVec.add_zero _).symm
        · dsimp only
          rw [base_14 hg' (A := dl) (r := []) rfl]
          exact (BitVec.add_zero _).symm
    exact kN _ st1 hj1 h' ⟨e1, hG.cap, hG.ptr⟩ e142 e143

/-- **A pass of the loop** (611). -/
theorem dl_step (G : Lib c) (hres : ReserveAbort c.rt (c.S + walkFrame)) (h : Sta c p dl j cp pp σ g st) (hG : LpG j cp pp g) (hN : j < p.N)
    (h142 : g 142 = g 109 + BitVec.ofNat 64 (8 * j)) (h143 : g 143 = g 65 + BitVec.ofNat 64 (8 * j)) (kF : ∀ st', AllocAbort st' → R st')
    (kX : ∀ st', Quit c p st' → R st')
    (kN : ∀ cp pp σ g' st', j + 1 < p.N → Sta c p dl (j + 1) cp pp σ g' st' → LpG (j + 1) cp pp g' →
      g' 142 = g' 109 + BitVec.ofNat 64 (8 * (j + 1)) → g' 143 = g' 65 + BitVec.ofNat 64 (8 * (j + 1)) → Eventually (step1 Host.exe) R st')
    (kE : ∀ cp pp σ g' st', Sta c p dj p.N cp pp σ g' st' → g' 141 = cp → g' 140 = pp → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hM := h.bas.mid
  have hg := h.bas.held.baseG
  have l2 := fill_lt hM.cur hN
  have l1 := fill_lt hM.cur1 hN
  have v2 : (Sym.load 13 0 8).eval (dl.envAt c.k g st.data) = BitVec.ofNat 64 (curs c p.u j) := load8 (by
    rw [base_13 hg (A := dl) (r := [(143, 8)]) rfl, h142]
    exact hM.cur j hN)
  have v1 : (Sym.load 14 0 8).eval (dl.envAt c.k g st.data) = BitVec.ofNat 64 (curs c p.t j) := load8 (by
    rw [base_14 hg (A := dl) (r := []) rfl, h143]
    exact hM.cur1 j hN)
  refine At2.walkB G.placed h.bas.held.at2 wSl ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hlt := (ult64 v2 v1 l2 l1 hc.1).2 rfl
    exact ((h.next G (ra := [(142, 8), (143, 8)]) rfl hm (B := dx) (rest := []) rfl rfl (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
      (.inl (Nat.zero_le _)) hpc (σs := []) (fun _ hq ↦ absurd hq List.not_mem_nil) (fun _ _ ↦ rfl) down_edge.1 down_edge.2
      (fun _ hq ↦ absurd hq List.not_mem_nil) fun _ hq ↦ absurd hq List.not_mem_nil).1.quit626 G
        (hM.tw.quits fun hT ↦ absurd (hT.le j hN) (Nat.not_le.mpr hlt)) hG.cap hG.ptr).mono kX
  have hle : curs c p.t j ≤ curs c p.u j := Nat.not_lt.mp fun hlt ↦ absurd ((ult64 v2 v1 l2 l1 hc.1).1 hlt) nofun
  obtain ⟨h1, -⟩ := h.next G (ra := [(142, 8), (143, 8)]) rfl hm (B := dc) (rest := []) rfl rfl
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (.inl (Nat.zero_le _)) hpc loop_ghosts.2.2.2.2.1 loop_ghosts.1 loop_edges.1.1
    loop_edges.1.2 (fun _ hq ↦ absurd hq List.not_mem_nil) fun _ hq ↦ absurd hq List.not_mem_nil
  have e144 : gOf σc (dl.envAt c.k g st.data) 144 = BitVec.ofNat 64 (stp c p.t p.u j) := by
    show BinOp.apply .sub .W64 ((Sym.load 13 0 8).eval (dl.envAt c.k g st.data)) ((Sym.load 14 0 8).eval (dl.envAt c.k g st.data)) = _
    rw [v2]
    exact sub_val rfl l2 hle v1
  have hG1 : LpG j cp pp (gOf σc (dl.envAt c.k g st.data)) := ⟨hG.idx, hG.cap, hG.ptr⟩
  clear hm hpc hc
  generalize gOf σc (dl.envAt c.k g st.data) = g1 at h1 e144 hG1
  -- the capacity
  have hS : stFree none dc.S = true := res_leaf'.2.2.1
  have h1' : Sta c p (dc.withRet 625) j cp pp σ g1 st1 := { h1 with bas := ⟨h1.bas.mid, h1.bas.held.ret 625 hS⟩ }
  have tc : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.var 137) (.var 138))).eval ((dc.withRet 625).envAt c.k g1 st1.data) = b →
      (j = cp.toNat ↔ b = false) := fun {b} hc ↦ by
    have e : cp = BitVec.ofNat 64 cp.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have := eq64' (E := (dc.withRet 625).envAt c.k g1 st1.data) (x := .var 137) (y := .var 138) hG1.idx (hG1.cap.trans e)
      (Nat.lt_trans hN hM.nLt) cp.isLt (not_iff_b hc)
    rw [this]
    cases b <;> simp
  refine At2.walkRetB G.placed h1.bas.held.at2 hS wSc 625 ⟨fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
    ⟨fun st2 ⟨hm, hc, hpc⟩ ↦ ?_, fun st2 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne := mt (tc hc.1).1 nofun
    have hj : j < cp.toNat := Nat.lt_of_le_of_ne h1.cap hne
    obtain ⟨g2, h2, hG2, e1, e2⟩ := to_ds G h1' hG1 hj rfl hm hpc loop_edges.2.1.1 loop_edges.2.1.2
    exact ds_step G h2 hG2 hj hN hle (e1.trans e144) e2 (fun g' st' ↦ kN _ _ _ g' st') fun g' st' ↦ kE _ _ _ g' st'
  · have hf := (tc hc.1).2 rfl
    refine (grow_step G hres h1' hG1 hN hf hm hpc).bindR fun st3 h3 ↦ ?_
    rcases h3 with ⟨σ2, g2, cp2, pp2, h2, hG2, e1, hj⟩ | h3
    · refine At2.walkB G.placed h2.bas.held.at2 wSr ⟨trivial, trivial⟩ ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
      obtain ⟨g3, h3, hG3, e2, e3⟩ := to_ds G h2 hG2 hj rfl hm4 hpc4 loop_edges.2.2.1.1 loop_edges.2.2.1.2
      exact ds_step G h3 hG3 hj hN hle ((e2.trans e1).trans e144) e3 (fun g' st' ↦ kN _ _ _ g' st') fun g' st' ↦ kE _ _ _ g' st'
    · exact .done _ (kF _ h3)

/-- **The loop of the steps** (611 to 642). -/
theorem steps_loop (G : Lib c) (hres : ReserveAbort c.rt (c.S + walkFrame)) (kF : ∀ st', AllocAbort st' → R st')
    (kX : ∀ st', Quit c p st' → R st')
    (kE : ∀ cp pp σ g' st', Sta c p dj p.N cp pp σ g' st' → g' 141 = cp → g' 140 = pp → Eventually (step1 Host.exe) R st') :
    ∀ (m j : Nat) (cp pp : BitVec 64) (σ : RtState) (g : Nat → BitVec 64) (st : MachineState), j + (m + 1) = p.N → Sta c p dl j cp pp σ g st →
      LpG j cp pp g → g 142 = g 109 + BitVec.ofNat 64 (8 * j) → g 143 = g 65 + BitVec.ofNat 64 (8 * j) →
      Eventually (step1 Host.exe) R st := by
  intro m
  induction m with
  | zero => exact fun j cp pp σ g st hj h hG h1 h2 ↦ dl_step G hres h hG (by omega) h1 h2 kF kX (fun _ _ _ _ _ h ↦ absurd h (by omega)) kE
  | succ m ih =>
    exact fun j cp pp σ g st hj h hG h1 h2 ↦ dl_step G hres h hG (by omega) h1 h2 kF kX
      (fun cp pp σ g' st' _ h ↦ ih (j + 1) cp pp σ g' st' (by omega) h) kE

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
