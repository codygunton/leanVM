import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Push
import ProverAsm.Heavy

/-!
# A table of the loop: pairs at the end of a list

`Nw.fill`: a walk that writes `n` pairs with one source after the first `o` of a list. `Loop.fillP`, `.fillQ`, `.fillC`: for each of the three lists. `Loop.growP`, `.growQ`, `.growC`: the growth of the list before it.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own0 Xs Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc t : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

/-- The blocks with the second list's, or the third's, first. -/
theorem perm_Q {vP vQ vC : VecHdr} {tp : BitVec 64} {tc t : Nat} {ss : List TableShape} : (loopXs vP vQ vC tp tc ss t).Perm (vQ.block 16 ++ (vP.block 16 ++ (vC.block 16 ++ ((tp, 104 * tc) :: rest ss t)))) := by
  simp only [loopXs, ← List.append_assoc]
  exact (List.perm_append_comm.append_right _).append_right _

theorem perm_C {vP vQ vC : VecHdr} {tp : BitVec 64} {tc t : Nat} {ss : List TableShape} : (loopXs vP vQ vC tp tc ss t).Perm (vC.block 16 ++ (vP.block 16 ++ (vQ.block 16 ++ ((tp, 104 * tc) :: rest ss t)))) := by
  simp only [loopXs, ← List.append_assoc]
  refine List.Perm.append_right _ ?_
  rw [List.append_assoc (vC.block 16)]
  exact List.perm_append_comm

/-- **The first list in a new buffer**, after its growth. -/
theorem Loop.growP {nP nQ nZ f : Nat} {own'' : List (BitVec 64 × Nat)} {ws' : List (Nat × Nat)} {v' : VecHdr} (h : Lp f σ' own vP vQ vC nP nQ nZ tp tc ss t ws st) (N : Now 2936 (v'.block 16 ++ (vQ.block 16 ++ (vC.block 16 ++ ((tp, 104 * tc) :: rest ss t)))) σ'' own'' st')
    (hf : FrSame m0 [(1264, 1280)] st.data.dmem st'.data.dmem) (w1 : WordAt st'.data.dmem (fr m0 1264) 8 v'.cap.toNat) (w2 : WordAt st'.data.dmem (fr m0 1272) 8 v'.ptr.toNat) (hr : nP ≤ v'.cap.toNat) (ht : v'.cap.toNat < 2 ^ 60)
    (hb : ∀ i < 16 * nP, st'.data.dmem.get? (v'.ptr + BitVec.ofNat 64 i) = st.data.dmem.get? (vP.ptr + BitVec.ofNat 64 i)) (hs : OwnSame ((vQ.block 16 ++ (vC.block 16 ++ ((tp, 104 * tc) :: rest ss t))) ++ own0) st.data.dmem st'.data.dmem)
    (hw : ∀ p ∈ ws', p ∈ ws) (hc : ((ws'.map (·.1)).all fun o ↦ clear [(1264, 1280)] o 8 && Nat.ble (o + 8) 2888) = true) : Lp 2936 σ'' own'' v' vQ vC nP nQ nZ tp tc ss t ws' st' := by
  have w : ∀ o, (clear [(1264, 1280)] o 8 && Nat.ble (o + 8) 2888) = true → ∀ {v : Nat}, WordAt st.data.dmem (fr m0 o) 8 v → WordAt st'.data.dmem (fr m0 o) 8 v := fun o ho v hv ↦ by
    rw [Bool.and_eq_true, Nat.ble_eq] at ho
    exact hf.word ho.1 ho.2 hv
  exact ⟨N.perm (.refl _), h.six, h.P.moved (by omega) ht hb, h.Q.keep fun b hb ↦ hs b (by simp [hb]), h.C.keep fun b hb ↦ hs b (by simp [hb]), ⟨w1, w2⟩, ⟨w _ (by decide) h.hQ.1, w _ (by decide) h.hQ.2⟩, ⟨w _ (by decide) h.hC.1, w _ (by decide) h.hC.2⟩, (h.ws.sub hw).keep hf hc,
    h.tabs.keep (z := 104 * tc) (by have := h.six.2; omega) tables_six (fun q hq ↦ hs (tp, 104 * tc) (by simp) q hq) fun b hb ↦ hs b (by simp [hb])⟩

/-- **The second list in a new buffer**, after its growth. -/
theorem Loop.growQ {nP nQ nZ f : Nat} {own'' : List (BitVec 64 × Nat)} {ws' : List (Nat × Nat)} {v' : VecHdr} (h : Lp f σ' own vP vQ vC nP nQ nZ tp tc ss t ws st) (N : Now 2936 (v'.block 16 ++ (vP.block 16 ++ (vC.block 16 ++ ((tp, 104 * tc) :: rest ss t)))) σ'' own'' st')
    (hf : FrSame m0 [(1712, 1728)] st.data.dmem st'.data.dmem) (w1 : WordAt st'.data.dmem (fr m0 1712) 8 v'.cap.toNat) (w2 : WordAt st'.data.dmem (fr m0 1720) 8 v'.ptr.toNat) (hr : nQ ≤ v'.cap.toNat) (ht : v'.cap.toNat < 2 ^ 60)
    (hb : ∀ i < 16 * nQ, st'.data.dmem.get? (v'.ptr + BitVec.ofNat 64 i) = st.data.dmem.get? (vQ.ptr + BitVec.ofNat 64 i)) (hs : OwnSame ((vP.block 16 ++ (vC.block 16 ++ ((tp, 104 * tc) :: rest ss t))) ++ own0) st.data.dmem st'.data.dmem)
    (hw : ∀ p ∈ ws', p ∈ ws) (hc : ((ws'.map (·.1)).all fun o ↦ clear [(1712, 1728)] o 8 && Nat.ble (o + 8) 2888) = true) : Lp 2936 σ'' own'' vP v' vC nP nQ nZ tp tc ss t ws' st' := by
  have w : ∀ o, (clear [(1712, 1728)] o 8 && Nat.ble (o + 8) 2888) = true → ∀ {v : Nat}, WordAt st.data.dmem (fr m0 o) 8 v → WordAt st'.data.dmem (fr m0 o) 8 v := fun o ho v hv ↦ by
    rw [Bool.and_eq_true, Nat.ble_eq] at ho
    exact hf.word ho.1 ho.2 hv
  exact ⟨N.perm perm_Q, h.six, h.P.keep fun b hb ↦ hs b (by simp [hb]), h.Q.moved (by omega) ht hb, h.C.keep fun b hb ↦ hs b (by simp [hb]), ⟨w _ (by decide) h.hP.1, w _ (by decide) h.hP.2⟩, ⟨w1, w2⟩, ⟨w _ (by decide) h.hC.1, w _ (by decide) h.hC.2⟩, (h.ws.sub hw).keep hf hc,
    h.tabs.keep (z := 104 * tc) (by have := h.six.2; omega) tables_six (fun q hq ↦ hs (tp, 104 * tc) (by simp) q hq) fun b hb ↦ hs b (by simp [hb])⟩

/-- **The third list in a new buffer**, after its growth. -/
theorem Loop.growC {nP nQ nZ f : Nat} {own'' : List (BitVec 64 × Nat)} {ws' : List (Nat × Nat)} {v' : VecHdr} (h : Lp f σ' own vP vQ vC nP nQ nZ tp tc ss t ws st) (N : Now 2936 (v'.block 16 ++ (vP.block 16 ++ (vQ.block 16 ++ ((tp, 104 * tc) :: rest ss t)))) σ'' own'' st')
    (hf : FrSame m0 [(320, 336)] st.data.dmem st'.data.dmem) (w1 : WordAt st'.data.dmem (fr m0 320) 8 v'.cap.toNat) (w2 : WordAt st'.data.dmem (fr m0 328) 8 v'.ptr.toNat) (hr : nZ ≤ v'.cap.toNat) (ht : v'.cap.toNat < 2 ^ 60)
    (hb : ∀ i < 16 * nZ, st'.data.dmem.get? (v'.ptr + BitVec.ofNat 64 i) = st.data.dmem.get? (vC.ptr + BitVec.ofNat 64 i)) (hs : OwnSame ((vP.block 16 ++ (vQ.block 16 ++ ((tp, 104 * tc) :: rest ss t))) ++ own0) st.data.dmem st'.data.dmem)
    (hw : ∀ p ∈ ws', p ∈ ws) (hc : ((ws'.map (·.1)).all fun o ↦ clear [(320, 336)] o 8 && Nat.ble (o + 8) 2888) = true) : Lp 2936 σ'' own'' vP vQ v' nP nQ nZ tp tc ss t ws' st' := by
  have w : ∀ o, (clear [(320, 336)] o 8 && Nat.ble (o + 8) 2888) = true → ∀ {v : Nat}, WordAt st.data.dmem (fr m0 o) 8 v → WordAt st'.data.dmem (fr m0 o) 8 v := fun o ho v hv ↦ by
    rw [Bool.and_eq_true, Nat.ble_eq] at ho
    exact hf.word ho.1 ho.2 hv
  exact ⟨N.perm perm_C, h.six, h.P.keep fun b hb ↦ hs b (by simp [hb]), h.Q.keep fun b hb ↦ hs b (by simp [hb]), h.C.moved (by omega) ht hb, ⟨w _ (by decide) h.hP.1, w _ (by decide) h.hP.2⟩, ⟨w _ (by decide) h.hQ.1, w _ (by decide) h.hQ.2⟩, ⟨w1, w2⟩, (h.ws.sub hw).keep hf hc,
    h.tabs.keep (z := 104 * tc) (by have := h.six.2; omega) tables_six (fun q hq ↦ hs (tp, 104 * tc) (by simp) q hq) fun b hb ↦ hs b (by simp [hb])⟩

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **A walk that writes `n` pairs with the source `c`** after the first `o` of the list `v`. -/
theorem Nw.fill (N : Now 2936 Xs σ' own st) {v : VecHdr} {o n c : Nat} {src : List Nat} {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} (G : Got S m0 rs E k e st.data.dmem s0 st')
    (hk : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data) (hp : Xs.Perm (v.block 16 ++ Ys)) (h0 : rs[0]? = some (v.ptr, 16 * (o + n))) (hE : E.base 1 = v.ptr) (hn : 0 < n) (hr : o + n ≤ v.cap.toNat)
    (P : PList st.data.dmem v o src) (hs : ∀ j < n, src.getD (o + j) 0 = c) (hc : c < 2 ^ 64) (hw : ∀ w ∈ pairsW c o n, w ∈ e.words) (he : e.lim = [(1, 16 * o, 16 * (o + n))]) :
    Now 2936 Xs σ' own st' ∧ PList st'.data.dmem v (o + n) src ∧ OwnSame (Ys ++ own0) st.data.dmem st'.data.dmem ∧ FrSame m0 [] st.data.dmem st'.data.dmem := by
  have eb := block_cap (v := v) (n := o + n) (by omega) hr
  rw [eb] at hp
  have hb : (v.ptr, 16 * v.cap.toNat) ∈ Xs := hp.mem_iff.mpr List.mem_cons_self
  obtain ⟨N', o1, o2⟩ := N.write H G hk hb (u := 0) (lo := 16 * o) (hi := 16 * (o + n)) h0 (BitVec.add_zero _).symm (by simp only; omega) (by rw [he]; simp) (by rw [he]; rfl)
  have out := perm_out hp N.nd
  refine ⟨N', P.fill hr (fun j hj ↦ ?_) (fun i hi ↦ o2 i (by simp only; omega) (.inl (by omega))), fun b hb ↦ o1 b (out b hb).1 (out b hb).2, by have := G.frame; rw [he] at this; exact this⟩
  have := mem_of_allOf G.words (hw _ (pairs_mem c n o j hj))
  rw [hs j hj, ← hE]
  have e1 : ((BusInputs.L c).eval E).toNat = c := ofNat_lt hc
  rw [e1] at this
  exact this

/-- **More pairs for the first list.** -/
theorem Loop.fillP {nP nQ nZ n c : Nat} (h : Lp 2936 σ' own vP vQ vC nP nQ nZ tp tc ss t ws st) {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} (G : Got S m0 rs E k e st.data.dmem s0 st')
    (hk : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data) (h0 : rs[0]? = some (vP.ptr, 16 * (nP + n))) (hE : E.base 1 = vP.ptr) (hn : 0 < n) (hr : nP + n ≤ vP.cap.toNat)
    (hs : ∀ j < n, srcB.getD (nP + j) 0 = c) (hc : c < 2 ^ 64) (hw : ∀ w ∈ pairsW c nP n, w ∈ e.words) (he : e.lim = [(1, 16 * nP, 16 * (nP + n))]) (hb : ((ws.map (·.1)).all fun o ↦ Nat.ble (o + 8) 2888) = true) :
    Lp 2936 σ' own vP vQ vC (nP + n) nQ nZ tp tc ss t ws st' := by
  obtain ⟨N, P, o1, f1⟩ := h.now.fill H G hk (.refl _) h0 hE hn hr h.P hs hc hw he
  have w : ∀ {o v : Nat}, o + 8 ≤ 2888 → WordAt st.data.dmem (fr m0 o) 8 v → WordAt st'.data.dmem (fr m0 o) 8 v := fun ho hv ↦ f1.word rfl ho hv
  exact ⟨N, h.six, P, h.Q.keep fun b hb ↦ o1 b (by simp [hb]), h.C.keep fun b hb ↦ o1 b (by simp [hb]), ⟨w (by omega) h.hP.1, w (by omega) h.hP.2⟩, ⟨w (by omega) h.hQ.1, w (by omega) h.hQ.2⟩, ⟨w (by omega) h.hC.1, w (by omega) h.hC.2⟩,
    fun p hp ↦ w (Nat.ble_eq.mp (List.all_eq_true.mp hb p.1 (List.mem_map_of_mem hp))) (h.ws p hp),
    h.tabs.keep (z := 104 * tc) (by have := h.six.2; omega) tables_six (fun q hq ↦ o1 (tp, 104 * tc) (by simp) q hq) fun b hb ↦ o1 b (by simp [hb])⟩

/-- **More pairs for the second list.** -/
theorem Loop.fillQ {nP nQ nZ n c : Nat} (h : Lp 2936 σ' own vP vQ vC nP nQ nZ tp tc ss t ws st) {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} (G : Got S m0 rs E k e st.data.dmem s0 st')
    (hk : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data) (h0 : rs[0]? = some (vQ.ptr, 16 * (nQ + n))) (hE : E.base 1 = vQ.ptr) (hn : 0 < n) (hr : nQ + n ≤ vQ.cap.toNat)
    (hs : ∀ j < n, srcB.getD (nQ + j) 0 = c) (hc : c < 2 ^ 64) (hw : ∀ w ∈ pairsW c nQ n, w ∈ e.words) (he : e.lim = [(1, 16 * nQ, 16 * (nQ + n))]) (hb : ((ws.map (·.1)).all fun o ↦ Nat.ble (o + 8) 2888) = true) :
    Lp 2936 σ' own vP vQ vC nP (nQ + n) nZ tp tc ss t ws st' := by
  obtain ⟨N, P, o1, f1⟩ := h.now.fill H G hk perm_Q h0 hE hn hr h.Q hs hc hw he
  have w : ∀ {o v : Nat}, o + 8 ≤ 2888 → WordAt st.data.dmem (fr m0 o) 8 v → WordAt st'.data.dmem (fr m0 o) 8 v := fun ho hv ↦ f1.word rfl ho hv
  exact ⟨N, h.six, h.P.keep fun b hb ↦ o1 b (by simp [hb]), P, h.C.keep fun b hb ↦ o1 b (by simp [hb]), ⟨w (by omega) h.hP.1, w (by omega) h.hP.2⟩, ⟨w (by omega) h.hQ.1, w (by omega) h.hQ.2⟩, ⟨w (by omega) h.hC.1, w (by omega) h.hC.2⟩,
    fun p hp ↦ w (Nat.ble_eq.mp (List.all_eq_true.mp hb p.1 (List.mem_map_of_mem hp))) (h.ws p hp),
    h.tabs.keep (z := 104 * tc) (by have := h.six.2; omega) tables_six (fun q hq ↦ o1 (tp, 104 * tc) (by simp) q hq) fun b hb ↦ o1 b (by simp [hb])⟩

/-- **More pairs for the third list.** -/
theorem Loop.fillC {nP nQ nZ n c : Nat} (h : Lp 2936 σ' own vP vQ vC nP nQ nZ tp tc ss t ws st) {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} (G : Got S m0 rs E k e st.data.dmem s0 st')
    (hk : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data) (h0 : rs[0]? = some (vC.ptr, 16 * (nZ + n))) (hE : E.base 1 = vC.ptr) (hn : 0 < n) (hr : nZ + n ≤ vC.cap.toNat)
    (hs : ∀ j < n, srcC.getD (nZ + j) 0 = c) (hc : c < 2 ^ 64) (hw : ∀ w ∈ pairsW c nZ n, w ∈ e.words) (he : e.lim = [(1, 16 * nZ, 16 * (nZ + n))]) (hb : ((ws.map (·.1)).all fun o ↦ Nat.ble (o + 8) 2888) = true) :
    Lp 2936 σ' own vP vQ vC nP nQ (nZ + n) tp tc ss t ws st' := by
  obtain ⟨N, P, o1, f1⟩ := h.now.fill H G hk perm_C h0 hE hn hr h.C hs hc hw he
  have w : ∀ {o v : Nat}, o + 8 ≤ 2888 → WordAt st.data.dmem (fr m0 o) 8 v → WordAt st'.data.dmem (fr m0 o) 8 v := fun ho hv ↦ f1.word rfl ho hv
  exact ⟨N, h.six, h.P.keep fun b hb ↦ o1 b (by simp [hb]), h.Q.keep fun b hb ↦ o1 b (by simp [hb]), P, ⟨w (by omega) h.hP.1, w (by omega) h.hP.2⟩, ⟨w (by omega) h.hQ.1, w (by omega) h.hQ.2⟩, ⟨w (by omega) h.hC.1, w (by omega) h.hC.2⟩,
    fun p hp ↦ w (Nat.ble_eq.mp (List.all_eq_true.mp hb p.1 (List.mem_map_of_mem hp))) (h.ws p hp),
    h.tabs.keep (z := 104 * tc) (by have := h.six.2; omega) tables_six (fun q hq ↦ o1 (tp, 104 * tc) (by simp) q hq) fun b hb ↦ o1 b (by simp [hb])⟩

end

#guard_axioms Loop.fillP
#guard_axioms Loop.fillQ
#guard_axioms Loop.fillC
#guard_axioms Loop.growC

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
