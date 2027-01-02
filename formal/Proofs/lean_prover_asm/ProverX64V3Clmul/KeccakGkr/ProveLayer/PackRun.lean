module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PackWalks

/-!
# `prove_layer`: the packs' coefficients (x86-64)

`packs_reduced`: from `At883` to `At959`: the first `47` of each pack's `48` sums, reduced, are in a new block, and the total, the groups and the tasks' weights are freed; or the allocation was refused.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.FieldE (F192Unreduced)
open ProverAsm.Field.Lanes (red red_asm)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- Coefficient `j` of pack `q`: the reduced sum. -/
def redE (V : ℕ → F192Unreduced) (q j : Nat) : E := (V (48 * q + j)).reduce.toE

/-- The words of a sum, by the walk's names. -/
def sumN (V : ℕ → F192Unreduced) (n : Nat) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (uW V (6 * n + i))

end

public section

/-! ## Values -/

theorem den_v (b : Nat → BitVec 64) (k i : Nat) : den b [(k, .v i)] = opV k (b i) := BitVec.xor_zero

/-- The reduction's terms have the reduction's value. -/
theorem den_rdT (b : Nat → BitVec 64) (k : Nat) : den b (rdT k) = red (b (2 * k)) (b (2 * k + 1)) := by
  rw [red_asm]
  have e0 : ∀ x : BitVec 64, opV 0 x = x := fun x ↦ by simp [opV]
  simp only [rdT, List.map_cons, List.map_nil, den_append, den_v, e0, add_self_shl]
  have e4 : ∀ x : BitVec 64, opV 4 x = x <<< 1 <<< 3 := fun x ↦ by rw [← BitVec.shiftLeft_add]; rfl
  have e65 : ∀ x : BitVec 64, opV 65 x = ProverAsm.Field.Lanes.spill (x >>> 60) := fun x ↦ rfl
  rw [e4, e65, show ∀ x : BitVec 64, opV 1 x = x <<< 1 from fun _ ↦ rfl, show ∀ x : BitVec 64, opV 3 x = x <<< 3 from fun _ ↦ rfl, BitVec.shiftLeft_xor_distrib]
  ac_rfl

/-- A limb of a reduced sum, by the sum's words. -/
theorem red_limb (V : ℕ → F192Unreduced) (q j : Nat) {k : Nat} (hk : k < 3) : red (sumN V (48 * q + j) (2 * k)) (sumN V (48 * q + j) (2 * k + 1)) = lm (redE V q j) k := by
  have e : ∀ p : BitVec 128, ProverAsm.Field.reduce p = red (RowsSums.half false p) (RowsSums.half true p) := ProverAsm.Field.reduce_eq
  have h1 : sumN V (48 * q + j) (2 * k) = RowsSums.half false (coef (V (48 * q + j)) k) := by
    unfold sumN uW
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, show (6 * (48 * q + j) + 2 * k) / 6 = 48 * q + j by omega, show (6 * (48 * q + j) + 2 * k) % 6 / 2 = k by omega, show decide ((6 * (48 * q + j) + 2 * k) % 2 = 1) = false by simp; omega]
  have h2 : sumN V (48 * q + j) (2 * k + 1) = RowsSums.half true (coef (V (48 * q + j)) k) := by
    unfold sumN uW
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, show (6 * (48 * q + j) + (2 * k + 1)) / 6 = 48 * q + j by omega, show (6 * (48 * q + j) + (2 * k + 1)) % 6 / 2 = k by omega, show decide ((6 * (48 * q + j) + (2 * k + 1)) % 2 = 1) = true by simp; omega]
  rw [h1, h2, ← e]
  unfold lm redE
  rw [ProverAsm.FieldE.F192Unreduced.reduce_eq]
  interval_cases k <;> rfl

section
variable [Host] {k S : Nat} {c : LCall} {P d : Nat} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {tot pp : BitVec 64} {V : ℕ → F192Unreduced}

/-- **The values at `922`.** -/
theorem okR_sound {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') (hT : T.more = okR) {q j : Nat} (he : env.vars = gv (fun _ ↦ 0) (sumN V (48 * q + j)) []) :
    Lanes (st'.data.zmms.get512 .mm4) (tabS.map (·.eval env)) ∧ Lanes (st'.data.zmms.get512 .mm0) [lm (redE V q j) 0, lm (redE V q j) 1] ∧ NativeRustcX64.reg st'.data .rsi = lm (redE V q j) 2 := by
  obtain ⟨S, hm, h⟩ := W.raw
  rw [hT] at h
  unfold okR at h
  rw [Bool.and_eq_true] at h
  have key : ∀ {k s}, k < 3 → eqR k s = true → s.eval env = lm (redE V q j) k := fun {k s} hk h ↦ by
    unfold eqR at h
    split at h
    · next l hl =>
      rw [nf_sound (b := sumN V (48 * q + j)) (fun g l h ↦ by rw [he]; exact gv_ok g l h) hl, eq_of_addT (of_decide_eq_true h), den_rdT, red_limb V q j hk]
    · cases h
  refine ⟨?_, ?_⟩
  · have h5 := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.1).2 _ (List.mem_singleton_self _))
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp h5
    have h6 := lanes_of_ok (hm.vregs _ u hu)
    dsimp only at e
    rw [← e, List.map_map, show (fun s : Sym ↦ s.eval env) ∘ Sym.hl = fun s ↦ s.eval env from funext fun s ↦ hl_eval s]
    exact h6
  · have h2 := h.2
    split at h2
    · next a b s hv hr =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h2
      have h6 := lanes_of_ok (hm.vregs _ _ hv)
      simp only [List.map_cons, List.map_nil] at h6
      rw [key (by decide) h2.1.1, key (by decide) h2.1.2] at h6
      exact ⟨h6, (hm.regs _ _ hr).trans (key (by decide) h2.2)⟩
    · cases h2

/-- The reduction's table in XMM4. -/
abbrev Tab4 (m : MachineData) : Prop := Lanes (m.zmms.get512 .mm4) [BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0, BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1]

/-- **`j` coefficients of pack `q`** are in the frame, since the state `s`. -/
structure PkAt (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (V : ℕ → F192Unreduced) (q : Nat) (s : MachineState) (i j : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc i st
  ke : Ke c pcR [(0, 16), (11472, 12600)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st
  rax : reg st.data .rax = BitVec.ofNat 64 (16 + 24 * j)
  t4 : Tab4 st.data
  out : EsF st.data.dmem (c.l + BitVec.ofNat 64 11472) j (redE V q)

/-- **One coefficient.** -/
theorem pk_step (hp : Placed Rows.layerCode k) (he : LEntry c) (Hs : LRun c lines bl sp' pf' pv σc s.data) (hb : (tot, 73728) ∈ bl) (A : Arr 8 s.data.dmem tot 9216 (uW V)) {q j : Nat} (hq : q < 32) (hj : j < 47) (r12 : reg s.data .r12 = tot + BitVec.ofNat 64 (2304 * q))
    (Q : PkAt k c lines bl sp' pf' pv σc V q s 897 j st) : Eventually (step1 Host.exe) (PkAt k c lines bl sp' pf' pv σc V q s (if j = 46 then 927 else 897) (j + 1)) st := by
  obtain ⟨H, K, rax, t4, O⟩ := Q
  have r12' := (K.regs .r12 (by simp [pcR])).trans r12
  have A' := K.arr he Hs hb (Sub.refl _) (show 8 * 9216 ≤ 73728 by decide) A fun _ _ ↦ ⟨id, id⟩
  have R1 : Reg1 c.dc st.data (tot + BitVec.ofNat 64 (8 * (6 * (48 * q + j))), 48) := (H.run.block_reg he hb).sub (by decide) (by show _ ≤ 73728; omega)
  refine H.goW hp he [(tot + BitVec.ofNat 64 (8 * (6 * (48 * q + j))), 48)] (gv (fun _ ↦ 0) (sumN V (48 * q + j)) []) okpcD ⟨rfl, trivial⟩ rfl ⟨R1, trivial⟩ (ap_ro (by simp)) trivial ?_ ⟨?_, trivial⟩ ⟨t4, trivial⟩ trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
  · refine NativeRustcX64.Sym.Cfg.allOf_of_forall fun w hw ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have hi := List.mem_range.mp hi
    dsimp only
    rw [ev_var, env_var, gv_b (by omega), Nat.add_sub_cancel_left]
    unfold sumN
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (uW_lt _ _)]
    show WordAt _ (tot + BitVec.ofNat 64 (8 * (6 * (48 * q + j))) + BitVec.ofNat 64 (8 * i)) 8 _
    rw [Prove.add_add_ofNat, show 8 * (6 * (48 * q + j)) + 8 * i = 8 * (6 * (48 * q + j) + i) by omega]
    exact A' _ (by omega)
  · show (Sym.bin _ _ _ _).eval _ = tot + BitVec.ofNat 64 (8 * (6 * (48 * q + j))) + BitVec.ofNat 64 32
    ev [r12', rax]
    rw [Prove.add_add_ofNat]
    congr 2; omega
  obtain ⟨t4₁, v0, v2⟩ := okR_sound W1 rfl rfl
  have rax1 := W1.sam rax (by simp [toPcD, ProveLayer.same])
  have K1 := K.tt ((W1.kf (rs := pcR) (by simp [toPcD, ProveLayer.same, pcR])).cover (by simp) fun ab h ↦ ⟨ab, by simp at h ⊢; exact .inl h, Nat.le_refl _, Nat.le_refl _⟩)
  have O1 : EsF st1.data.dmem (c.l + BitVec.ofNat 64 11472) j (redE V q) := O.agree fun i hi ↦ by
    rw [Prove.add_add_ofNat]
    exact W1.lst.frame (11472 + i) (by omega) fun ab h hq ↦ by obtain rfl := List.mem_singleton.mp h; dsimp only at hq; omega
  refine H1.goW hp he [] (vals [lm (redE V q j) 0, lm (redE V q j) 1, lm (redE V q j) 2]) (walkOk.ex (List.all_eq_true.mp okpcE j (List.mem_range.mpr hj))) trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) ⟨v2, rax1, trivial⟩ trivial trivial ⟨v0, t4₁, trivial⟩ trivial trivial
    ⟨ours0 rfl, trivial⟩ ⟨fun st2 H2 W2 ↦ .done _ ⟨by convert H2 using 1; show _ = Stop.ix (.at _); rfl, K1.tt (W2.kc rfl (by simp [toPcE, ProveLayer.same, pcR]) (by simp) (fun ab h ↦ ?_) fun _ h ↦ absurd h (heap0 rfl)),
      W2.reg (v := .lit (16 + 24 * (j + 1))) (by simp [toPcE]) rfl, W2.lanes (T := toPcE j) (rg := []) rfl (List.mem_singleton_self _), fun i hi ↦ ?_⟩, trivial⟩
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨(11472, 12600), by simp, by show 11472 ≤ _; omega, by show _ ≤ 12600; omega⟩
  · rcases Nat.lt_or_ge i j with h | h
    · refine EsF.agree (n := j) O1 (fun t ht ↦ ?_) i h
      rw [Prove.add_add_ofNat]
      refine W2.lst.frame _ (by omega) fun ab hab hq ↦ ?_
      rcases List.mem_cons.mp hab with rfl | hab
      · dsimp only at hq; omega
      · obtain rfl := List.mem_singleton.mp hab
        dsimp only at hq
        omega
    · obtain rfl : i = j := by omega
      have w0 := W2.fw (o := 11472 + 24 * i) (v := .var 0) (by simp [toPcE]) (x := lm (redE V q i) 0) rfl
      have w1 := W2.fw (o := 11480 + 24 * i) (v := .var 1) (by simp [toPcE]) (x := lm (redE V q i) 1) rfl
      have w2 := W2.fw (o := 11488 + 24 * i) (v := .var 2) (by simp [toPcE]) (x := lm (redE V q i) 2) rfl
      rw [Prove.add_add_ofNat]
      refine eAt_of3 ?_ ?_ ?_ <;> rw [Prove.add_add_ofNat]
      · exact w0
      · rw [show 11472 + 24 * i + 8 = 11480 + 24 * i by omega]; exact w1
      · rw [show 11472 + 24 * i + 16 = 11488 + 24 * i by omega]; exact w2

/-- **A pack's coefficients** in the frame, `893` to `927`. -/
theorem pk_row (hp : Placed Rows.layerCode k) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc 893 s) (hb : (tot, 73728) ∈ bl) (A : Arr 8 s.data.dmem tot 9216 (uW V)) {q : Nat} (hq : q < 32) (r12 : reg s.data .r12 = tot + BitVec.ofNat 64 (2304 * q)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 927 st' ∧ Ke c pcR [(0, 16), (11472, 12600)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st' ∧ EsF st'.data.dmem (c.l + BitVec.ofNat 64 11472) 47 (redE V q)) s := by
  have loop : ∀ m j, m + 1 + j = 47 → ∀ st, PkAt k c lines bl sp' pf' pv σc V q s 897 j st → Eventually (step1 Host.exe) (PkAt k c lines bl sp' pf' pv σc V q s 927 47) st := by
    intro m
    induction m with
    | zero =>
      intro j hj st Q
      obtain rfl : j = 46 := by omega
      exact pk_step hp he H.run hb A hq (by decide) r12 Q
    | succ m ih =>
      intro j hj st Q
      refine (pk_step hp he H.run hb A hq (by omega) r12 Q).bind fun st' Q' ↦ ?_
      rw [ite_eq_right (by omega)] at Q'
      exact ih (j + 1) (by omega) st' Q'
  obtain ⟨t1, t2, t3, t4⟩ := H.run.tab he
  refine H.goW hp he [(addrOf ".LCPI228_3", 16)] (fun _ ↦ 0) okpcC ⟨rfl, trivial⟩ rfl ⟨t1, trivial⟩ (ap_ro (by simp)) trivial ⟨?_, ?_, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial ⟨al_ok (r := 0) rfl t4, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.1]
    exact t2
  · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.2]
    exact t3
  exact (loop 46 0 rfl st1 ⟨H1, W1.kc rfl (by simp [toPcC, ProveLayer.same, pcR]) (by simp) (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ absurd h (heap0 rfl), W1.reg (v := .lit 16) (by simp [toPcC]) rfl, W1.lanes (T := toPcC) (rg := []) rfl (List.mem_singleton_self _),
    fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩).mono fun st' Q ↦ ⟨Q.at_, Q.ke, Q.out⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
