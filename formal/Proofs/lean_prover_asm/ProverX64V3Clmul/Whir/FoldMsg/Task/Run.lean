module

public import ProverX64V3Clmul.Whir.FoldMsg.Task.Lines
import all ProverX64V3Clmul.Whir.FoldMsg.Task.State
import all ProverX64V3Clmul.Whir.FoldMsg.Task.Checks
import all ProverX64V3Clmul.Whir.FoldMsg.Task.Walks

/-!
# `fold_and_msg_lsb`'s chunk closure meets its contract (x86-64)

`sE` the entry; `sL`, `sC` a stage to the return of the inner closure; `intoH`, `sH`, `sJ` a copy, `copy` both copies; `sR`, `sK` to the stage's end, `sA` the next stage; `sF` the
return. `taskRun`: **`TaskRun`**.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Task

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums sumsByte sumsByte_eq F192sAt f192Byte accW in_of noH edgeC num_eq nv_lit nv_add nv_mul nv_shl nv_shr nv_ite nv_lt nv_eq nv_eq8 nv_not nv_sub nv_and
  pv_add pv_add' pv_zero)
open ProverX64V3Clmul.Ntt.Transpose (firstOf or64 and_m64 and56)

set_option Elab.async false

variable [Host] {A : TaskAt} {F G : ℕ → F192} {r : F192} {S Sm : Nat} {m : MachineData} {s k ka kb : Nat} {h : Bool} {tr : MachineState → (MachineState → Prop) → Prop}

/-! ## Edges -/

omit [Host] in
/-- Each edge's ghosts are from `55` on. -/
theorem low {σ : List (Nat × Sym)} (h : σ ∈ [gL0, gCC false, gCC true, gH false, gH true, gHJ false, gHJ true, gHI false, gHI true, gAL, gAF]) : σ.all (fun p ↦ decide (55 ≤ p.1)) = true :=
  List.all_eq_true.mp lows σ h

omit [Host] in
/-- A ghost that an edge does not name is kept. -/
theorem gOf_off [Kraken.Labels] {σ : List (Nat × Sym)} {p : Nat → Bool} (h : σ.all (fun q ↦ p q.1) = true) {env : Env} {j : Nat} (hj : p j = false) : gOf σ env j = env.vars j := by
  have : sv σ j = .var j := by
    unfold sv
    rw [List.lookup_eq_none_iff.mpr fun q hq ↦ by
      have := List.all_eq_true.mp h q hq
      have hne : j ≠ q.1 := fun e ↦ by rw [← e, hj] at this; cases this
      simpa using hne]
    rfl
  unfold gOf
  rw [this]; rfl

/-- **An edge**, from a leaf that writes below the byte `L` of the frame. -/
theorem edgeT (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) {A' C : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 12752 (cx A S m).Out noH A' P g st) (hR : Regs (cx A S m) A' g) (hlow : ∀ j < 55, g j = gA A m j) {T : SState} (hm : Match (A'.envAt k g st.data) T st1.data)
    (hpc : st1.pc = Host.addrOf (k + C.i)) {σ : List (Nat × Sym)} {L : Nat} {new : List (Sym × Nat × Int)} (hok : edgeC σ A' C 5 T [(0, 0, L)] [(0, 0, L)] new = true)
    (hl : limC 12752 A' [(0, 0, L)] [(0, 0, L)] = true) (hσ : σ.all (fun p ↦ decide (55 ≤ p.1)) = true)
    (hR' : (∀ j < 55, gOf σ (A'.envAt k g st.data) j = gA A m j) → Regs (cx A S m) C (gOf σ (A'.envAt k g st.data)))
    (hal : ∀ q ∈ new, q.1.eval (C.envAt k (gOf σ (A'.envAt k g st.data)) st1.data) = (C.envAt k (gOf σ (A'.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP' : (∀ s o, SameOutside st.data.dmem st1.data.dmem (May A S m s o L)) → st1.data.df = st.data.df → (∀ j < 55, gOf σ (A'.envAt k g st.data) j = gA A m j) →
      P' (gOf σ (A'.envAt k g st.data)) st1.data) : Eventually tr (AtT k (cx A S m) C P') st1 := by
  have hlow' : ∀ j < 55, gOf σ (A'.envAt k g st.data) j = gA A m j := fun j hj ↦ (gOf_low hσ hj).trans (hlow j hj)
  obtain ⟨p1, -⟩ := places hp hS
  have hS' : 13672 ≤ S := hS
  refine .done _ ⟨_, edgeX (good hp hS) hA hR hm hpc hok hl (hR' hlow') hal (hP' (fun s o ↦ (hm.sameOutside_within hA.wf (edgeC_low hok).1).mono fun q hq ↦ ?_) hm.df hlow')⟩
  have := (lim0 hR hlow).1 hq
  exact .inl ⟨by unfold Fr at this; omega, this.2⟩

/-- What a leaf keeps that writes below the buffers. -/
theorem stay (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hs : s < tot A) {d d' : MachineData} {o : Bool → Nat} {buf buf' : Bool} (hbf : buf' = true → buf = true) (hK : Keep (cx A S m) d)
    (hM : Mem A F G r m s o buf d.dmem) (hsm : ∀ s o, SameOutside d.dmem d'.dmem (May A S m s o 416)) (hdf : d'.df = d.df) (ho : ∀ h, o h ≤ 24 * cnt A s) :
    Keep (cx A S m) d' ∧ Mem A F G r m s o buf' d'.dmem :=
  ⟨keep_step hp hS hs hK (hsm s o) (by decide) (hdf.trans hK.1), hM.step hp hS hs (hsm s o) (by decide) ho (fun h i h1 h2 ↦ by omega) fun h ↦ .inl ⟨hbf h, by decide⟩⟩

/-! ## The entry -/

/-- **The words that the function finds.** -/
theorem in_words (hp : TaskPre A F G r S m) {env : Env} (hv : ∀ j < 55, env.vars j = gA A m j) (hb : ∀ q, 1 ≤ q → q < 5 → env.base q = [0, A.env, rspOf m + 8#64, A.fl, gotAddr "memcpy"].getD q 0) :
    ∀ w ∈ inW, ∀ i < w.n, m.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval env) i) := by
  have hn := nums hp
  have nn : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun hx ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx
  have ws : ∀ {q j : Nat} {s : Sym}, env.base q = A.env → j < 6 → (s.eval env).toNat = [A.fp.toNat, A.N, A.rp.toNat, A.bp.toNat, A.N, A.fl.toNat].getD j 0 →
      ∀ i < 8, m.dmem.get? (env.base q + BitVec.ofNat 64 (8 * j + i)) = some (Sym.byteOf (s.eval env) i) := fun hb hj hv ↦ KeccakGkr.StepSums.word_bytes (envW hp _ hj) (by rw [hb]) hv
  have b1 : env.base 1 = A.env := hb 1 (by decide) (by decide)
  have b2 : env.base 2 = rspOf m + 8#64 := hb 2 (by decide) (by decide)
  have b3 : env.base 3 = A.fl := hb 3 (by decide) (by decide)
  have b4 : env.base 4 = gotAddr "memcpy" := hb 4 (by decide) (by decide)
  intro w hw
  simp only [inW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ws (j := 0) b1 (by decide) (congrArg _ (hv 30 (by decide)))
  · exact ws (j := 1) b1 (by decide) ((congrArg _ (hv 32 (by decide))).trans (nn (by omega)))
  · exact ws (j := 2) b1 (by decide) (congrArg _ (hv 33 (by decide)))
  · exact ws (j := 3) b1 (by decide) (congrArg _ (hv 31 (by decide)))
  · exact ws (j := 4) b1 (by decide) ((congrArg _ (hv 32 (by decide))).trans (nn (by omega)))
  · refine ws (j := 5) b1 (by decide) (congrArg _ ?_)
    show env.base 3 + 0#64 = _
    rw [b3]; exact BitVec.add_zero _
  · exact KeccakGkr.StepSums.word_bytes (off := 0) hp.len (by rw [b2]; exact BitVec.add_zero _) ((congrArg _ ((hv 8 (by decide)).trans ((gA_fixed.regs .r8).trans hp.r8))).trans (nn (by omega)))
  · intro i hi
    have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    show m.dmem.get? (env.base 3 + 0#64) = some (Sym.byteOf (env.vars 36) 0)
    rw [b3, BitVec.add_zero, hp.flag, hv 36 (by decide)]
    show _ = some (Sym.byteOf (if A.stream then 1 else 0) 0)
    cases A.stream <;> rfl
  · exact KeccakGkr.StepSums.word_bytes (off := 0) hp.got (by rw [b4]; exact BitVec.add_zero _) rfl

theorem atEntry (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) : At2 k m 12752 (cx A S m).Out noH cE (fun _ _ ↦ True) (gA A m) ⟨m, Host.addrOf k⟩ := by
  have hf : Fixed m 12752 (gA A m) := gA_fixed
  have b : ∀ q, 1 ≤ q → q < 5 → (cE.envAt k (gA A m) m).base q = [0, A.env, rspOf m + 8#64, A.fl, gotAddr "memcpy"].getD q 0 := fun q h1 h6 ↦ by
    have g4 : gA A m 4 = A.env := (hf.regs .rsi).trans hp.rsi
    interval_cases q <;> first | rfl | exact g4
  refine atCut (x := cx A S m) (good hp hS) hf (regs1 hp (fun _ _ ↦ rfl) (by decide +kernel)) rfl rfl (Cut2.match_of (fun p hq ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hq ↦ ?_)
    (al_arg rfl rfl fun _ _ ↦ rfl) (fun p hq ↦ by cases hq) (fun p hq ↦ by cases hq)) trivial
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hq
    have hr := (hf.regs q).symm
    cases q
    case rsp =>
      show rspOf m = gA A m 17 + BitVec.ofInt 64 ((12752 : Nat) : Int)
      rw [BitVec.ofInt_natCast]
      exact hf.base.symm
    case rsi => exact hr.trans (BitVec.add_zero _).symm
    all_goals exact hr
  · rcases List.mem_cons.mp hw with rfl | hw
    · show m.dmem.get? (gA A m 17 + BitVec.ofNat 64 (12752 + i)) = some (Sym.byteOf (gA A m 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
      refine get?_of_word (fun j hj ↦ ?_) hi
      have := hp.stack.2.2 (S + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · exact in_words hp (env := cE.envAt k (gA A m) m) (fun _ _ ↦ rfl) b w hw i hi
  · rw [List.mem_singleton.mp hq]; rfl

/-- The arguments' ghosts. -/
theorem args (hp : TaskPre A F G r S m) {g : Nat → BitVec 64} (hl : ∀ j < 55, g j = gA A m j) : g 2 = A.fc ∧ g 9 = A.bc ∧ g 8 = BitVec.ofNat 64 A.n ∧ g 3 = BitVec.ofNat 64 A.ci ∧ g 5 = A.out :=
  ⟨(hl 2 (by decide)).trans ((gA_fixed.regs .rcx).trans hp.rcx), (hl 9 (by decide)).trans ((gA_fixed.regs .r9).trans hp.r9), (hl 8 (by decide)).trans ((gA_fixed.regs .r8).trans hp.r8),
    (hl 3 (by decide)).trans ((gA_fixed.regs .rdx).trans hp.rdx), (hl 5 (by decide)).trans ((gA_fixed.regs .rdi).trans hp.rdi)⟩

/-- **The entry**: there is a stage. -/
theorem sE (hc : Placed FoldAndMsgLsbClosure0.code k) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hl : Lift tr (cx A S m).Rd (cx A S m).Wr) :
    Eventually tr (AtT k (cx A S m) cL (PL A F G r S m 0)) ⟨m, Host.addrOf k⟩ := by
  have hA := atEntry (k := k) hp hS
  have hn := nums hp
  have hlow : ∀ j < 55, gA A m j = gA A m j := fun _ _ ↦ rfl
  have hR := regs1 hp hlow (C := cE) (by decide +kernel)
  obtain ⟨g2, g9, g8, -, -⟩ := args hp hlow
  have v2 : (Sym.var 2).eval (cE.envAt k (gA A m) m) = A.fc := g2
  have v9 : (Sym.var 9).eval (cE.envAt k (gA A m) m) = A.bc := g9
  have v8 : (Sym.var 8).eval (cE.envAt k (gA A m) m) = BitVec.ofNat 64 A.n := g8
  have hT : totS.eval (cE.envAt k (gA A m) m) = BitVec.ofNat 64 (tot A) := nv_shr (nv_add v8 (nv_lit 255)) (by omega) (n := 8) (by decide)
  have h0 : 0 < tot A := by unfold tot; omega
  have hz := nv_eq hT (nv_lit 0) (by unfold tot; omega) (by decide)
  refine At2.walkR hl hc hA (hR.cutIn (good hp hS) hA.fixed) wE ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨-, hcd, -⟩
    have := of_decide_eq_true (hz.symm.trans hcd.1)
    omega
  · rintro st1 ⟨hm, -, hpc⟩
    obtain ⟨hv, ha⟩ := vL0_ok
    have dz : ∀ h, D A h 0 = ob A h := fun h ↦ BitVec.add_zero _
    have gv : ∀ {j : Nat} {t : Sym}, (j, t) ∈ vL0 → gOf gL0 (cE.envAt k (gA A m) m) j = t.eval (cE.envAt k (gA A m) m) := fun h ↦ valsC_get hv h
    refine edgeT hp hS hA hR hlow hm hpc kEL (by decide +kernel) (low (by simp)) (fun hl ↦ regs1 hp hl (by decide +kernel)) (fun q hq ↦ by cases hq) fun hsm hdf hl ↦ ⟨⟨?_, hl, .zero⟩, ?_, fun i hi ↦ ?_⟩
    · exact keep_step hp hS h0 ⟨hp.rule.df, .refl _ _⟩ (hsm 0 fun _ ↦ 0) (by decide) (hdf.trans hp.rule.df)
    · exact ⟨h0, (gv (t := .var 8) (by simp [vL0])).trans v8, (gv (t := add (.var 9) (.lit 56)) (by simp [vL0])).trans ((add_ev v9 (nv_lit 56)).trans (by rw [dz]; rfl)),
        (gv (t := .un .neg .W64 (.var 9)) (by simp [vL0])).trans ((neg_ev v9).trans (by rw [dz]; rfl)),
        (gv (t := add (.var 2) (.lit 56)) (by simp [vL0])).trans ((add_ev v2 (nv_lit 56)).trans (by rw [dz]; rfl)),
        (gv (t := .un .neg .W64 (.var 2)) (by simp [vL0])).trans ((neg_ev v2).trans (by rw [dz]; rfl)), (gv (t := .lit 0) (by simp [vL0])).trans rfl, (gv (t := totS) (by simp [vL0])).trans hT,
        (gv (t := add (.var 2) (.lit 32)) (by simp [vL0])).trans ((add_ev v2 (nv_lit 32)).trans (by rw [dz]; rfl)),
        (gv (t := add (.var 9) (.lit 32)) (by simp [vL0])).trans ((add_ev v9 (nv_lit 32)).trans (by rw [dz]; rfl)), (gv (t := .var 9) (by simp [vL0])).trans (v9.trans (dz true).symm),
        (gv (t := .var 2) (by simp [vL0])).trans (v2.trans (dz false).symm)⟩
    · refine (accC_get ha hi).trans ?_
      rw [show U A F G r 0 = szero by unfold U; rw [show min (A.n / 2) (128 * 0) = 0 by omega]; rfl, accW_zero hi]; rfl

/-! ## A stage's start -/

section
variable {env : Env}

/-- The stage's count, as the code finds it from the elements done. -/
theorem cnt_ev (hp : TaskPre A F G r S m) (hs : s < tot A) (v8 : env.vars 8 = BitVec.ofNat 64 A.n) (v65 : env.vars 65 = BitVec.ofNat 64 (256 * s)) : cntS.eval env = BitVec.ofNat 64 (cnt A s) := by
  have hn := nums hp
  have hc := cnt_le hs
  have h1 := nv_sub (a := .var 8) (b := .var 65) (E := env) v8 v65 (by omega)
  refine (nv_ite (nv_not (nv_lt h1 (nv_lit 256) (by omega) (by decide))) (nv_lit 256) h1).trans (num_eq ?_)
  unfold cnt
  split <;> omega

/-- The bytes before the first line, from the registers that move with the stage. -/
theorem first_ev (hp : TaskPre A F G r S m) (hs : s < tot A) (h : Bool) {a b : Nat} (v60 : env.vars 60 = BitVec.ofNat 64 (A.n - 256 * s)) (ha : env.vars a = -D A h s)
    (hb : env.vars b = D A h s + BitVec.ofNat 64 56) : (mns byteS (add (.var a) (lineS (.var b)))).eval env = BitVec.ofNat 64 (fst A h s) := by
  have hn := nums hp
  have hc := cnt_le hs
  have v60 : (Sym.var 60).eval env = BitVec.ofNat 64 (A.n - 256 * s) := v60
  have h1 := nv_ite (nv_lt v60 (nv_lit 256) (by omega) (by decide)) v60 (nv_lit 256)
  have h2 := nv_shl32' (n := 3) h1 (by split <;> omega) (by decide)
  have h3 : byteS.eval env = BitVec.ofNat 64 (24 * cnt A s) := (add_ev h2 (nv_mul h2 2)).trans ((BitVec.ofNat_add _ _).symm.trans (num_eq (by unfold cnt; split <;> omega)))
  refine fst_ev h3 ((add_ev (show (Sym.var a).eval env = _ from ha) (and_ev (show (Sym.var b).eval env = _ from hb))).trans (Eq.trans ?_ (gap_bv (Ds hp hs h).2.1))) (by omega)
  rw [BitVec.add_comm, BitVec.sub_eq_add_neg]

end

/-- **A stage's start**: no panic, and the call, by the stream flag. -/
theorem sL (hc : Placed FoldAndMsgLsbClosure0.code k) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hl : Lift tr (cx A S m).Rd (cx A S m).Wr) {st : MachineState}
    (hA : AtT k (cx A S m) cL (PL A F G r S m s) st) : Eventually tr (AtT k (cx A S m) (cC A.stream) (PC A F G r S m A.stream s)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have a := hP.at'
  have hs := a.lt
  have hn := nums hp
  have hcl := cnt_le hs
  have hR := regs1 hp hP.low (C := cL) (by decide +kernel)
  obtain ⟨g2, g9, g8, g3, -⟩ := args hp hP.low
  have hcn := cnt_ev (env := cL.envAt k g st.data) hp hs g8 a.g65
  have v65 : (Sym.var 65).eval (cL.envAt k g st.data) = BitVec.ofNat 64 (256 * s) := a.g65
  have v8 : (Sym.var 8).eval (cL.envAt k g st.data) = BitVec.ofNat 64 A.n := g8
  have v3 : (Sym.var 3).eval (cL.envAt k g st.data) = BitVec.ofNat 64 A.ci := g3
  have ov : (over (add cntS (.var 65)) (.var 8)).eval (cL.envAt k g st.data) = false := over_ev (nv_add hcn v65) v8 (by omega) (by omega) (by omega)
  have fl : plainS.eval (cL.envAt k g st.data) = !A.stream := by
    have h36 : g 36 = if A.stream then 1 else 0 := (hP.low 36 (by decide)).trans rfl
    show CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (g 36)) 0#64 = _
    rw [h36]
    cases A.stream <;> decide
  have out : ∀ {T : SState} {h : Bool} {st1 : MachineState}, A.stream = h → Match (cL.envAt k g st.data) T st1.data → st1.pc = Host.addrOf (k + (cC h).i) →
      edgeC (gCC h) cL (cC h) 5 T dirtyL dirtyL [] = true → Eventually tr (AtT k (cx A S m) (cC h) (PC A F G r S m h s)) st1 := fun {T h st1} e hm hpc hok ↦ by
    have hv := vC_ok h
    have gv : ∀ {j : Nat} {t : Sym}, (j, t) ∈ vC h → gOf (gCC h) (cL.envAt k g st.data) j = t.eval (cL.envAt k g st.data) := fun h ↦ valsC_get hv h
    have hσ : (gCC h).all (fun p ↦ decide (55 ≤ p.1)) = true := by cases h <;> exact low (by simp)
    have same : ∀ j, 60 ≤ j → (j < 71 ∨ 80 ≤ j) → gOf (gCC h) (cL.envAt k g st.data) j = g j := fun j h1 h2 ↦
      gOf_off (p := fun j ↦ decide (j ∈ (vC h).map (·.1))) (only.1 h) (by cases h <;> (simp [vC]; omega))
    have el : elS.eval (cL.envAt k g st.data) = BitVec.ofNat 64 (2048 * A.ci + 256 * s) := (nv_add (nv_shl v3 (n := 11) (by decide)) v65).trans (num_eq (by omega))
    have ob' : ∀ {u : Nat} {B : BitVec 64}, g u = B → (add (.var u) offB).eval (cL.envAt k g st.data) = B + BitVec.ofNat 64 (6144 * s) := fun hu ↦
      (add_ev hu ((nv_add (nv_mul v65 8) (nv_mul (nv_mul v65 8) 2)).trans (num_eq (show _ = 6144 * s by omega))))
    refine edgeT hp hS hA hR hP.low hm hpc hok (by decide +kernel) hσ (fun hl ↦ regs1 hp hl (by cases h <;> decide +kernel)) (fun q hq ↦ by cases hq) fun hsm hdf hl ↦ ?_
    obtain ⟨k1, k2⟩ := stay (buf' := false) hp hS hs id hP.keep hP.mem hsm hdf fun _ ↦ Nat.zero_le _
    refine ⟨⟨⟨k1, hl, k2⟩, ?_, fun i hi ↦ (same _ (by omega) (by omega)).trans (hP.acc i hi)⟩, e, (gv (t := cntS) (by cases h <;> simp [vC])).trans hcn,
      (gv (t := add elS elS) (by cases h <;> simp [vC])).trans ((nv_add el el).trans (num_eq (by unfold TaskAt.s; omega))),
      (gv (t := add (add cntS elS) (add cntS elS)) (by cases h <;> simp [vC])).trans ((nv_add (nv_add hcn el) (nv_add hcn el)).trans (num_eq (by unfold TaskAt.s; omega))), fun e' ↦ ?_, fun e' ↦ ?_⟩
    · exact ⟨hs, (same _ (by decide) (by decide)).trans a.g60, (same _ (by decide) (by decide)).trans a.g61, (same _ (by decide) (by decide)).trans a.g62, (same _ (by decide) (by decide)).trans a.g63,
        (same _ (by decide) (by decide)).trans a.g64, (same _ (by decide) (by decide)).trans a.g65, (same _ (by decide) (by decide)).trans a.g66, (same _ (by decide) (by decide)).trans a.g67,
        (same _ (by decide) (by decide)).trans a.g68, (same _ (by decide) (by decide)).trans a.g69, (same _ (by decide) (by decide)).trans a.g70⟩
    · subst e'
      exact ⟨(gv (t := add (.var 2) offB) (by simp [vC])).trans (ob' g2), (gv (t := add (.var 9) offB) (by simp [vC])).trans (ob' g9)⟩
    · subst e'
      exact ⟨(gv (j := 71) (by simp [vC])).trans (first_ev hp hs false a.g60 a.g64 a.g63), (gv (j := 72) (by simp [vC])).trans (first_ev hp hs true a.g60 a.g62 a.g61)⟩
  refine At2.walkR hl hc hA (hR.cutIn (good hp hS) hA.fixed) wL ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨-, hcd, -⟩; exact absurd (ov.symm.trans hcd.1) (by decide)
  · rintro st1 ⟨-, hcd, -⟩; exact absurd (ov.symm.trans hcd.1) (by decide)
  · rintro st1 ⟨hm, hcd, hpc⟩
    have e : A.stream = false := by have := fl.symm.trans hcd.2.2.1; revert this; cases A.stream <;> simp
    rw [e]
    exact out e hm hpc (kLC false)
  · rintro st1 ⟨hm, hcd, hpc⟩
    have e : A.stream = true := by have := fl.symm.trans hcd.1; revert this; cases A.stream <;> simp
    rw [e]
    exact out e hm hpc (kLC true)

/-! ## A copy -/

/-- **Into a copy**: the `memcpy` of the bytes before the first line. -/
theorem intoH (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hs : s < tot A) {C : X64.Conf} (hmc : X64.MemcpyR C Sm) (hSm : Sm + 12736 ≤ S) (hRd : ∀ q, (cx A S m).Rd q → C.Rd q)
    (hWr : ∀ q, (cx A S m).Wr q → C.Wr q) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 12752 (cx A S m).Out noH (cB h) P g st) (hR : Regs (cx A S m) (cB h) g) (hPg : Pg A F G r S m s (oo (24 * cnt A s) h 0) true g st.data)
    (hm : Match ((cB h).envAt k g st.data) (SB h) st1.data) (hpc : Stop.Ok ((cB h).envAt k g st.data) k st1 (.call "memcpy" (cH h).i))
    (hb : (bS h).eval ((cB h).envAt k g st.data) = BitVec.ofNat 64 (24 * cnt A s)) (hd : (dS h).eval ((cB h).envAt k g st.data) = D A h s)
    (hcp : gOf (gH h) ((cB h).envAt k g st.data) 74 = BitVec.ofNat 64 (fst A h s) → gOf (gH h) ((cB h).envAt k g st.data) 76 = BitVec.ofNat 64 (24 * cnt A s - fst A h s) →
      gOf (gH h) ((cB h).envAt k g st.data) 79 = D A h s → Cp A F G r h s (gOf (gH h) ((cB h).envAt k g st.data))) :
    Eventually C.tr (AtT k (cx A S m) (cH h) (Py A F G r S m h s (fst A h s))) st1 := by
  obtain ⟨p1, -⟩ := places hp hS
  have hS' : 13672 ≤ S := hS
  have hn := nums hp
  have hcl := cnt_le hs
  obtain ⟨n1, -⟩ := lns_nums hp hs h
  have hw : writesWithin (SB h) dirtyL = true := by
    have := cBH h
    unfold callOk2 at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hsm : ∀ s o, SameOutside st.data.dmem st1.data.dmem (May A S m s o 416) := fun s o ↦ (hm.sameOutside_within hA.wf hw).mono fun q hq ↦ by
    have := (lim0 hR hPg.low).1 hq
    exact .inl ⟨by unfold Fr at this; omega, this.2⟩
  obtain ⟨k1, k2⟩ := stay hp hS hs id hPg.keep hPg.mem hsm hm.df fun _ ↦ oo_le (Nat.zero_le _) _ _
  have hf : (fstS h).eval ((cB h).envAt k g st.data) = BitVec.ofNat 64 (fst A h s) := by
    refine fst_ev hb ((sub_ev (and_ev (add_ev (nv_lit 56) hd)) hd).trans ?_) (by omega)
    rw [BitVec.add_comm]
    exact gap_bv (Ds hp hs h).2.1
  obtain ⟨r1, r2, r3, r4⟩ := regsB_ok h
  have hv := vH_ok h
  have gv : ∀ {j : Nat} {t : Sym}, (j, t) ∈ vH h → gOf (gH h) ((cB h).envAt k g st.data) j = t.eval ((cB h).envAt k g st.data) := fun h ↦ valsC_get hv h
  have cp := hcp ((gv (t := fstS h) (by cases h <;> simp [vH])).trans hf)
    ((gv (t := .bin .sub .W64 (bS h) (fstS h)) (by cases h <;> simp [vH])).trans (nv_sub hb hf n1)) ((gv (t := dS h) (by cases h <;> simp [vH])).trans hd)
  refine callC (h := h) (x := 0) (len := fst A h s) hp hS hs hmc hSm hRd hWr hA hR hPg.low hm hpc (cBH h) (cov.2.1 h) (by cases h <;> rfl) ⟨by cases h <;> rfl, by cases h <;> rfl, by cases h <;> rfl⟩
    (by cases h <;> exact low (by simp)) k1 k2 r1 ?_ ?_ ?_ (by omega) fun d2 q1 q2 q3 ↦ ⟨⟨q1, q3, by rw [Nat.zero_add] at q2; exact q2⟩, cp⟩
  · exact ((hm.regs _ _ r2).trans hd).trans (BitVec.add_zero _).symm
  · exact (hm.regs _ _ r3).trans (ptr0 hR hPg.low _)
  · rw [show reg st1.data .rdx = _ from (hm.regs _ _ r4).trans hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **After those bytes**: the loop over the lines, or none. -/
theorem sH (hc : Placed FoldAndMsgLsbClosure0.code k) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hl : Lift tr (cx A S m).Rd (cx A S m).Wr) {st : MachineState}
    (hA : AtT k (cx A S m) (cH h) (Py A F G r S m h s (fst A h s)) st) : Eventually tr (AtT k (cx A S m) (cJ h) (PJ A F G r S m h s)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have a := hP.cp.at'
  have hs := a.lt
  have hn := nums hp
  have hcl := cnt_le hs
  obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ := lns_nums hp hs h
  have hR := regs1 hp hP.low (C := cH h) (by cases h <;> decide +kernel)
  have hL : linesS.eval ((cH h).envAt k g st.data) = BitVec.ofNat 64 (lns A h s) := by
    have v76 : (Sym.var 76).eval ((cH h).envAt k g st.data) = BitVec.ofNat 64 (24 * cnt A s - fst A h s) := hP.cp.g76
    refine (nv_and (w := .W64) (m := 18446744073709551552) v76 (by decide) (by decide)).trans (num_eq ?_)
    exact and_m64 (by omega)
  have hz := nv_eq hL (nv_lit 0) (by omega) (by decide)
  have same : ∀ {σ : List (Nat × Sym)}, σ.all (fun p ↦ decide (102 ≤ p.1)) = true → ∀ j < 102, gOf σ ((cH h).envAt k g st.data) j = g j := fun h j hj ↦ gOf_low h hj
  have cp' : ∀ {σ : List (Nat × Sym)}, σ.all (fun p ↦ decide (102 ≤ p.1)) = true → (∀ i < 12, gOf σ ((cH h).envAt k g st.data) (120 + i) = g (120 + i)) → Cp A F G r h s (gOf σ ((cH h).envAt k g st.data)) :=
    fun hσ h12 ↦ by
      have e := same hσ
      have c := hP.cp
      exact ⟨⟨hs, (e _ (by decide)).trans a.g60, (e _ (by decide)).trans a.g61, (e _ (by decide)).trans a.g62, (e _ (by decide)).trans a.g63, (e _ (by decide)).trans a.g64, (e _ (by decide)).trans a.g65,
        (e _ (by decide)).trans a.g66, (e _ (by decide)).trans a.g67, (e _ (by decide)).trans a.g68, (e _ (by decide)).trans a.g69, (e _ (by decide)).trans a.g70⟩,
        fun i hi ↦ (e _ (by omega)).trans (c.acc i hi), fun i hi ↦ (h12 i hi).trans (c.out i hi), ⟨(e _ (by decide)).trans c.fst.g71, (e _ (by decide)).trans c.fst.g72⟩, (e _ (by decide)).trans c.g74,
        (e _ (by decide)).trans c.g75, (e _ (by decide)).trans c.g76, (e _ (by decide)).trans c.g77, (e _ (by decide)).trans c.g78, (e _ (by decide)).trans c.g79⟩
  have h12 : ∀ {σ : List (Nat × Sym)}, σ.all (fun p ↦ decide (p.1 < 120)) = true → ∀ i < 12, gOf σ ((cH h).envAt k g st.data) (120 + i) = g (120 + i) := fun h i _ ↦
    gOf_off (p := fun j ↦ decide (j < 120)) h (by simp)
  have hKM := fun {st1 : MachineState} (hsm : ∀ s o, SameOutside st.data.dmem st1.data.dmem (May A S m s o 416)) (hdf : st1.data.df = st.data.df) ↦
    stay (buf' := true) hp hS hs id hP.keep hP.mem hsm hdf fun _ ↦ oo_le n1 _ _
  refine At2.walkR hl hc hA (hR.cutIn (good hp hS) hA.fixed) (rH h) ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hcd, hpc⟩
    have h0 : lns A h s = 0 := of_decide_eq_true (hz.symm.trans hcd.1)
    refine edgeT hp hS hA hR hP.low hm hpc (kHJ h) (by cases h <;> decide +kernel) (by cases h <;> exact low (by simp)) (fun hl ↦ regs1 hp hl (by cases h <;> decide +kernel)) (fun q hq ↦ by cases hq)
      fun hsm hdf hl ↦ ?_
    obtain ⟨k1, k2⟩ := hKM hsm hdf
    exact ⟨⟨⟨k1, hl, by rw [h0]; exact k2⟩, cp' (only.2.2.2 h) (h12 (by cases h <;> decide +kernel))⟩, (valsC_get (vI_ok h).2 (List.mem_singleton_self _)).trans hL⟩
  · rintro st1 ⟨hm, hcd, hpc⟩
    have h0 : ¬ lns A h s = 0 := of_decide_eq_false (hz.symm.trans hcd.1)
    have gv : ∀ {j : Nat} {t : Sym}, (j, t) ∈ vI h → gOf (gHI h) ((cH h).envAt k g st.data) j = t.eval ((cH h).envAt k g st.data) := fun q ↦ valsC_get (vI_ok h).1 q
    have vf : (frS h).eval ((cH h).envAt k g st.data) = BitVec.ofNat 64 (fst A h s) := by cases h <;> [exact hP.cp.fst.g71; exact hP.cp.fst.g72]
    have v69 : (Sym.var (if h then 69 else 70)).eval ((cH h).envAt k g st.data) = D A h s := by cases h <;> [exact a.g70; exact a.g69]
    have v67 : (Sym.var (if h then 68 else 67)).eval ((cH h).envAt k g st.data) = D A h s + BitVec.ofNat 64 32 := by cases h <;> [exact a.g67; exact a.g68]
    refine Eventually.bindR (edgeT (C := cI h) (P' := PI A F G r S m h s) hp hS hA hR hP.low hm hpc (kHI h) (by cases h <;> decide +kernel) (by cases h <;> exact low (by simp))
      (fun hl ↦ regs1 hp hl (by cases h <;> decide +kernel)) (fun q hq ↦ by cases hq) fun hsm hdf hl ↦ ?_) fun _ ↦ sI hc hp hS hl
    obtain ⟨k1, k2⟩ := hKM hsm hdf
    refine ⟨⟨⟨k1, hl, k2⟩, cp' (only.2.2.1 h) (h12 (by cases h <;> decide +kernel))⟩, by omega, (gv (by simp [vI])).trans (add_ev v69 vf), (gv (by simp [vI]; rfl)).trans ?_, (gv (by simp [vI]; rfl)).trans ?_,
      (gv (by simp [vI])).trans hL⟩
    · refine (add_ev vf (ptr0 hR hP.low _)).trans ?_
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    · refine (add_ev vf v67).trans ?_
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The rest**: the last `memcpy`. -/
theorem sJ (hc : Placed FoldAndMsgLsbClosure0.code k) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) {C : X64.Conf} (hmc : X64.MemcpyR C Sm) (hSm : Sm + 12736 ≤ S)
    (hRd : ∀ q, (cx A S m).Rd q → C.Rd q) (hWr : ∀ q, (cx A S m).Wr q → C.Wr q) (hl : Lift C.tr (cx A S m).Rd (cx A S m).Wr) {st : MachineState}
    (hA : AtT k (cx A S m) (cJ h) (PJ A F G r S m h s) st) : Eventually C.tr (AtT k (cx A S m) (cK h) (Py A F G r S m h s (24 * cnt A s))) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hs := hP.cp.at'.lt
  have hn := nums hp
  have hcl := cnt_le hs
  have hS' : 13672 ≤ S := hS
  obtain ⟨p1, -⟩ := places hp hS
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := lns_nums hp hs h
  have hR := regs1 hp hP.low (C := cJ h) (by cases h <;> decide +kernel)
  refine At2.walkR hl hc hA (hR.cutIn (good hp hS) hA.fixed) (rJ h) ⟨by cases h <;> rfl, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hw : writesWithin (SJ h) dirtyL = true := by
    have := cJK h
    unfold callOk2 at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hsm : ∀ s o, SameOutside st.data.dmem st1.data.dmem (May A S m s o 416) := fun s o ↦ (hm.sameOutside_within hA.wf hw).mono fun q hq ↦ by
    have := (lim0 hR hP.low).1 hq
    exact .inl ⟨by unfold Fr at this; omega, this.2⟩
  obtain ⟨k1, k2⟩ := stay hp hS hs id hP.keep hP.mem hsm hm.df fun _ ↦ oo_le n3 _ _
  have ho : orS.eval ((cJ h).envAt k g st.data) = BitVec.ofNat 64 (fst A h s + lns A h s) := by
    show BinOp.apply .or .W64 (g 105) (g 74) = _
    simp only [BinOp.apply, low_W64, ext_W64, hP.g105, hP.cp.g74]
    show (BitVec.ofNat 64 (lns A h s) ||| BitVec.ofNat 64 (fst A h s) : BitVec 64) = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), or64 n4 n2, Nat.add_comm]
  obtain ⟨r1, r2, r3, r4⟩ := regsJ_ok h
  have hbo : 24 ≤ bufO h := by cases h <;> decide
  refine callC (h := h) (x := fst A h s + lns A h s) (len := (24 * cnt A s - fst A h s) % 64) hp hS hs hmc hSm hRd hWr hA hR hP.low hm hpc (cJK h) (cov.2.2 h) (by cases h <;> rfl)
    ⟨by cases h <;> rfl, by cases h <;> rfl, by cases h <;> rfl⟩ rfl k1 k2 r1 ?_ ?_ ?_ (by omega) fun d2 q1 q2 q3 ↦ ⟨⟨q1, q3, ?_⟩, hP.cp⟩
  · refine ((hm.regs _ _ r2).trans (add_ev ho hP.cp.g79)).trans (BitVec.add_comm _ _)
  · refine ((hm.regs _ _ r3).trans (add_ev (nv_lit _) (add_ev (ptr0 hR hP.low 24) ho))).trans ?_
    rw [BitVec.add_comm, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2; omega
  · rw [show reg st1.data .rdx = _ from (hm.regs _ _ r4).trans (nv_and (w := .W32) (m := 56) (show (Sym.var 76).eval ((cJ h).envAt k g st.data) = _ from hP.cp.g76) (by decide) (by decide)), BitVec.toNat_ofNat, and56 (by omega), Nat.mod_eq_of_lt (by omega)]
  · rwa [show fst A h s + lns A h s + (24 * cnt A s - fst A h s) % 64 = 24 * cnt A s by omega] at q2

/-- **Both copies.** -/
theorem copy (hc : Placed FoldAndMsgLsbClosure0.code k) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) {C : X64.Conf} (hmc : X64.MemcpyR C Sm) (hSm : Sm + 12736 ≤ S)
    (hRd : ∀ q, (cx A S m).Rd q → C.Rd q) (hWr : ∀ q, (cx A S m).Wr q → C.Wr q) (hl : Lift C.tr (cx A S m).Rd (cx A S m).Wr) {st : MachineState}
    (hA : AtT k (cx A S m) (cR true) (PR A F G r S m true s) st) : Eventually C.tr (AtT k (cx A S m) (cK true) (Py A F G r S m true s (24 * cnt A s))) st := by
  have both : ∀ {h : Bool} {st : MachineState}, AtT k (cx A S m) (cH h) (Py A F G r S m h s (fst A h s)) st → Eventually C.tr (AtT k (cx A S m) (cK h) (Py A F G r S m h s (24 * cnt A s))) st := fun hA ↦
    (sH hc hp hS hl hA).bindR fun _ ↦ sJ hc hp hS hmc hSm hRd hWr hl
  have hn := nums hp
  refine (show Eventually C.tr (AtT k (cx A S m) (cH false) (Py A F G r S m false s (fst A false s))) st from ?_).bindR fun _ h1 ↦ (both h1).bindR fun st2 h2 ↦ Eventually.bindR ?_ fun _ ↦ both
  · obtain ⟨g, hA⟩ := hA
    have hP := hA.p
    have a := hP.at'
    have hs := a.lt
    have hcl := cnt_le hs
    obtain ⟨g2, -, g8, -⟩ := args hp hP.low
    have hR := regs1 hp hP.low (C := cR true) (by decide +kernel)
    have v73 : (Sym.var 73).eval ((cR true).envAt k g st.data) = BitVec.ofNat 64 (cnt A s) := hP.g73
    have v65 : (Sym.var 65).eval ((cR true).envAt k g st.data) = BitVec.ofNat 64 (256 * s) := a.g65
    have ov : (over (add (.var 73) (.var 65)) (.var 8)).eval ((cR true).envAt k g st.data) = false := over_ev (nv_add v73 v65) g8 (by omega) (by omega) (by omega)
    have same : ∀ j, 60 ≤ j → (j < 74 ∨ 80 ≤ j) → gOf (gH false) ((cR true).envAt k g st.data) j = g j := fun j h1 h2 ↦
      gOf_off (p := fun j ↦ decide (j ∈ (vH false).map (·.1))) (only.2.1 false) (by simp [vH]; omega)
    have gv : ∀ {j : Nat} {t : Sym}, (j, t) ∈ vH false → gOf (gH false) ((cR true).envAt k g st.data) j = t.eval ((cR true).envAt k g st.data) := fun q ↦ valsC_get (vH_ok false) q
    have hb : (bS false).eval ((cR true).envAt k g st.data) = BitVec.ofNat 64 (24 * cnt A s) :=
      (nv_add (nv_shl v73 (n := 3) (by decide)) (nv_mul (nv_shl v73 (n := 3) (by decide)) 2)).trans (num_eq (by omega))
    have h3 : (x3 (.var 65)).eval ((cR true).envAt k g st.data) = BitVec.ofNat 64 (768 * s) := (nv_add v65 (nv_mul v65 2)).trans (num_eq (by omega))
    refine At2.walkR hl hc hA (hR.cutIn (good hp hS) hA.fixed) wR1 ⟨trivial, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
    · rintro st1 ⟨-, hcd, -⟩; exact absurd (ov.symm.trans hcd.1) (by decide)
    · rintro st1 ⟨hm, -, hpc⟩
      refine intoH (h := false) hp hS hs hmc hSm hRd hWr hA hR ⟨hP.keep, hP.low, by rw [← oo_none]; exact hP.mem⟩ hm hpc hb ((add_ev (show (Sym.var 2).eval ((cR true).envAt k g st.data) = _ from g2) (nv_mul h3 8)).trans (by rw [show 768 * s * 8 = 6144 * s by omega]; rfl))
        fun h74 h76 h79 ↦ ?_
      exact ⟨⟨hs, (same _ (by decide) (by decide)).trans a.g60, (same _ (by decide) (by decide)).trans a.g61, (same _ (by decide) (by decide)).trans a.g62, (same _ (by decide) (by decide)).trans a.g63,
        (same _ (by decide) (by decide)).trans a.g64, (same _ (by decide) (by decide)).trans a.g65, (same _ (by decide) (by decide)).trans a.g66, (same _ (by decide) (by decide)).trans a.g67,
        (same _ (by decide) (by decide)).trans a.g68, (same _ (by decide) (by decide)).trans a.g69, (same _ (by decide) (by decide)).trans a.g70⟩,
        fun i hi ↦ (same _ (by omega) (by omega)).trans (hP.acc i hi), fun i hi ↦ (same _ (by omega) (by omega)).trans (hP.out i hi),
        ⟨(same _ (by decide) (by decide)).trans (hP.fst rfl).g71, (same _ (by decide) (by decide)).trans (hP.fst rfl).g72⟩, h74, (gv (t := bS false) (by simp [vH])).trans hb, h76,
        (gv (t := add (.var 73) (.var 65)) (by simp [vH])).trans ((nv_add v73 v65).trans (num_eq (by omega))), (gv (t := x3 (.var 65)) (by simp [vH])).trans h3, h79⟩
  · obtain ⟨g, hA⟩ := h2
    have hP := hA.p
    have c := hP.cp
    have a := c.at'
    have hs := a.lt
    have hcl := cnt_le hs
    obtain ⟨-, g9, g8, -⟩ := args hp hP.low
    have hR := regs1 hp hP.low (C := cK false) (by decide +kernel)
    have ov : (over (.var 77) (.var 8)).eval ((cK false).envAt k g st2.data) = false := over_ev c.g77 g8 (by omega) (by omega) (by omega)
    have same : ∀ j, j ≠ 74 → j ≠ 76 → j ≠ 79 → gOf (gH true) ((cK false).envAt k g st2.data) j = g j := fun j h1 h2 h3 ↦
      gOf_off (p := fun j ↦ decide (j ∈ (vH true).map (·.1))) (only.2.1 true) (by simp [vH]; omega)
    refine At2.walkR hl hc hA (hR.cutIn (good hp hS) hA.fixed) wK0 ⟨trivial, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
    · rintro st1 ⟨-, hcd, -⟩; exact absurd (ov.symm.trans hcd.1) (by decide)
    · rintro st1 ⟨hm, -, hpc⟩
      refine intoH (h := true) hp hS hs hmc hSm hRd hWr hA hR ⟨hP.keep, hP.low, by rw [← oo_mid]; exact hP.mem⟩ hm hpc c.g75 ((add_ev (show (Sym.var 9).eval ((cK false).envAt k g st2.data) = _ from g9) (nv_mul (show (Sym.var 78).eval ((cK false).envAt k g st2.data) = _ from c.g78) 8)).trans (by
        rw [show 768 * s * 8 = 6144 * s by omega]; rfl)) fun h74 h76 h79 ↦ ?_
      have e := fun (j : Nat) (h : j ≠ 74 ∧ j ≠ 76 ∧ j ≠ 79) ↦ same j h.1 h.2.1 h.2.2
      exact ⟨⟨hs, (e _ (by decide)).trans a.g60, (e _ (by decide)).trans a.g61, (e _ (by decide)).trans a.g62, (e _ (by decide)).trans a.g63, (e _ (by decide)).trans a.g64, (e _ (by decide)).trans a.g65,
        (e _ (by decide)).trans a.g66, (e _ (by decide)).trans a.g67, (e _ (by decide)).trans a.g68, (e _ (by decide)).trans a.g69, (e _ (by decide)).trans a.g70⟩,
        fun i hi ↦ (e _ (by omega)).trans (c.acc i hi), fun i hi ↦ (e _ (by omega)).trans (c.out i hi), ⟨(e _ (by decide)).trans c.fst.g71, (e _ (by decide)).trans c.fst.g72⟩, h74,
        (e _ (by decide)).trans c.g75, h76, (e _ (by decide)).trans c.g77, (e _ (by decide)).trans c.g78, h79⟩

/-! ## A stage's end -/

/-- **From the inner closure's return**, its output in the chunks. -/
theorem sR (hc : Placed FoldAndMsgLsbClosure0.code k) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hl : Lift tr (cx A S m).Rd (cx A S m).Wr) {st : MachineState}
    (hA : AtT k (cx A S m) (cR false) (PR A F G r S m false s) st) : Eventually tr (AtT k (cx A S m) cA (PA A F G r S m s)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hR := regs1 hp hP.low (C := cR false) (by decide +kernel)
  refine At2.walkR hl hc hA (hR.cutIn (good hp hS) hA.fixed) wR0 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  refine edgeT hp hS hA hR hP.low hm hpc kRA (by decide +kernel) rfl (fun hl ↦ regs1 hp hl (by decide +kernel)) (fun q hq ↦ by cases hq) fun hsm hdf hl ↦ ?_
  obtain ⟨k1, k2⟩ := stay (buf' := false) hp hS hP.at'.lt id hP.keep hP.mem hsm hdf fun _ ↦ Nat.le_refl _
  exact ⟨⟨k1, hl, k2⟩, hP.at', hP.acc, hP.out⟩

/-- **From the second copy.** -/
theorem sK (hc : Placed FoldAndMsgLsbClosure0.code k) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hl : Lift tr (cx A S m).Rd (cx A S m).Wr) {st : MachineState}
    (hA : AtT k (cx A S m) (cK true) (Py A F G r S m true s (24 * cnt A s)) st) : Eventually tr (AtT k (cx A S m) cA (PA A F G r S m s)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hR := regs1 hp hP.low (C := cK true) (by decide +kernel)
  refine At2.walkR hl hc hA (hR.cutIn (good hp hS) hA.fixed) wK1 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  refine edgeT hp hS hA hR hP.low hm hpc kKA (by decide +kernel) rfl (fun hl ↦ regs1 hp hl (by decide +kernel)) (fun q hq ↦ by cases hq) fun hsm hdf hl ↦ ?_
  obtain ⟨k1, k2⟩ := stay (buf' := false) hp hS hP.cp.at'.lt (fun h ↦ by cases h) hP.keep hP.mem hsm hdf fun _ ↦ oo_le (Nat.le_refl _) _ _
  rw [oo_all] at k2
  exact ⟨⟨k1, hl, k2⟩, hP.cp.at', hP.cp.acc, hP.cp.out⟩

omit [Host] in
/-- The sums with the stage's. -/
theorem acc_next [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} (hs : accC σ 80 (fun i ↦ .bin .xor .W64 (.var (80 + i)) (.var (120 + i))) = true) {u v : Sums} (h1 : Acc env.vars 80 u)
    (h2 : Acc env.vars 120 v) : Acc (gOf σ env) 80 (sxor u v) := fun i hi ↦ by
  rw [accC_get hs hi, half_sxor, ← h1 i hi, ← h2 i hi]
  show BinOp.apply .xor .W64 (env.vars (80 + i)) (env.vars (120 + i)) = _
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **The next stage, or the end.** -/
theorem sA (hc : Placed FoldAndMsgLsbClosure0.code k) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hl : Lift tr (cx A S m).Rd (cx A S m).Wr) {st : MachineState}
    (hA : AtT k (cx A S m) cA (PA A F G r S m s) st) : Eventually tr (fun st' ↦ AtT k (cx A S m) cL (PL A F G r S m (s + 1)) st' ∨ AtT k (cx A S m) cF (PF A F G r S m) st') st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have a := hP.at'
  have hs := a.lt
  have hn := nums hp
  have hcl := cnt_le hs
  have hT : tot A ≤ A.n := by unfold tot; omega
  have hR := regs1 hp hP.low (C := cA) (by decide +kernel)
  have v66 : leftN.eval (cA.envAt k g st.data) = BitVec.ofNat 64 (tot A - s - 1) := nv_sub (a := .var 66) a.g66 (nv_lit 1) (by omega)
  have hz := isZero_ev v66 (by omega)
  refine At2.walkR hl hc hA (hR.cutIn (good hp hS) hA.fixed) wA ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hcd, hpc⟩
    have h0 : tot A - s - 1 = 0 := of_decide_eq_true (hz.symm.trans hcd.1)
    have e : s + 1 = tot A := by omega
    refine (edgeT (C := cF) (P' := PF A F G r S m) hp hS hA hR hP.low hm hpc kAF (by decide +kernel) (low (by simp)) (fun hl ↦ regsF hp hl) (fun q hq ↦ ?_) fun hsm hdf hl ↦ ?_).monoR fun _ ↦ .inr
    · have hq : q ∈ [((.var 5 : Sym), 5, (0 : Int))] := hq
      obtain rfl := List.mem_singleton.mp hq
      generalize gOf gAF (cA.envAt k g st.data) = g'
      exact (BitVec.add_zero _).symm
    · obtain ⟨k1, k2⟩ := stay (buf' := false) hp hS hs id hP.keep hP.mem hsm hdf fun _ ↦ Nat.le_refl _
      refine ⟨⟨k1, hl, by rw [← e]; exact k2.next hs⟩, ?_⟩
      rw [← U_last, ← e, U_next hs]
      exact acc_next vA_ok.2.2 hP.acc hP.out
  · rintro st1 ⟨hm, hcd, hpc⟩
    have h0 : ¬ tot A - s - 1 = 0 := of_decide_eq_false (hz.symm.trans hcd.1)
    have h1 : s + 1 < tot A := by omega
    have h256 : 256 * (s + 1) < A.n := by unfold tot at h1; omega
    have gv : ∀ {j : Nat} {t : Sym}, (j, t) ∈ vAL → gOf gAL (cA.envAt k g st.data) j = t.eval (cA.envAt k g st.data) := fun q ↦ valsC_get vA_ok.1 q
    have ge : ∀ {u : Nat} {v : BitVec 64}, g u = v → (Sym.var u).eval (cA.envAt k g st.data) = v := fun h ↦ h
    have up : ∀ {u : Nat} {h : Bool} {x : Nat}, g u = D A h s + BitVec.ofNat 64 x → (upS 6144 u).eval (cA.envAt k g st.data) = D A h (s + 1) + BitVec.ofNat 64 x := fun hu ↦ by
      refine (add_ev (nv_lit 6144) (ge hu)).trans ?_
      rw [D_next]
      generalize D A _ s = z
      rw [BitVec.add_comm, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 _), ← BitVec.add_assoc]
    have up0 : ∀ {u : Nat} {h : Bool}, g u = D A h s → (upS 6144 u).eval (cA.envAt k g st.data) = D A h (s + 1) := fun hu ↦ by
      refine (add_ev (nv_lit 6144) (ge hu)).trans ?_
      rw [D_next, BitVec.add_comm]
    have dn : ∀ {u : Nat} {h : Bool}, g u = -D A h s → (negS 6144 u).eval (cA.envAt k g st.data) = -D A h (s + 1) := fun hu ↦ by
      refine (add_ev (nv_lit _) (ge hu)).trans ?_
      rw [D_next]
      generalize D A _ s = z
      bv_omega
    refine (edgeT (C := cL) (P' := PL A F G r S m (s + 1)) hp hS hA hR hP.low hm hpc kAL (by decide +kernel) (low (by simp)) (fun hl ↦ regs1 hp hl (by decide +kernel)) (fun q hq ↦ by cases hq) fun hsm hdf hl ↦ ?_).monoR
      fun _ ↦ .inl
    obtain ⟨k1, k2⟩ := stay (buf' := false) hp hS hs id hP.keep hP.mem hsm hdf fun _ ↦ Nat.le_refl _
    refine ⟨⟨k1, hl, k2.next hs⟩, ⟨h1, (gv (t := negS 256 60) (by simp [vAL])).trans ((nv_neg (env := cA.envAt k g st.data) a.g60 (by omega) (by omega)).trans (num_eq (by omega))),
      (gv (t := upS 6144 61) (by simp [vAL])).trans (up a.g61), (gv (t := negS 6144 62) (by simp [vAL])).trans (dn a.g62), (gv (t := upS 6144 63) (by simp [vAL])).trans (up a.g63),
      (gv (t := negS 6144 64) (by simp [vAL])).trans (dn a.g64), (gv (t := upS 256 65) (by simp [vAL])).trans ((nv_add (nv_lit 256) (ge a.g65)).trans (num_eq (by omega))),
      (gv (t := leftN) (by simp [vAL])).trans (v66.trans (num_eq (by omega))), (gv (t := upS 6144 67) (by simp [vAL])).trans (up a.g67), (gv (t := upS 6144 68) (by simp [vAL])).trans (up a.g68),
      (gv (t := upS 6144 69) (by simp [vAL])).trans (up0 a.g69), (gv (t := upS 6144 70) (by simp [vAL])).trans (up0 a.g70)⟩, ?_⟩
    rw [U_next hs]
    exact acc_next vA_ok.2.1 hP.acc hP.out

/-- **The return.** -/
theorem sF (hc : Placed FoldAndMsgLsbClosure0.code k) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hl : Lift tr (cx A S m).Rd (cx A S m).Wr) {st : MachineState}
    (hA : AtT k (cx A S m) cF (PF A F G r S m) st) : Eventually tr (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ TaskPost A F G r S m st.data) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hg := good hp hS
  have hn := nums hp
  have hS' : 13672 ≤ S := hS
  obtain ⟨p1, p2, p3, p4, p5⟩ := places hp hS
  have hR := regsF hp hP.low
  have g5 := (args hp hP.low).2.2.2.2
  refine At2.walkR hl hc hA (hR.cutIn hg hA.fixed) wF ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc kX
  have hw : writesWithin wF.S0 dirtyO = true := by
    have := kX; simp only [exitOk, Bool.and_eq_true] at this; exact this.2
  obtain ⟨hK, hs⟩ := leafX (lf := dirtyF) hg hA hR hm hw (show limC 12752 cF dirtyO dirtyF = true by decide +kernel)
  have hK := hK hP.keep
  have hT : min A.n (256 * tot A) = A.n := by unfold tot; omega
  have el : ∀ h, F192sAt st1.data.dmem (ob A h) A.n (FD A F G r h) := fun h j hj i hi ↦ by
    have hq := (obs hp h).2.2.2 (24 * j + i) (by omega)
    refine (hs _ fun hw ↦ ?_).trans (hP.mem.done h j (by rw [hT]; exact hj) i hi)
    rcases hw with hw | ⟨q, hq', h0, v, n, hv, hw⟩
    · exact (hp.offR _ hq).2 (LibcWitness.scratch_scratchRet hw)
    · simp only [dirtyO, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · exact absurd h0 (by decide)
      · have hv : (5, 96) = (v, n) := Option.some.inj (show cF.rs[5]? = some (v, n) from hv)
        cases hv
        rw [g5] at hw
        cases h
        · exact ((hp.apart _).1 (in_of hp.noWrapO.1 (show 24 * j + i < 24 * A.n by omega))).2 hw
        · exact (hp.apart _).2 (in_of hp.noWrapO.2.1 (show 24 * j + i < 24 * A.n by omega)) hw
  refine .done _ ⟨e1, e2, el false, el true, fun i hi ↦ ?_, fun q hn ↦ hK.2 q fun h ↦ hn (h.elim .inr .inl), e3, hK.1⟩
  have hb0 : (cF.envAt k g st.data).base 5 = A.out := g5
  obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (B := cF.toCut) (d' := st.data) (ret' := (Host.addrOf (k + cF.ret)).toBitVec) (fun _ _ ↦ rfl) hm
    (List.all_eq_true.mp sumsF_ok (i / 8) (List.mem_range.mpr (by omega)))
  have := hby (i % 8) (by show i % 8 < 8; omega)
  rw [← show A.out = b from hb0.symm.trans hb, show 8 * (i / 8) + i % 8 = i by omega] at this
  rw [sumsByte_eq _ hi, show foldF F r A.s = FD A F G r false from rfl, show foldF G r A.s = FD A F G r true from rfl, ← hP.acc (i / 8) (by omega)]
  exact this

public section

omit [Host] in
/-- **The closure meets its contract.** -/
theorem taskRun [Host] (hkb : Placed Closure0Closure02.code kb) (hka : Placed WhirAdjacentDots.code ka) : TaskRun := by
  intro k hc C S Sm A F G r m hS hp hmc hRd hWr
  have hRd : ∀ q, (cx A S m).Rd q → C.Rd q := hRd
  have hWr : ∀ q, (cx A S m).Wr q → C.Wr q := hWr
  have hl : Lift C.tr (cx A S m).Rd (cx A S m).Wr := fun s P h ↦ C.lift s P (h.mono hRd hWr)
  have stage : ∀ s {st : MachineState}, AtT k (cx A S m) cL (PL A F G r S m s) st → Eventually C.tr (AtT k (cx A S m) cA (PA A F G r S m s)) st := fun s st hA ↦ by
    refine (sL hc hp hS hl hA).bindR fun st1 h1 ↦ ?_
    have h2 := sC hc hkb hka hp hS hl h1
    by_cases e : A.stream = true
    · obtain ⟨m1, m2⟩ := hmc e
      rw [e] at h2
      exact h2.bindR fun _ h3 ↦ (copy hc hp hS m1 m2 hRd hWr hl h3).bindR fun _ ↦ sK hc hp hS hl
    · have e : A.stream = false := by revert e; cases A.stream <;> simp
      rw [e] at h2
      exact h2.bindR fun _ ↦ sR hc hp hS hl
  have loop : ∀ (n s : Nat), s + n = tot A → ∀ {st : MachineState}, AtT k (cx A S m) cL (PL A F G r S m s) st → Eventually C.tr (AtT k (cx A S m) cF (PF A F G r S m)) st := by
    intro n
    induction n with
    | zero => intro s hn st ⟨_, hA⟩; have := hA.p.at'.lt; omega
    | succ n ih => exact fun s hn st hA ↦ (stage s hA).bindR fun _ h1 ↦ (sA hc hp hS hl h1).bindR fun _ h2 ↦ h2.elim (ih (s + 1) (by omega)) (.done _)
  exact (sE hc hp hS hl).bindR fun _ h1 ↦ (loop _ 0 (Nat.zero_add _) h1).bindR fun _ ↦ sF hc hp hS hl

#guard_axioms taskRun

end

end ProverX64V3Clmul.Whir.FoldMsg.Task
