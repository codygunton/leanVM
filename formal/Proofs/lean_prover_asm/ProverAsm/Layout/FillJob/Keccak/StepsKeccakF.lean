module

public import ProverAsm.Layout.FillJob.Keccak.StepsScatter
public import Native.Keccak.Lanes

/-!
# `KECCAK`'s block closure: `keccak_f`'s loop's call

`cK`: the call of `keccak_f` on the next state left (RDI's ghost 105, at `9992 + 200 (n - s)` from RSP), so that
the first `n - s + 1` states are permuted at `cKr` (`KAt true`), R14 the state after it.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff FrameAt)

@[expose] public section

open Native.Keccak.Proof in
/-- **A state's bytes read back** as its lanes. -/
theorem lanesOf_lanesBytes (s : LeanVM.Semantics.KeccakState) :
    ProverAsm.Statement.Keccak.lanesOf (ProverAsm.Statement.Transcript.lanesBytes s) = s := by
  apply Vector.ext
  intro i hi
  simp only [ProverAsm.Statement.Keccak.lanesOf, Vector.getElem_ofFn]
  refine (littleEndianLane_wordsBytes s.toList i).trans ?_
  rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem hi]
  rfl

theorem preFact_cK [Kraken.Labels] (J : Job) : preFact J 100 = KAt J false := by simp [preFact]

theorem preFact_cKr [Kraken.Labels] (J : Job) : preFact J 101 = KAt J true := by simp [preFact]

/-! ## The values `cR` and `cKr` compute -/

/-- An unsigned comparison of two 64-bit numbers. -/
theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- `kNS`: the block's rows `min 32 (min (h - 32 t) (nRows - 32 t))`, ghost 1039 `-32 t`. -/
theorem kNS_eval [Kraken.Labels] {E : Env} {st h r : Nat} (hh : st ≤ h) (hr : st ≤ r) (hh64 : h < 2 ^ 64)
    (hr64 : r < 2 ^ 64) (h1039 : E.vars 1039 = BitVec.ofNat 64 (2 ^ 64 - st))
    (h1007 : E.vars 1007 = BitVec.ofNat 64 h) (h1117 : E.vars 1117 = BitVec.ofNat 64 r) :
    kNS.eval E = BitVec.ofNat 64 (min 32 (min (h - st) (r - st))) := by
  have eH : kHS.eval E = BitVec.ofNat 64 (h - st) := by
    simp only [kHS, Sym.eval, BinOp.apply, low_W64, ext_W64, h1039, h1007]
    exact add_neg_ofNat st h hh hh64
  have eR : kRS.eval E = BitVec.ofNat 64 (r - st) := by
    simp only [kRS, Sym.eval, BinOp.apply, low_W64, ext_W64, h1039, h1117]
    exact add_neg_ofNat st r hr hr64
  have eM : (Sym.ite (.cmp .ult .W64 kHS kRS) kHS kRS).eval E = BitVec.ofNat 64 (min (h - st) (r - st)) := by
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, eH, eR, ult_ofNat (a := h - st) (b := r - st) (by omega)
      (by omega)]
    by_cases hc : h - st < r - st
    · simp only [hc, decide_true, ↓reduceIte]
      rw [show min (h - st) (r - st) = h - st by omega]
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show min (h - st) (r - st) = r - st by omega]
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64] at eM
  simp only [kNS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  rw [eM, show (32#64) = BitVec.ofNat 64 32 from rfl, ult_ofNat (by omega) (by decide)]
  by_cases hc : min (h - st) (r - st) < 32
  · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show min 32 (min (h - st) (r - st)) = min (h - st) (r - st) by omega]
  · simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
    rw [show min 32 (min (h - st) (r - st)) = 32 by omega]

/-- `kRbx`: `200 (n mod 4)`, for `n ≤ 32`. -/
theorem kRbx_eval [Kraken.Labels] {E : Env} {n : Nat} (hn : n ≤ 32) (h : kNS.eval E = BitVec.ofNat 64 n) :
    kRbx.eval E = BitVec.ofNat 64 (200 * (n % 4)) := by
  simp only [kRbx, Sym.eval, h]
  interval_cases n <;> decide +kernel

/-- `cR`'s test: `n mod 4` zero, for `n ≤ 32`. -/
theorem rCond_eval [Kraken.Labels] {E : Env} {n : Nat} (hn : n ≤ 32) (h : E.vars 1006 = BitVec.ofNat 64 n) :
    rCond.eval E = decide (n % 4 = 0) := by
  simp only [rCond, SBool.eval, Sym.eval, h]
  interval_cases n <;> decide +kernel

/-- RBX less 200, as `cKr` computes it. -/
theorem kSub_eval [Kraken.Labels] {E : Env} {s : Nat} (hs : 1 ≤ s) (hs4 : s ≤ 3)
    (h : E.vars 101 = BitVec.ofNat 64 (200 * s)) :
    (Sym.bin .add .W64 (.lit 18446744073709551416) (.var 101)).eval E = BitVec.ofNat 64 (200 * (s - 1)) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h]
  rw [show (18446744073709551416 : Nat) = 2 ^ 64 - 200 by norm_num, add_neg_ofNat 200 (200 * s) (by omega) (by omega),
    show 200 * s - 200 = 200 * (s - 1) by omega]

/-- `cKr`'s test: another state, RBX less 200 not zero. -/
theorem krCond_eval [Kraken.Labels] {E : Env} {s : Nat} (hs : 1 ≤ s) (hs4 : s ≤ 3)
    (h : E.vars 101 = BitVec.ofNat 64 (200 * s)) : krCond.eval E = !decide (s = 1) := by
  simp only [krCond, SBool.eval]
  rw [kSub_eval hs hs4 h]
  simp only [Sym.eval, CmpOp.apply, low_W64]
  interval_cases s <;> decide

section
variable [Host] {k : Nat} {J : Job}

/-- **`cK`'s step to `cKr`**: `keccak_f` on the next state left. -/
theorem step_cK_of (hJ : Start J) (hp : Placed code k) (hkf : ProverAsm.Statement.Keccak.KeccakFSpec)
    (hSk : ProverAsm.Statement.Keccak.keccakFStack + 8 ≤ J.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 cK (KAt J false) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k J.m0 8 J.Out H0 cKr (KAt J true) g' st' ∧ g' 101 = g 101)
      st := by
  obtain ⟨s, hs1, hsn, h101, hO, h105⟩ := hA.p
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hO h105
  obtain ⟨⟨hC, hlt, hW, hbuf⟩, hL, hOs, hpn⟩ := hO
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨-, hn32, -⟩ := Job.n_bounds hJ hlt
  have hn32' : J.n ≤ 32 := hn32
  have hs4 : J.n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have h32 : (rspOf J.m0).toNat % 32 = 0 := hpre.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h21 : g 21 = addrOf gPowTablesLabel := hC.2.2 21 (by decide)
  have hr0 := Fragment.region0 hA (size := frameSize) rfl st.data
  have hE0 : (cK.envAt k g st.data).base 0 = Fragment.fragBase J.m0 := Env.base_eq hr0
  have hfb := Fragment.fragBase_toNat h8
  obtain ⟨hrdi, hrsp, hwb, hkp, hsv⟩ := leaf_cK
  set o := 9992 + 200 * (J.n - s) with ho_def
  have ho : o + 200 ≤ frameSize := by simp only [frameSize]; omega
  have hdN := frame_off_toNat hJ (o := o) (by omega)
  have hoNW : (rspOf J.m0 + BitVec.ofNat 64 o).toNat + 200 ≤ 2 ^ 64 := by
    unfold NoWrap at hnw; rw [hdN]; simp only [frameSize] at hnw ho; omega
  refine At2.walk hp hA wK (allOf_of_forall fun lf hlf => by rw [List.mem_singleton.mp hlf]; rfl)
    (allOf_of_forall fun lf hlf st1 hH => ?_)
  rw [List.mem_singleton.mp hlf] at hH
  obtain ⟨hm, -, hpc⟩ := hH
  replace hm : Match (cK.envAt k g st.data) wK.S0 st1.data := hm
  replace hpc : Stop.Ok (cK.envAt k g st.data) k st1 (.call ProverAsm.Statement.Keccak.keccakFSym cKr.i) := hpc
  set E := cK.envAt k g st.data with hE
  set σ := cσ cRes cK cKr wK.S0
  have hfind : ∀ x ∈ postKeep ++ [101], cRes.find? (fun q => q.2 == x) = none := by decide
  have ek : ∀ (d : MachineData), ∀ x ∈ postKeep ++ [101], gC σ cRes [] E d x = g x :=
    fun d x hx => (gC_of_find (hfind x hx)).trans (gOf_svKeep hkp (env := E) hx)
  have hw : writesWithin wK.S0 [(0, 0, frameSize + 8)] = true := writesWithin_widen hwb le_rfl (by decide)
  have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hE0]
    exact BitVec.add_zero _
  have hdi : reg st1.data .rdi = rspOf J.m0 + BitVec.ofNat 64 o :=
    (show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi).trans h105
  have hC1 : Common J g st1.data := common_leaf hJ hA rfl hC hm hw fun _ _ => rfl
  -- the frame bytes the leaf keeps
  have hsm1 : ∀ o', o' < frameSize → st1.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o') =
      st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o') := fun o' ho' =>
    frame_same hJ hA rfl hm hwb ho' (.inr (by omega))
  have hrsL : cKr.rs.length ≤ pOf edgeCap cK cKr := by decide +kernel
  have hcK : KCut cK := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine (keccakF_call hkf hSk hJ hcK hA h21 rfl hC.2.1 hm hw hpc hdi hrsp ho
    (σ := σ) (res := cRes) (p := pOf edgeCap cK cKr) (lim := dirtyAll) (clim := [(0, 10000, 16400)])
    call_cK_cKr (hrsL) (fun q h => ?_) (fun d a h => ?_) (fun d q hq => absurd hq List.not_mem_nil)
    (fun d => align_ok h32 h8 hnw ?_) (fun st2 hk2 hdf2 hby hso2 => ?_)).mono fun st2 h => ⟨_, h, ek _ 101 (by decide)⟩
  · rw [ProverX64V3Clmul.Runtime.inRange_iff hoNW, hdN] at h
    refine ⟨(0, 10000, 16400), List.mem_singleton_self _, _, _, hr0, ?_, ?_⟩ <;> simp only <;> rw [hfb] <;> omega
  · exact inLim_keep (A := cK) (B := cKr) rfl rfl rfl rfl (ek d 17 (by decide)) (ek d 21 (by decide))
      (inLim_dirty0 (l := dirtyAll) (lo := 10000) (hi := 16400) (by decide) h fun q hq => hq)
  · rw [Env.base_eq (b := gC σ cRes [] E d 17) (n := frameSize + 8)
      (by show (cKr.regions _)[0]? = _; rw [Cut.regions_get]; rfl), ek d 17 (by decide), h17]
  -- the facts at `cKr`
  have hs2 : ∀ o', o' < frameSize → (o' < o ∨ o + 200 ≤ o') →
      st2.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o') = st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o') :=
    fun o' ho' hout => by
      refine (hso2 _ fun h' => h'.elim (fun h' => ?_) (frame_not_scratch hJ hSk hrsp1 ho')).trans (hsm1 o' ho')
      rw [ProverX64V3Clmul.Runtime.inRange_iff hoNW, hdN, frame_off_toNat hJ ho'] at h'
      omega
  have hC2 : Common J (gC σ cRes [] E st2.data) st2.data := by
    refine common_call hJ hSk hrsp1 hC1 hk2 (W := fun a => InRange (rspOf J.m0 + BitVec.ofNat 64 o) 200 a)
      (fun a ha => ?_) hso2 (hdf2.trans hC1.2.1.symm) fun x hx => ek _ x (List.mem_append_left _ (keepG_postKeep hx))
    have hfnw := hJ.frame_noWrap
    unfold NoWrap at hfnw hnw
    unfold InFrameB
    rw [ProverX64V3Clmul.Runtime.inRange_iff hoNW, hdN] at ha
    rw [ProverX64V3Clmul.Runtime.inRange_iff hfnw, Fragment.fragBase_toNat h8]
    simp only [frameSize] at hnw ho ⊢
    omega
  -- the state `keccak_f` read: `inp (n - s)`
  have hread : NativeRustcX64.bytesOf st1.data.dmem (rspOf J.m0 + BitVec.ofNat 64 o) 200 =
      ProverAsm.Statement.Transcript.lanesBytes (J.inp (J.n - s)) := by
    apply List.ext_getElem (by rw [lanesBytes_length]; simp [NativeRustcX64.bytesOf])
    intro i h1 h2
    rw [lanesBytes_length] at h2
    have h := hOs (J.n - s) (by omega) i (by rw [lanesBytes_length]; exact h2)
    have he : J.outp (J.n - s) (J.n - s) = J.inp (J.n - s) := by
      unfold Job.outp; simp only [Nat.lt_irrefl, ↓reduceIte]
    simp only [he] at h
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [add_off, hsm1 _ (by omega)]
    rw [add_off] at h
    rw [h]
    rfl
  refine ⟨s, hs1, hsn, (ek _ 101 (by decide)).trans h101, ?_, ?_⟩
  · simp only [↓reduceIte]
    refine ⟨⟨hC2, hlt, hW.keep fun x hx => ek _ x (List.mem_append_left _ (mem_postKeep hx)),
      buf_keep hbuf fun i hi => hs2 _ (by simp only [bufOff, frameSize, runRows] at hi ⊢; omega)
        (.inr (by simp only [bufOff]; omega))⟩,
      lanes_keep hL fun i hi => hs2 _ (by simp only [frameSize]; omega) (.inl (by omega)), fun j hj b hb => ?_,
      by omega⟩
    rw [lanesBytes_length] at hb
    have hj32 : j < 32 := hj
    by_cases hjs : j = J.n - s
    · subst hjs
      have he : J.outp (J.n - s + 1) (J.n - s) = LeanVM.Semantics.keccakF1600 (J.inp (J.n - s)) := by
        unfold Job.outp; simp only [Nat.lt_succ_self, ↓reduceIte]
      simp only [he]
      rw [hread, lanesOf_lanesBytes] at hby
      exact hby b _
    · have h := hOs j hj b (by rw [lanesBytes_length]; exact hb)
      have he : J.outp (J.n - s + 1) j = J.outp (J.n - s) j := by
        unfold Job.outp
        by_cases h1 : j < J.n - s
        · simp only [h1, show j < J.n - s + 1 by omega, ↓reduceIte]
        · simp only [h1, show ¬ j < J.n - s + 1 by omega, ↓reduceIte]
      simp only [he]
      rw [add_off] at h ⊢
      rw [hs2 _ (by simp only [frameSize]; omega) (by omega)]
      exact h
  · simp only [↓reduceIte]
    have h114 : gC σ cRes [] E st2.data 114 = (Sym.bin .add .W64 (.var 105) (.lit 200)).eval E :=
      (gC_of_find (by decide)).trans (gOf_of_sv (sv_of_svIs hsv (List.mem_singleton_self _)))
    rw [h114]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show g 105 + BitVec.ofNat 64 200 = _
    rw [h105, add_off, show 9992 + 200 * (J.n - s) + 200 = 9992 + 200 * (J.n - s + 1) by omega]

/-- The start's `-32 t` (`312(%rsp)`, ghost 1039). -/
theorem Start.v1039 (hJ : Start J) : startG J.y J.m0 1039 = BitVec.ofNat 64 (2 ^ 64 - J.st) := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  rw [startG_word J.y J.m0 (by decide), show 8 * (1039 - 1000) = 312 from rfl, hpre.1.2.2.2.2.2.2.2.2.2.1.2,
    ofNat_mod64, Job.st, Nat.mul_comm J.t]

/-- The trace rows fit in 64 bits. -/
theorem Start.nR_lt (hJ : Start J) : J.nR < 2 ^ 64 := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  rw [Job.nR, ← hpre.1.2.2.2.2.2.2.2.1]
  exact BitVec.isLt _

/-- **`cR`'s step to `keccak_f`'s loop** (`n mod 4 ≠ 0`): RBX `200 (n mod 4)`, RDI the first state left. -/
theorem step_cR_cK (hJ : Start J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 cR (fun g m => OAt J (4 * (J.n / 4)) g m ∧ R14At J g) g st) {st' : MachineState}
    (hm : Match (cR.envAt k g st.data) wR.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + cK.i)) :
    J.n % 4 ≠ 0 → At2 k J.m0 8 J.Out H0 cK (KAt J false) (gOf (kσ cR cK wR.S1) (cR.envAt k g st.data)) st' := by
  intro hn4
  obtain ⟨⟨⟨hC, hlt, hW, hbuf⟩, hL, hO, -⟩, h114⟩ := hA.p
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨hn1, hn32, hnh⟩ := Job.n_bounds hJ hlt
  have hn32' : J.n ≤ 32 := hn32
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have h32 : (rspOf J.m0).toNat % 32 = 0 := hpre.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have hr0 := Fragment.region0 hA (size := frameSize) rfl st.data
  have hE0 : (cR.envAt k g st.data).base 0 = Fragment.fragBase J.m0 := Env.base_eq hr0
  obtain ⟨hm0, hk0, hs0, hm1, hk1, hs1⟩ := leaf_cR
  set E := cR.envAt k g st.data with hE
  set σ := kσ cR cK wR.S1
  have ek : ∀ x ∈ postKeep ++ [114], gOf σ E x = g x := fun x hx => gOf_svKeep hk1 (env := E) hx
  have hh64 : J.a.height < 2 ^ 64 := by have := hJ.vals; omega
  have hN : kNS.eval E = BitVec.ofNat 64 J.n := by
    rw [kNS_eval (st := J.st) (h := J.a.height) (r := J.nR) (by omega) (by omega) hh64 hJ.nR_lt
      ((hC.2.2 1039 (by decide)).trans hJ.v1039) hW.2.1 hW.2.2.2.2]
    have hr : runRows = 32 := rfl
    rw [show min 32 (min (J.a.height - J.st) (J.nR - J.st)) = J.n by unfold Job.n; rw [hr]; omega]
  have e101 : gOf σ E 101 = BitVec.ofNat 64 (200 * (J.n % 4)) :=
    (gOf_of_sv (sv_of_svIs hs1 (List.mem_cons_self ..))).trans (kRbx_eval hn32' hN)
  have e105 : gOf σ E 105 = rspOf J.m0 + BitVec.ofNat 64 (9992 + 200 * (J.n - J.n % 4)) := by
    rw [gOf_of_sv (sv_of_svIs hs1 (List.mem_cons_of_mem _ (List.mem_singleton_self _)))]
    simp only [kRdi, Sym.eval, BinOp.apply, low_W64, ext_W64]
    show BitVec.ofNat 64 9992 + (E.base 0 + BitVec.ofInt 64 8 + E.vars 114 * BitVec.ofNat 64 200) = _
    rw [hE0, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, Fragment.fragBase, BitVec.sub_add_cancel,
      show E.vars 114 = g 114 from rfl, h114, ← BitVec.ofNat_mul, show 4 * (J.n / 4) * 200 = 200 * (J.n - J.n % 4) by
        omega, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  have hbase : (cK.envAt k (gOf σ E) st'.data).base 0 = Fragment.fragBase J.m0 := by
    rw [Env.base_eq (b := gOf σ E 17) (n := frameSize + 8)
      (by show (cK.regions _)[0]? = _; rw [Cut.regions_get]; rfl), ek 17 (by decide), h17]
  have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a => hm.sameOutside_within hA.wf (writesWithin_nil hm1 []) a fun ⟨_, hq, _⟩ => List.not_mem_nil hq
  refine hA.next (B := cK) (σ := σ) (p := pOf edgeCap cR cK) (lim := dirtyAll) hm hpc edge_cR_cK_1
    (fresh2_none (by decide +kernel)) (fun q hq => (List.not_mem_nil hq).elim) (align_ok h32 h8 hnw hbase)
    (fun a h => .inl (by
      rcases inLim_append.mp (h.resolve_right id) with h | h <;>
        exact inLim_keep (A := cR) (B := cK) rfl rfl rfl rfl (ek 17 (by decide)) (ek 21 (by decide)) h)) ?_
  have hs4 : J.n % 4 < 4 := Nat.mod_lt _ (by decide)
  refine ⟨J.n % 4, by omega, le_rfl, e101, ?_, ?_⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, show J.n - J.n % 4 = 4 * (J.n / 4) by omega]
    exact OAt.keep ⟨⟨hC, hlt, hW, hbuf⟩, hL, hO, by omega⟩
      (common_leaf hJ hA rfl hC hm (writesWithin_nil hm1 _) fun x hx => ek x
        (List.mem_append_left _ (keepG_postKeep hx)))
      (hW.keep fun x hx => ek x (List.mem_append_left _ (mem_postKeep hx))) fun o _ _ => hsame _
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact e105

/-- **`cKr`'s step to `keccak_f`'s loop** (another state): RBX less 200, RDI R14's. -/
theorem step_cKr_cK (hJ : Start J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 cKr (KAt J true) g st) {st' : MachineState}
    (hm : Match (cKr.envAt k g st.data) wKr.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + cK.i))
    {s : Nat} (hs1 : 1 ≤ s) (hsn : s ≤ J.n % 4) (h101 : g 101 = BitVec.ofNat 64 (200 * s)) (hs : s ≠ 1) :
    At2 k J.m0 8 J.Out H0 cK (KAt J false) (gOf (kσ cKr cK wKr.S0) (cKr.envAt k g st.data)) st' ∧
      gOf (kσ cKr cK wKr.S0) (cKr.envAt k g st.data) 101 = BitVec.ofNat 64 (200 * (s - 1)) := by
  obtain ⟨s', hs1', hsn', h101', hO, h114⟩ := hA.p
  have hs4 : J.n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hss : s' = s := by
    have e := congrArg BitVec.toNat (h101'.symm.trans h101)
    have hs' : s' ≤ 3 := by omega
    have hs3 : s ≤ 3 := by omega
    interval_cases s' <;> interval_cases s <;> first | rfl | exact absurd e (by decide)
  subst hss
  simp only [↓reduceIte] at hO h114
  obtain ⟨⟨hC, hlt, hW, hbuf⟩, hL, hOs, hpn⟩ := hO
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have h32 : (rspOf J.m0).toNat % 32 = 0 := hpre.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  obtain ⟨hm0, hk0, hs0, hm1, hk1, hs1w⟩ := leaf_cKr
  set E := cKr.envAt k g st.data with hE
  set σ := kσ cKr cK wKr.S0
  have ek : ∀ x ∈ postKeep, gOf σ E x = g x := fun x hx => gOf_svKeep hk0 (env := E) hx
  have e101 : gOf σ E 101 = BitVec.ofNat 64 (200 * (s' - 1)) :=
    (gOf_of_sv (sv_of_svIs hs0 (List.mem_cons_self ..))).trans (kSub_eval hs1' (by omega) h101')
  have e105 : gOf σ E 105 = g 114 :=
    gOf_of_sv (sv_of_svIs hs0 (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have hbase : (cK.envAt k (gOf σ E) st'.data).base 0 = Fragment.fragBase J.m0 := by
    rw [Env.base_eq (b := gOf σ E 17) (n := frameSize + 8)
      (by show (cK.regions _)[0]? = _; rw [Cut.regions_get]; rfl), ek 17 (by decide), h17]
  have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a => hm.sameOutside_within hA.wf (writesWithin_nil hm0 []) a fun ⟨_, hq, _⟩ => List.not_mem_nil hq
  refine ⟨hA.next (B := cK) (σ := σ) (p := pOf edgeCap cKr cK) (lim := dirtyAll) hm hpc edge_cKr_cK_0
    (fresh2_none (by decide +kernel)) (fun q hq => (List.not_mem_nil hq).elim) (align_ok h32 h8 hnw hbase)
    (fun a h => .inl (by
      rcases inLim_append.mp (h.resolve_right id) with h | h <;>
        exact inLim_keep (A := cKr) (B := cK) rfl rfl rfl rfl (ek 17 (by decide)) (ek 21 (by decide)) h)) ?_, e101⟩
  have he : J.n - (s' - 1) = J.n - s' + 1 := by omega
  refine ⟨s' - 1, by omega, by omega, e101, ?_, ?_⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, he]
    exact OAt.keep ⟨⟨hC, hlt, hW, hbuf⟩, hL, hOs, hpn⟩
      (common_leaf hJ hA rfl hC hm (writesWithin_nil hm0 _) fun x hx => ek x (keepG_postKeep hx))
      (hW.keep fun x hx => ek x (mem_postKeep hx)) fun o _ _ => hsame _
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, he]
    exact e105.trans h114

/-- **`cK`'s step**, the call of `keccak_f`. -/
theorem step_cK (hJ : Start J) (hp : Placed code k) (hkf : ProverAsm.Statement.Keccak.KeccakFSpec)
    (hSk : ProverAsm.Statement.Keccak.keccakFStack + 8 ≤ J.S)
    {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop} (hf : FactOk fact) : StepOk fact k J 100 := by
  intro g st hA
  rw [show node 100 = cK from rfl, hf J 100 (by decide), preFact_cK] at hA
  have hs := hA.p
  obtain ⟨s, hs1, hsn, h101, -⟩ := hs
  have hs4 : J.n % 4 < 4 := Nat.mod_lt _ (by decide)
  refine (step_cK_of hJ hp hkf hSk hA).mono fun st' ⟨g', h, e⟩ => .inr ⟨101, g', ?_, ?_⟩
  · rw [show node 101 = cKr from rfl, hf J 101 (by decide), preFact_cKr]
    exact h
  · have ht : (g 101).toNat = 200 * s := by
      rw [h101, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [μ, preCuts_length, show ¬ (101 : Nat) < 100 by decide, show ¬ (100 : Nat) < 100 by decide,
      show ¬ (101 : Nat) = 100 by decide, ↓reduceIte, e, ht]
    have : 200 * s / 200 = s := by omega
    rw [this]
    omega

end

end

end ProverAsm.Layout.FillJob.Keccak
