module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverAsm.Runtime.X64.BcmpDf
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.PredAll
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.StartVal
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): the two starts compared

`StEq`: `start_of(run) == p.start(k)` in words. `cmp_walk`: from 1339, the blocks freed, to 1363 when the starts are
equal, else to 1545 (`DropPred`).

- `cmp_ne`, `cmp_bcmp`: 1339's leaves; `bc_walk`: after `bcmp` (1354); `dc_walk`: from 1653, the first block freed.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.Ends (cT_eval ofNat_eq_zero)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (eq64)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (bytes_of_words words_of_bytes)

@[expose] public section

/-- **The two starts are equal**: the frames `f`, `f'`, the `next_free`s `n`, `n'`, the cursors `v` (`N`), `pw` (`m`). -/
def StEq (f n f' n' N m : Nat) (v pw : Nat → Nat) : Prop :=
  ((f = f' ∧ n = n') ∧ N = m) ∧ ∀ i < N, v i = pw i

/-- **The words of 1339**: `start_of`'s (317) and `p.start(k)`'s, each two `u32`s. -/
structure CmpW [Host] (X : Px a2Fx) (k f n f' n' N : Nat) : Prop where
  start : ∀ E : Env, (∀ j, a2Fx j = true → E.vars j = X.g0 j) → startKS.eval E = pair32 f' n'
  f32 : f < 2 ^ 32
  n32 : n < 2 ^ 32
  f32' : f' < 2 ^ 32
  n32' : n' < 2 ^ 32
  cnt : X.g0 224 = BitVec.ofNat 64 N
  pos : 0 < N
  lt : N < 2 ^ 60

/-- The facts at 1354: the blocks at `b` and `b1`, and EAX, `bcmp`'s result. -/
def BcQ (b b1 : BitVec 64) (N : Nat) (v pw : Nat → Nat) (g : Nat → BitVec 64) (_ : DataMem) : Prop :=
  g 243 = b ∧ g 227 = b1 ∧ ((g 252).setWidth 32 = (0 : BitVec 32) ↔ ∀ i < N, v i = pw i)

end

public section

variable [Host] {X : Px a2Fx} {g : Nat → BitVec 64} {st : MachineState} {b b1 : BitVec 64}
  {N m k f n f' n' : Nat} {v pw : Nat → Nat} {R : MachineState → Prop} {nb : List Region}

omit [Host] in
theorem free_nil : σFree a2Fx [] = true := rfl

/-! ## The first block freed (1653) -/

/-- **A block of the function's at ghost 269 freed** (1541 to 1545). -/
theorem d184_walk (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) {B : Region}
    (hA : X.At d184 [B] (fun g _ ↦ g 269 = B.1) g st)
    (kP : ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hA' := At2.withRet hA free_D184 1545
  obtain ⟨-, -, -, h269⟩ := hA.p
  refine At2.walkRetB hX.placed hA free_D184 wD184 1545 ⟨fun _ ↦ rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact (Px.free (B := dp) (xb' := []) (Q' := fun _ _ ↦ True) hX hfree hA' rfl rfl rfl (bd := []) rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) hm ok_D184_1545.2.2 hpc free_nil ok_D184_1545.1 ok_D184_1545.2.1 (by decide)
    List.mem_cons_self ((hm.regs _ _ cmp_regs.2.2.2.2.2).trans h269) List.nodup_nil (fun x ↦ by simp)
    fun _ _ _ _ ↦ trivial).bind fun st2 h2 ↦ kP _ st2 h2

/-- **The starts differ** (1653 to 1545). -/
theorem dc_walk (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) (hN : X.g0 224 = BitVec.ofNat 64 N) (h0 : 0 < N)
    (h60 : N < 2 ^ 60) (hA : X.At dc [(b1, 8 * N)] (fun g _ ↦ g 227 = b1) g st)
    (kP : ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, -, h227⟩ := hA.p
  have e : (SBool.not (.cmp .eq .W64 (.var 224) (.lit 0))).eval (dc.envAt X.c.k g st.data) = true := by
    show (!CmpOp.apply .eq .W64 (g 224) (BitVec.ofNat 64 0)) = true
    rw [hgs 224 rfl, hN, eq64 (by omega) (by decide), decide_eq_false (by omega)]
    rfl
  refine At2.walkB hX.placed hA wDc ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans e) (by decide), trivial⟩
  exact d184_walk hX hfree (B := (b1, 8 * N)) (Px.next0 (B := d184) (ws0 := []) hX hA rfl rfl rfl rfl (bd := []) rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) hm hpc (by decide) ok_Dc.1 ok_Dc.2.1 (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) fun _ _ _ _ ↦ h227) kP

/-! ## After `bcmp` (1354) -/

omit [Host] in
/-- EAX's test. -/
theorem eax_cond [Host] {E : Env} {c : Bool}
    (h : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.var 252) (.var 252)) (.lit 0))).eval E = c) :
    (E.vars 252).setWidth 32 = (0 : BitVec 32) ↔ c = false := by
  have e : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.var 252) (.var 252)) (.lit 0))).eval E =
      !((E.vars 252).setWidth 32 == (0 : BitVec 32)) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self,
      BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]
    rfl
  rw [← h, e, Bool.not_eq_false', beq_iff_eq]

/-- **The second block freed** from a call's leaf `T` at `A`. -/
theorem free_snd (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) {A B : Cut2}
    {Q : (Nat → BitVec 64) → DataMem → Prop} (hA : X.At A [(b, 8 * m), (b1, 8 * N)] Q g st) (hA0 : A.rs = baseRs)
    (hrs : B.rs = baseRs) (hal : B.aliases = []) (hbd : B.bounds = spillAligned ++ []) {T : SState} {st1 : MachineState}
    (hm : Match (A.envAt X.c.k g st.data) T st1.data) (hrsp : T.reg .rsp = some (.ptr 0 0))
    (hrdi : T.reg .rdi = some (.var 243)) (h243 : g 243 = b)
    (hpc : Stop.Ok (A.envAt X.c.k g st.data) X.c.k st1 (.call "free" B.i))
    (hok : callOk2 [] [] [] A B 13 T [(0, 0, 2400)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 2400)] ++ []).all (covered [] (exOf [] []) A B) = true) (h227 : g 227 = b1) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', X.At B [(b1, 8 * N)] (fun g _ ↦ g 227 = b1) g' st2) st1 := by
  obtain ⟨-, -, ⟨σ, hS⟩, -⟩ := hA.p
  have hne : (b1, 8 * N) ≠ (b, 8 * m) := fun e ↦ by
    have := hS.nodup
    rw [e] at this
    simp at this
  exact (Px.free (B := B) (xb' := [(b1, 8 * N)]) (Q' := fun g _ ↦ g 227 = b1) hX hfree hA hA0 hrs hal hbd
    (fun q hq ↦ absurd hq List.not_mem_nil) hm hrsp hpc free_nil hok hcv (by decide) List.mem_cons_self
    ((hm.regs _ _ hrdi).trans h243) (List.nodup_singleton _) (fun x ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl
        exact ⟨.inr rfl, hne⟩
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h) fun _ _ _ _ ↦ h227).mono fun st2 h2 ↦ ⟨_, h2⟩

/-- **After `bcmp`** (1354): to 1363 when the cursors are equal, else to 1653. -/
theorem bc_walk (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) (hN : X.g0 224 = BitVec.ofNat 64 N) (h0 : 0 < N)
    (h60 : N < 2 ^ 60) (hA : X.At bc [(b, 8 * m), (b1, 8 * N)] (BcQ b b1 N v pw) g st)
    (kS : (∀ i < N, v i = pw i) → ∀ g' st', X.At f2 [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st')
    (kD : ¬ (∀ i < N, v i = pw i) → ∀ g' st', X.At dc [(b1, 8 * N)] (fun g _ ↦ g 227 = b1) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, -, h243, h227, hiff⟩ := hA.p
  have eN : g 224 = BitVec.ofNat 64 N := (hgs 224 rfl).trans hN
  have hnz : ∀ r, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 224) (.var 224)) (.lit 0)).eval
      ((bc.withRet r).envAt X.c.k g st.data) = false := fun r ↦ by
    refine (cT_eval _ (.var 224)).trans (decide_eq_false ?_)
    show g 224 ≠ 0
    rw [eN]
    exact fun h ↦ by have := (ofNat_eq_zero (by omega)).1 h; omega
  have hnz' : ∀ r, (SBool.cmp .eq .W64 (.var 224) (.lit 0)).eval ((bc.withRet r).envAt X.c.k g st.data) = false := fun r ↦ by
    show CmpOp.apply .eq .W64 (g 224) (BitVec.ofNat 64 0) = false
    rw [eN, eq64 (by omega) (by decide), decide_eq_false (by omega)]
  by_cases heq : ∀ i < N, v i = pw i
  · have hA' := At2.withRet hA free_Bc 1361
    have h252 : (g 252).setWidth 32 = (0 : BitVec 32) := hiff.2 heq
    have hf : ∀ {c : Bool}, (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.var 252) (.var 252)) (.lit 0))).eval
        ((bc.withRet 1361).envAt X.c.k g st.data) = c → c = false := fun hc ↦ (eax_cond hc).1 h252
    refine At2.walkRetB hX.placed hA free_Bc wBc 1361 ⟨fun _ ↦ trivial, fun hc ↦ absurd (hf hc.2.1) (by decide),
      fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (hf hc.2.1) (by decide),
        fun st' ⟨_, hc, _⟩ ↦ absurd (hf hc.2.1) (by decide),
        fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans (hnz' 1361)) (by decide), fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    refine (free_snd (B := f1) hX hfree hA' rfl rfl rfl rfl hm ok_Bc_1361.2.2.2.2.2.2.2.2.2 cmp_regs.2.2.2.1 h243 hpc
      ok_Bc_1361.2.2.2.2.2.2.2.1 ok_Bc_1361.2.2.2.2.2.2.2.2.1 h227).bind fun st2 ⟨g2, h2⟩ ↦ ?_
    -- the first block
    have h2' := At2.withRet h2 free_F1 1363
    obtain ⟨-, -, -, h227'⟩ := h2.p
    refine At2.walkRetB hX.placed h2 free_F1 wF1 1363 ⟨fun _ ↦ rfl, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    exact (Px.free (B := f2) (xb' := []) (Q' := fun _ _ ↦ True) hX hfree h2' rfl rfl rfl (bd := []) rfl
      (fun q hq ↦ absurd hq List.not_mem_nil) hm3 ok_F1_1363.2.2 hpc3 free_nil ok_F1_1363.1 ok_F1_1363.2.1 (by decide)
      List.mem_cons_self ((hm3.regs _ _ cmp_regs.2.2.2.2.1).trans h227') List.nodup_nil (fun x ↦ by simp)
      fun _ _ _ _ ↦ trivial).bind fun st4 h4 ↦ kS heq _ st4 h4
  · have hA' := At2.withRet hA free_Bc 1653
    have hf : ∀ {c : Bool}, (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.var 252) (.var 252)) (.lit 0))).eval
        ((bc.withRet 1653).envAt X.c.k g st.data) = c → c ≠ false := fun hc hf ↦ heq (hiff.1 ((eax_cond hc).2 hf))
    refine At2.walkRetB hX.placed hA free_Bc wBc 1653 ⟨fun _ ↦ trivial, fun _ ↦ rfl, fun _ ↦ trivial,
      fun hc ↦ absurd rfl (hf hc.2.1), trivial⟩
      ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans (hnz 1653)) (by decide), fun st1 ⟨hm, _, hpc⟩ ↦ ?_,
        fun st' ⟨_, hc, _⟩ ↦ absurd rfl (hf hc.2.1), fun st' ⟨_, hc, _⟩ ↦ absurd rfl (hf hc.2.1), trivial⟩
    exact (free_snd (B := dc) hX hfree hA' rfl rfl rfl rfl hm ok_Bc_1653.2.2.2.2.1 cmp_regs.2.2.1 h243 hpc
      ok_Bc_1653.2.2.1 ok_Bc_1653.2.2.2.1 h227).bind fun st2 ⟨g2, h2⟩ ↦ kD heq g2 st2 h2

/-! ## The comparison (1339) -/

omit [Host] in
/-- The bytes of two filled blocks are equal just when their words are. -/
theorem fill_bytes {a a' : BitVec 64} {d : DataMem} (h : Fill a v N d) (h' : Fill a' pw N d) :
    NativeRustcX64.bytesOf d a (8 * N) = NativeRustcX64.bytesOf d a' (8 * N) ↔ ∀ i < N, v i = pw i :=
  ⟨fun e i hi ↦ words_of_bytes e hi (h i hi) (h' i hi),
    fun e ↦ bytes_of_words fun i hi ↦ ⟨v i, h i hi, (e i hi) ▸ h' i hi⟩⟩

/-- **`bcmp` of the two blocks** (1339 to 1354), the counts equal. -/
theorem cmp_bcmp (hX : X.Ok) (hbc : BcmpSpecDf (X.c.S + walkFrame)) (W : CmpW X k f n f' n' N) {w : BitVec 64}
    (hA : X.At cmp [(b, 8 * N), (b1, 8 * N)] (PdQ b b1 w N N v pw N fun _ ↦ True) g st) {st1 : MachineState}
    (hm : Match ((cmp.withRet 1354).envAt X.c.k g st.data) wCmp.S2 st1.data)
    (hpc : Stop.Ok ((cmp.withRet 1354).envAt X.c.k g st.data) X.c.k st1 (.call "bcmp" 1354)) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', X.At bc [(b, 8 * N), (b1, 8 * N)] (BcQ b b1 N v pw) g' st2) st1 := by
  have hA' := At2.withRet hA free_Cmp 1354
  obtain ⟨hgs, -, -, hF, hK, -⟩ := hA.p
  -- `bcmp`'s arguments
  have hrdi : reg st1.data .rdi = b1 := (hm.regs _ _ cmp_regs.1.1).trans hK.fst
  have hrsi : reg st1.data .rsi = b := (hm.regs _ _ cmp_regs.1.2.1).trans hK.blk
  have hrdx : (reg st1.data .rdx).toNat = 8 * N := by
    rw [show reg st1.data .rdx = _ from hm.regs _ _ cmp_regs.1.2.2]
    show (BinOp.apply .mul .W64 (g 224) (BitVec.ofNat 64 8)).toNat = _
    have := W.lt
    rw [mul8_of ((hgs 224 rfl).trans W.cnt), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlw := callOk2_writes ok_Cmp_1354.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hrsp1, -, -⟩ := Px.leaf hX hA' (ws0 := []) rfl hm ok_Cmp_1354.2.2.2.2.2.2.2.2.2.2.2.2 hlw (by decide)
  have h1 : Fill b1 v N st1.data.dmem := hK.fill.keep fun q hq ↦ Px.leaf_keep hX hA' (ws0 := []) rfl hm hlw (by decide)
    (List.mem_cons_of_mem _ List.mem_cons_self) hq
  have h2 : Fill b pw N st1.data.dmem := hF.keep fun q hq ↦ Px.leaf_keep hX hA' (ws0 := []) rfl hm hlw (by decide)
    List.mem_cons_self hq
  refine (Px.call (B := bc) hX hA' (Q' := fun nb g d ↦ nb = [] ∧ BcQ b b1 N v pw g d)
    (Stp := fun _ ↦ False)
    (Qc := fun _ m2 ↦ BcmpPost (X.c.S + walkFrame) st1.data m2 ∧ m2.df = false) (ws0 := []) rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) rfl rfl (bd := []) rfl (fun q hq ↦ absurd hq List.not_mem_nil) hm
    ok_Cmp_1354.2.2.2.2.2.2.2.2.2.2.2.2 hpc free_nil (by decide) ok_Cmp_1354.2.2.2.2.2.2.2.2.2.2.1
    ok_Cmp_1354.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (fun q hq ↦ absurd hq List.not_mem_nil) (fun σ hS hrsp hdf ↦ ?_)
    fun σ m2 hS ⟨⟨hiff, hso, hsv⟩, hdf2⟩ ↦ ?_).mono fun st2 h ↦ h.elim (fun ⟨nb', h⟩ ↦ ?_) False.elim
  · have hmem : ∀ {a : BitVec 64}, (a, 8 * N) ∈ [(b, 8 * N), (b1, 8 * N)] →
        Mapped st1.data.dmem a (8 * N) ∧ NoWrap a (8 * N) := fun ha ↦
      ⟨(hS.sofar.apart.2.2 _ (hS.live ha)).1, (hS.sofar.apart.2.2 _ (hS.live ha)).2.1⟩
    have h1 := hmem (a := b1) (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2 := hmem (a := b) List.mem_cons_self
    refine (hbc st1.data ⟨⟨(hS.sofar.rtPre_callee hrsp).1, ?_⟩, hS.sofar.callRule hX.layout hrsp hdf⟩).mono fun s h ↦ .inl ⟨h.1, h.2.1, h.2.2⟩
    rw [hrdi, hrsi, hrdx]
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  · rw [hrdi, hrsi, hrdx] at hiff
    obtain ⟨hrt, hh⟩ := quiet_ret (hS.sofar.rtPre_callee hrsp1) hso hsv
    exact ⟨σ, [], _, hrt, fun _ h ↦ False.elim h, fun _ h ↦ .inl h, hh, List.nodup_nil,
      fun b hb ↦ absurd hb List.not_mem_nil, fun x ↦ by simp, hdf2,
      fun _ _ ↦ ⟨rfl, hK.blk, hK.fst, hiff.trans (fill_bytes h1 h2)⟩⟩
  · obtain ⟨-, -, -, rfl, -⟩ := id h.p
    exact ⟨_, h.imp fun _ h ↦ h.2⟩

/-- **The two starts compared** (1339): to 1363 when they are equal, else to 1545. -/
theorem cmp_walk (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) (hbc : BcmpSpecDf (X.c.S + walkFrame))
    (W : CmpW X k f n f' n' N) (h60 : m < 2 ^ 60) (hnb : Snd b m nb)
    (hA : X.At cmp (nb ++ [(b1, 8 * N)]) (PdQ b b1 (pair32 f n) N m v pw m fun _ ↦ True) g st)
    (kS : StEq f n f' n' N m v pw → ∀ g' st', X.At f2 [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st')
    (kD : ¬ StEq f n f' n' N m v pw → ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, -, hF, hK, -⟩ := hA.p
  have eN : g 224 = BitVec.ofNat 64 N := (hgs 224 rfl).trans W.cnt
  have hlt := W.lt
  have hstart : ∀ r {c : Bool}, (SBool.not (.cmp .eq .W64 (.var 317) startKS)).eval
      ((cmp.withRet r).envAt X.c.k g st.data) = c → ((f = f' ∧ n = n') ↔ c = false) := fun r _ hc ↦
    start_cond hK.start (W.start ((cmp.withRet r).envAt X.c.k g st.data) hgs) W.f32 W.n32 W.f32' W.n32' hc
  have hcnt : ∀ r {c : Bool}, (SBool.not (.cmp .eq .W64 (.var 224) (.var 316))).eval
      ((cmp.withRet r).envAt X.c.k g st.data) = c → (N = m ↔ c = false) := fun r c hc ↦ by
    have e : (SBool.not (.cmp .eq .W64 (.var 224) (.var 316))).eval ((cmp.withRet r).envAt X.c.k g st.data) =
        !decide (N = m) := by
      show (!CmpOp.apply .eq .W64 (g 224) (g 316)) = _
      rw [eN, hK.cnt, eq64 (by omega) (by omega)]
    rw [← hc, e, Bool.not_eq_false', decide_eq_true_eq]
  have hz : ∀ r {c : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 316) (.var 316)) (.lit 0)).eval
      ((cmp.withRet r).envAt X.c.k g st.data) = c → (m = 0 ↔ c = true) := fun r c hc ↦ by
    have e : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 316) (.var 316)) (.lit 0)).eval
        ((cmp.withRet r).envAt X.c.k g st.data) = decide (g 316 = 0) := cT_eval _ (.var 316)
    rw [← hc, e, hK.cnt, decide_eq_true_eq]
    exact (ofNat_eq_zero (by omega)).symm
  by_cases h : (f = f' ∧ n = n') ∧ N = m
  · -- the counts and the frames agree
    obtain ⟨hfn, rfl⟩ := h
    have hnb' : nb = [(b, 8 * N)] := hnb.elim (fun h ↦ absurd h.1 (Nat.ne_of_gt W.pos)) fun h ↦ h.2
    subst hnb'
    refine At2.walkRetB hX.placed hA free_Cmp wCmp 1354
      ⟨fun _ ↦ trivial, fun hc ↦ absurd ((hstart 1354 hc.2.1).1 hfn) (by decide), fun _ ↦ trivial,
        fun hc ↦ absurd ((hcnt 1354 hc.2.1).1 rfl) (by decide), fun _ ↦ rfl, trivial⟩
      ⟨fun st' ⟨_, hc, _⟩ ↦ absurd ((hstart 1354 hc.2.1).1 hfn) (by decide),
        fun st' ⟨_, hc, _⟩ ↦ absurd ((hstart 1354 hc.2.1).1 hfn) (by decide),
        fun st' ⟨_, hc, _⟩ ↦ absurd ((hcnt 1354 hc.2.1).1 rfl) (by decide),
        fun st' ⟨_, hc, _⟩ ↦ absurd ((hcnt 1354 hc.2.1).1 rfl) (by decide), fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    refine (cmp_bcmp hX hbc W hA hm hpc).bind fun st2 ⟨g2, h2⟩ ↦ ?_
    exact bc_walk hX hfree W.cnt W.pos hlt h2 (fun h ↦ kS ⟨⟨hfn, rfl⟩, h⟩) fun h g3 st3 h3 ↦
      dc_walk hX hfree W.cnt W.pos hlt h3 (kD fun h' ↦ h h'.2)
  · -- the frames or the counts differ
    have hA' := At2.withRet hA free_Cmp 1653
    have hD : ¬ StEq f n f' n' N m v pw := fun h' ↦ h h'.1
    -- a leaf at 1653 without a second block
    have go0 : ∀ {st' : MachineState}, m = 0 → Match ((cmp.withRet 1653).envAt X.c.k g st.data) wCmp.S0 st'.data →
        st'.pc = Host.addrOf (X.c.k + 1653) → Eventually (step1 Host.exe) R st' := fun h0 hm hpc ↦ by
      have hnb' : nb = [] := hnb.elim (fun h ↦ h.2) fun h ↦ absurd h.1 (by omega)
      subst hnb'
      exact dc_walk hX hfree W.cnt W.pos hlt (Px.next0 (B := dc) (ws0 := []) (Q' := fun g _ ↦ g 227 = b1) hX hA' rfl rfl rfl
        rfl (bd := []) rfl (fun q hq ↦ absurd hq List.not_mem_nil) hm hpc free_nil ok_Cmp_1653.1 ok_Cmp_1653.2.1
        (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) fun _ _ _ _ ↦ hK.fst) (kD hD)
    -- the second block freed
    have go1 : ∀ {st1 : MachineState}, m ≠ 0 → Match ((cmp.withRet 1653).envAt X.c.k g st.data) wCmp.S1 st1.data →
        Stop.Ok ((cmp.withRet 1653).envAt X.c.k g st.data) X.c.k st1 (.call "free" 1653) →
        Eventually (step1 Host.exe) R st1 := fun h0 hm hpc ↦ by
      have hnb' : nb = [(b, 8 * m)] := hnb.elim (fun h ↦ absurd h.1 h0) fun h ↦ h.2
      subst hnb'
      exact (free_snd (B := dc) hX hfree hA' rfl rfl rfl rfl hm ok_Cmp_1653.2.2.2.2.1 cmp_regs.2.1 hK.blk hpc
        ok_Cmp_1653.2.2.1 ok_Cmp_1653.2.2.2.1 hK.fst).bind fun st2 ⟨g2, h2⟩ ↦
          dc_walk hX hfree W.cnt W.pos hlt h2 (kD hD)
    refine At2.walkRetB hX.placed hA free_Cmp wCmp 1653
      ⟨fun _ ↦ trivial, fun _ ↦ rfl, fun _ ↦ trivial, fun _ ↦ rfl,
        fun hc ↦ absurd ⟨(hstart 1653 hc.2.1).2 rfl, (hcnt 1653 hc.1).2 rfl⟩ h, trivial⟩
      ⟨fun st' ⟨hm, hc, hpc⟩ ↦ go0 ((hz 1653 hc.1).2 rfl) hm hpc,
        fun st' ⟨hm, hc, hpc⟩ ↦ go1 (fun h ↦ absurd ((hz 1653 hc.1).1 h) (by decide)) hm hpc,
        fun st' ⟨hm, hc, hpc⟩ ↦ go0 ((hz 1653 hc.1).2 rfl) hm hpc,
        fun st' ⟨hm, hc, hpc⟩ ↦ go1 (fun h ↦ absurd ((hz 1653 hc.1).1 h) (by decide)) hm hpc,
        fun st' ⟨_, hc, _⟩ ↦ absurd ⟨(hstart 1653 hc.2.1).2 rfl, (hcnt 1653 hc.1).2 rfl⟩ h, trivial⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
