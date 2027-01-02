module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartWalk
import ProverAsm.Heavy

/-!
# The slots of the dispatch of `pack_products_buckets` (x86-64)

`slots_run`: from directive `471` to `603`, the test of `IN_TASK`: the job's words are in the frame, and a block has an empty slot of 128 bytes for each thread; or `posix_memalign` was refused.

With `2 ^ 63` bytes of slots or more the code ends at a capacity overflow, so the number of threads is a premise (`Round.threads_room`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The first `j` slots** of 128 bytes from `q` are empty. -/
def SlotsE (dm : DataMem) (q : BitVec 64) (j : Nat) : Prop := ∀ w < j, WordAt dm (q + BitVec.ofNat 64 (128 * w)) 8 18446744073709551615

/-- The number of tasks. -/
abbrev LCall.tk (c : LCall) (P : Nat) : Nat := 2 * heldOf c.w.written (2 ^ (P - 5))

/-- The words that the function keeps from `471` on. -/
def W471 (c : LCall) (P : Nat) (rounds wt ob : BitVec 64) : List (Nat × BitVec 64) :=
  [(80, ob), (336, 1600#64), (1088, c.wb.1), (2448, BitVec.ofNat 64 (c.tk P)), (2456, wt), (2464, BitVec.ofNat 64 (c.tk P))] ++ (Wtw c ++ (W132 c P rounds 0).drop 4)

/-- The job's words: the groups, the job's environment, the slots' bytes. -/
def Wjob (c : LCall) (T : Nat) (ob sb : BitVec 64) : List (Nat × BitVec 64) :=
  [(5328, 24#64), (5336, ob), (5344, 24#64), (5352, 24#64), (5360, sb), (5368, 24#64), (3024, c.l + 1104#64), (3032, c.l + 5328#64), (3040, c.l + 2448#64), (3816, c.l + 39#64), (3824, c.l + 39#64), (3832, c.l + 3024#64),
    (48, BitVec.ofNat 64 (128 * T)), (656, 9223372036854775680#64)]

/-- The words of the slots at `q`, and the job's two words. -/
def Wsl (c : LCall) (T : Nat) (q : BitVec 64) : List (Nat × BitVec 64) :=
  [(49872, BitVec.ofNat 64 T), (49880, q), (49888, BitVec.ofNat 64 T), (11472, q), (11480, 1#64), (11488, BitVec.ofNat 64 T), (4944, c.l + 11472#64), (4952, c.l + 3816#64), (208, BitVec.ofNat 64 T), (272, q)]

/-- The blocks from `471` on. -/
abbrev blG (c : LCall) (P : Nat) (rounds wt ob sb : BitVec 64) : List Region := [(sb, 12336), (ob, 76800), (wt, 24 * c.tk P), (rounds, 16)]

/-- **The data that the job reads**, in the blocks. -/
structure JobData (c : LCall) (P d : Nat) (rounds wt ob sb : BitVec 64) (dm : DataMem) : Prop where
  rounds : RoundsAt d dm rounds
  weights : EsF dm wt (c.tk P) (taskW (eqF c) c.w.written (2 ^ (P - 5)))
  groups : GroupsAt c dm ob sb 24

/-- **At `603`**, the test of `IN_TASK`. -/
structure At603 [Host] (k : Nat) (c : LCall) (P d : Nat) (rounds wt ob sb q : BitVec 64) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (st : MachineState) : Prop where
  at_ : AtL k c lines ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) c.sp c.pf c.h.proof σc 603 st
  words : FWs c st.data.dmem (Wsl c c.X.T q ++ (Wjob c c.X.T ob sb ++ W471 c P rounds wt ob))
  data : JobData c P d rounds wt ob sb st.data.dmem
  align : q.toNat % 128 = 0
  empty : SlotsE st.data.dmem q c.X.T
  rax : reg st.data .rax = c.X.tb + BitVec.ofNat 64 c.X.dtp
  r12 : reg st.data .r12 = q
  r13 : reg st.data .r13 = BitVec.ofNat 64 (heldOf c.w.written (2 ^ (P - 5)))
  r14 : reg st.data .r14 = BitVec.ofNat 64 c.X.T

end

public section

/-! ## Numbers -/

/-- The two tests of the slots' bytes, where they fit. -/
theorem big_ok (x y : BitVec 64) : CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y (BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = true := by
  have h : ∀ v : BitVec 64, low .W8 (v.replaceLow (low .W8 (BitVec.ofNat 64 0))) = 0#8 := fun v ↦ setWidth_replaceLow v 0#8
  simp only [CmpOp.apply, BinOp.apply, h]
  rfl

section
variable [Host] {k S Si : Nat} {c : LCall} {P d : Nat} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st s : MachineState} {rounds wt ob sb q : BitVec 64}
  {R : MachineState → Prop}

/-! ## The calls -/

/-- **A call of `__tls_get_addr`** on `IN_TASK`'s index. -/
theorem LRun.tls (htls : TlsGetAddrSpec c.rt Si c.X.tb) (hplt : PltJmp "__tls_get_addr") (hSi : Fits c Si) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! "__tls_get_addr@PLT") (hdi : reg st.data .rdi = addrOf inTaskTlsIndexLabel)
    (cont : ∀ st' σ', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LSt c.dc 16 (Keep c σc st.data.dmem) [(0, 16)] st.data σ' st'.data →
      LRun c lines bl sp' pf' pv σ' st'.data → reg st'.data .rax = c.X.tb + BitVec.ofNat 64 c.X.dtp → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, -⟩ := h.callPre he hr hdf hSi
  obtain ⟨i1, i2, i3⟩ := h.disp.tlsIdx
  refine Eventually.bind (Spec.apply (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σc) hpc ⟨hpre, by rw [hdi]; exact i2, by rw [hdi]; exact i3, hcr⟩) fun st' ⟨h1, h2, ⟨⟨σ', hpost, hl, hax, hhk⟩, h4⟩⟩ ↦ ?_
  obtain ⟨a1, a2, -⟩ := h.alloc he hr hdf hSi (Skip.Frame.of_post hpost hhk) h2 h4 (hpost.1.1 .rbp rfl) (List.mem_singleton_self _) fun q hq ↦ .inl hq
  exact cont st' σ' h1 (fun r hr ↦ hpost.1.1 r hr) a1 (a2 hl) (by rw [hax, hdi, i1.2])

/-- **A call of `posix_memalign`** of `n` bytes aligned to `128`, the pointer's word at the frame's offset `o`. -/
theorem AtCall.memalign (L : Lib c S) (he : LEntry c) {j : Nat} (H : AtCall k c lines bl sp' pf' pv σc "posix_memalign" j st) {o n : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 8 ≤ 74480)
    (hsi : reg st.data .rsi = 128#64) (hn : (reg st.data .rdx).toNat = n) (hpos : 0 < n)
    (null : ∀ st' σ', AtL k c lines bl sp' pf' pv σ' j st' → (reg st'.data .rax).setWidth 32 ≠ 0 → Kp c σc [(0, 16), (o, o + 8)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' → Reaches st st' → Host.refuses → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ' q, AtL k c lines ((q, n) :: bl) sp' pf' pv σ' j st' → (reg st'.data .rax).setWidth 32 = 0 → q ≠ 0 → q.toNat % 128 = 0 → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 q.toNat →
      Kp c σc [(0, 16), (o, o + 8)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' → BlSame bl st.data.dmem st'.data.dmem → Reaches st st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine withReach (P := fun st' ↦ ∃ σ', st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ LSt c.dc 16 (Keep c σc st.data.dmem) [(0, 16), (o, o + 8)] st.data σ' st'.data ∧
      (((reg st'.data .rax).setWidth 32 ≠ 0 ∧ LRun c lines bl sp' pf' pv σ' st'.data ∧ Host.refuses) ∨
        ((reg st'.data .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64, WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 q.toNat ∧ q.toNat % (reg st.data .rsi).toNat = 0 ∧ Got c lines bl sp' pf' pv σc st.data.dmem q n σ' st'.data)))
    (fun R hR ↦ H.run.memalign L.memalign L.fits he H.rsp H.df H.pc hdi ho ho' ⟨7, by decide, by rw [hsi]; rfl⟩ hn hpos fun st' σ' h1 h2 h3 h4 ↦ hR st' ⟨σ', h1, h2, h3, h4⟩) fun st' ⟨σ', h1, h2, h3, h4⟩ hre ↦ ?_
  have h3' : LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16), (o, o + 8)] st.data σ' st'.data := h3.sub fun q hq ↦ hq.1
  rcases h4 with ⟨h4, hR, why⟩ | ⟨h4, q, w, hal, hne, hR, -⟩
  · exact null st' σ' (H.back he h1 h2 h3' (fun q hq ↦ hq.elim False.elim False.elim) hR) h4 ⟨h2, h3'⟩ hre why
  · rw [hsi] at hal
    exact cont st' σ' q (H.back he h1 h2 h3' (fun q hq ↦ hq.elim False.elim False.elim) hR) h4 hne hal w ⟨h2, h3'⟩ ((⟨h2, h3'⟩ : Kp ..).bl he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) hre

/-! ## What stays -/

omit [Host] in
theorem JobData.same {dm dm' : DataMem} (h : JobData c P d rounds wt ob sb dm) (hs : BlSame (blG c P rounds wt ob sb) dm dm') : JobData c P d rounds wt ob sb dm' := by
  refine ⟨h.rounds.same hs (by simp), h.weights.same hs (m := 24 * c.tk P) (by simp) (Nat.le_refl _), fun g hg ↦ ⟨(h.groups g hg).1.agree fun j hj ↦ ?_, (h.groups g hg).2.agree fun j hj ↦ ?_⟩⟩
  · rw [Prove.add_add_ofNat]; exact hs (sb, 12336) (by simp) _ (inRange_of_lt _ (by show _ < 12336; omega))
  · rw [Prove.add_add_ofNat]; exact hs (ob, 76800) (by simp) _ (inRange_of_lt _ (by show _ < 76800; omega))

/-- **More slots are empty**, after a walk that writes in them. -/
theorem SlotsE.grow {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') (he : LEntry c) (R : LRun c lines bl sp' pf' pv σc st.data) {N j n e : Nat} (hb : (q, 128 * N) ∈ bl) {l : List (Nat × Nat)}
    (hT : T.hp = [(1, l)]) (hr : env.regions[1]? = some (q + BitVec.ofNat 64 (128 * j), n)) (hn : 128 * j + n ≤ 128 * N) (h : SlotsE st.data.dmem q j)
    (hw : ∀ u < e, WordAt st'.data.dmem (q + BitVec.ofNat 64 (128 * (j + u))) 8 18446744073709551615) : SlotsE st'.data.dmem q (j + e) := fun w hw' ↦ by
  rcases Nat.lt_or_ge w j with h1 | h1
  · refine (h w h1).of_agree fun t ht ↦ ?_
    rw [Prove.add_add_ofNat]
    exact W.off he R hb (Sub.refl _) hT hr hn (show _ < 128 * N by omega) (.inl (by omega))
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact hw u (by omega)

/-- **The loops over the slots**, at directive `i`, since the state `s`: the first `j` slots are empty. -/
structure SlAt (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl0 : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (q : BitVec 64) (s : MachineState) (i j : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines ((q, 128 * c.X.T) :: bl0) sp' pf' pv σc i st
  ke : Ke c [.r12, .r13, .r14] [(0, 16)] (fun _ ↦ False) (InRange q (128 * c.X.T)) σc σc s st
  empty : SlotsE st.data.dmem q j

/-- **The last slots**, one a turn, `t` of `m` done. -/
theorem slots_last (hp : Placed Rows.layerCode k) (he : LEntry c) {bl0 : List Region} {m a : Nat} (hm : a + m = c.X.T) (hm4 : m < 4) : ∀ f t, t + f + 1 = m → ∀ st, SlAt k c lines bl0 sp' pf' pv σc q s 584 (a + t) st →
    reg st.data .rcx = q + BitVec.ofNat 64 (128 * a) → reg st.data .rdx = BitVec.ofNat 64 (128 * t) → reg st.data .rax = BitVec.ofNat 64 (128 * m) →
    Eventually (step1 Host.exe) (SlAt k c lines bl0 sp' pf' pv σc q s 590 c.X.T) st := by
  intro f
  induction f with
  | zero | succ f ih => ?_
  all_goals
    intro t ht st Q cx dx ax
    have hb : (q, 128 * c.X.T) ∈ (q, 128 * c.X.T) :: bl0 := List.mem_cons_self ..
    have hR := Q.at_.run.block_reg he hb
    have hnw : q.toNat + 128 * c.X.T ≤ 2 ^ 64 := hR.2.2.1
    have ex : slX.eval (VEnv st.data c.dc [(q + BitVec.ofNat 64 (128 * (a + t)), 8)] [] fun _ ↦ 0) = BitVec.ofNat 64 (128 * (t + 1)) := by
      show BinOp.apply .sub .W64 (reg st.data .rdx) (BitVec.ofNat 64 18446744073709551488) = _
      rw [dx]
      have : t < 4 := by omega
      interval_cases t <;> decide
    have hsub : ∀ p, InRange (q + BitVec.ofNat 64 (128 * (a + t))) 8 p → InRange q (128 * c.X.T) p := fun p hp ↦ inRange_sub hp (by omega)
    have key : ∀ j b st', AtL k c lines ((q, 128 * c.X.T) :: bl0) sp' pf' pv σc j st' → Went k c lines ((q, 128 * c.X.T) :: bl0) sp' pf' pv σc (VEnv st.data c.dc [(q + BitVec.ofNat 64 (128 * (a + t)), 8)] [] fun _ ↦ 0) (toSlD j b) st st' →
        SlAt k c lines bl0 sp' pf' pv σc q s j (a + (t + 1)) st' ∧ reg st'.data .rcx = q + BitVec.ofNat 64 (128 * a) ∧ reg st'.data .rdx = BitVec.ofNat 64 (128 * (t + 1)) ∧ reg st'.data .rax = BitVec.ofNat 64 (128 * m) := fun j b st' H' W ↦
      ⟨⟨H', Q.ke.tt (W.kd rfl (by simp [toSlD, same]) (by simp [toSlD]) fun p hp ↦ hsub p (heap1 rfl rfl hp)), Q.empty.grow (j := a + t) (e := 1) W he Q.at_.run hb rfl rfl (by omega) fun u hu ↦ by
          obtain rfl : u = 0 := by omega
          have := W.words (1, 0, emS) (by simp [toSlD])
          rw [show (VEnv st.data c.dc [(q + BitVec.ofNat 64 (128 * (a + t)), 8)] [] fun _ ↦ 0).base 1 = q + BitVec.ofNat 64 (128 * (a + t)) from rfl, Prove.add_add_ofNat] at this
          exact this⟩, W.sam cx (by simp [toSlD, same]), W.reg (v := slX) (by simp [toSlD]) ex, W.sam ax (by simp [toSlD, same])⟩
    have cond : ∀ j b st', Went k c lines ((q, 128 * c.X.T) :: bl0) sp' pf' pv σc (VEnv st.data c.dc [(q + BitVec.ofNat 64 (128 * (a + t)), 8)] [] fun _ ↦ 0) (toSlD j b) st st' → (!decide (m = t + 1)) = b := fun j b st' W ↦ by
      have h := W.conds (.not (.cmp .eq .W64 (.reg .rax) slX), b) (by simp [toSlD])
      have e : (!CmpOp.apply .eq .W64 (reg st.data .rax) (slX.eval (VEnv st.data c.dc [(q + BitVec.ofNat 64 (128 * (a + t)), 8)] [] fun _ ↦ 0))) = b := h
      rw [ax, ex, ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega)] at e
      rw [← e]
      exact congrArg _ (decide_eq_decide.mpr (by omega))
    refine Q.at_.goW hp he [(q + BitVec.ofNat 64 (128 * (a + t)), 8)] (fun _ ↦ 0) okslD ⟨rfl, trivial⟩ rfl ⟨hR.sub (by decide) (by omega), trivial⟩ (ap_one _ _) trivial trivial ⟨?_, trivial⟩ trivial trivial trivial
      ⟨fun p hp ↦ .inr ⟨_, hb, hsub _ (heap1 rfl rfl hp)⟩, fun p hp ↦ .inr ⟨_, hb, hsub _ (heap1 rfl rfl hp)⟩, trivial⟩ ⟨fun st' H' W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
    · show BinOp.apply .add .W64 (reg st.data .rcx) (reg st.data .rdx) = q + BitVec.ofNat 64 (128 * (a + t)) + BitVec.ofInt 64 0
      rw [cx, dx, ProverX64V3Clmul.Trace.add_ofInt_zero, ProverX64V3Clmul.Trace.add_apply, Nat.mul_add, Prove.add_add_ofNat]
    · have hc := cond _ _ _ W
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      first
        | exact absurd ht.symm hc
        | obtain ⟨g1, g2, g3, g4⟩ := key _ _ st' H' W
          exact ih (t + 1) (by omega) st' g1 g2 g3 g4
    · have hc := cond _ _ _ W
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
      have g1 := (key _ _ st' H' W).1
      rw [show a + (t + 1) = c.X.T by omega] at g1
      exact .done _ g1

omit [Host] in
theorem shl32_7 {n : Nat} (h : n < 4) : BinOp.apply .shl .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * n) := by
  interval_cases n <;> rfl

/-- **Four slots a turn**, `t` of the turns done, and then the last ones. -/
theorem slots_four (hp : Placed Rows.layerCode k) (he : LEntry c) (hT : 640 * c.X.T < 2 ^ 63) {bl0 : List Region} : ∀ f t, t + f + 1 = c.X.T / 4 → ∀ st, SlAt k c lines bl0 sp' pf' pv σc q s 567 (4 * t) st →
    reg st.data .rcx = BitVec.ofNat 64 (4 * t) → reg st.data .rsi = q + BitVec.ofNat 64 (512 * t + 384) → reg st.data .rdx = BitVec.ofNat 64 (4 * (c.X.T / 4)) → reg st.data .rax = BitVec.ofNat 64 (c.X.T % 4) → reg st.data .r12 = q →
    Eventually (step1 Host.exe) (SlAt k c lines bl0 sp' pf' pv σc q s 590 c.X.T) st := by
  intro f
  induction f with
  | zero | succ f ih => ?_
  all_goals
    intro t ht st Q cx si dx ax h12
    have hb : (q, 128 * c.X.T) ∈ (q, 128 * c.X.T) :: bl0 := List.mem_cons_self ..
    have hR := Q.at_.run.block_reg he hb
    have hnw : q.toNat + 128 * c.X.T ≤ 2 ^ 64 := hR.2.2.1
    have hsub : ∀ p, InRange (q + BitVec.ofNat 64 (512 * t)) 512 p → InRange q (128 * c.X.T) p := fun p hp ↦ inRange_sub hp (by omega)
    have ec : (Sym.bin .add .W64 (.lit 4) (.reg .rcx)).eval (VEnv st.data c.dc [(q + BitVec.ofNat 64 (512 * t), 512)] [] fun _ ↦ 0) = BitVec.ofNat 64 (4 * (t + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rcx) = _
      rw [cx, ProverX64V3Clmul.Trace.add_ofNat_apply]; exact congrArg _ (by omega)
    have key : ∀ j rs cs st', AtL k c lines ((q, 128 * c.X.T) :: bl0) sp' pf' pv σc j st' → Went k c lines ((q, 128 * c.X.T) :: bl0) sp' pf' pv σc (VEnv st.data c.dc [(q + BitVec.ofNat 64 (512 * t), 512)] [] fun _ ↦ 0) (toSlC j rs cs) st st' →
        SlAt k c lines bl0 sp' pf' pv σc q s j (4 * (t + 1)) st' ∧ reg st'.data .r12 = q := fun j rs cs st' H' W ↦
      ⟨⟨H', Q.ke.tt (W.kd rfl (by simp [toSlC, same]) (by simp [toSlC]) fun p hp ↦ hsub p (heap1 rfl rfl hp)), Q.empty.grow (j := 4 * t) (e := 4) W he Q.at_.run hb rfl (by rw [show 128 * (4 * t) = 512 * t by omega]; rfl) (n := 512) (by omega) fun u hu ↦ by
          have := W.words (1, 128 * u, emS) (by interval_cases u <;> simp [toSlC])
          rw [show (VEnv st.data c.dc [(q + BitVec.ofNat 64 (512 * t), 512)] [] fun _ ↦ 0).base 1 = q + BitVec.ofNat 64 (512 * t) from rfl, Prove.add_add_ofNat] at this
          rw [show 128 * (4 * t + u) = 512 * t + 128 * u by omega]
          exact this⟩, W.sam h12 (by simp [toSlC, same])⟩
    have c4 : ∀ {T : To} {st' : MachineState} {b : Bool}, Went k c lines ((q, 128 * c.X.T) :: bl0) sp' pf' pv σc (VEnv st.data c.dc [(q + BitVec.ofNat 64 (512 * t), 512)] [] fun _ ↦ 0) T st st' → (slC4, b) ∈ T.conds →
        (!decide (c.X.T / 4 = t + 1)) = b := fun {T st' b} W hc ↦ by
      have e : (!CmpOp.apply .eq .W64 (reg st.data .rdx) ((Sym.bin .add .W64 (.lit 4) (.reg .rcx)).eval (VEnv st.data c.dc [(q + BitVec.ofNat 64 (512 * t), 512)] [] fun _ ↦ 0))) = b := W.conds _ hc
      rw [dx, ec, ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega)] at e
      rw [← e]
      exact congrArg _ (decide_eq_decide.mpr (by omega))
    have r4 : ∀ {T : To} {st' : MachineState} {b : Bool}, Went k c lines ((q, 128 * c.X.T) :: bl0) sp' pf' pv σc (VEnv st.data c.dc [(q + BitVec.ofNat 64 (512 * t), 512)] [] fun _ ↦ 0) T st st' → (slR4, b) ∈ T.conds →
        decide (c.X.T % 4 = 0) = b := fun {T st' b} W hc ↦ by
      have e : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rax) (reg st.data .rax)) (BitVec.ofNat 64 0) = b := W.conds _ hc
      rw [and_self_ap, ax, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)] at e
      exact e
    refine Q.at_.goW hp he [(q + BitVec.ofNat 64 (512 * t), 512)] (fun _ ↦ 0) (known := [(.rsi, .ptr 1 384)]) okslC ⟨rfl, trivial⟩ rfl ⟨hR.sub (by decide) (by omega), trivial⟩ (ap_one _ _) ⟨?_, trivial⟩ trivial trivial trivial trivial trivial
      ⟨fun p hp ↦ .inr ⟨_, hb, hsub _ (heap1 rfl rfl hp)⟩, fun p hp ↦ .inr ⟨_, hb, hsub _ (heap1 rfl rfl hp)⟩, fun p hp ↦ .inr ⟨_, hb, hsub _ (heap1 rfl rfl hp)⟩, trivial⟩ ⟨fun st' H' W ↦ ?_, fun st' H' W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
    · show reg st.data .rsi = q + BitVec.ofNat 64 (512 * t) + BitVec.ofInt 64 384
      rw [si, show BitVec.ofInt 64 384 = BitVec.ofNat 64 384 by decide, Prove.add_add_ofNat]
    · have hc := c4 (b := true) W (by simp [toSlC])
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      first
        | exact absurd ht.symm hc
        | obtain ⟨g1, g2⟩ := key _ _ _ st' H' W
          refine ih (t + 1) (by omega) st' g1 (W.reg (v := .bin .add .W64 (.lit 4) (.reg .rcx)) (by simp [toSlC]) ec) (W.reg (v := .ptr 1 896) (by simp [toSlC]) ?_) (W.sam dx (by simp [toSlC, same])) (W.sam ax (by simp [toSlC, same])) g2
          show q + BitVec.ofNat 64 (512 * t) + BitVec.ofInt 64 896 = _
          rw [show BitVec.ofInt 64 896 = BitVec.ofNat 64 896 by decide, Prove.add_add_ofNat]; exact congrArg (q + BitVec.ofNat 64 ·) (by omega)
    · have hc := c4 (b := false) W (by simp [toSlC])
      have h0 := r4 (b := true) W (by simp [toSlC])
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hc h0
      have g1 := (key _ _ _ st' H' W).1
      rw [show 4 * (t + 1) = c.X.T by omega] at g1
      exact .done _ g1
    · have hc := c4 (b := false) W (by simp [toSlC])
      have h0 := r4 (b := false) W (by simp [toSlC])
      simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at hc h0
      have g1 := (key _ _ _ st' H' W).1
      refine slots_last hp he (a := 4 * (t + 1)) (m := c.X.T % 4) (by omega) (by omega) (c.X.T % 4 - 1) 0 (by omega) st' g1 (W.reg (v := .bin .add .W64 (.reg .r12) (.bin .shl .W64 (.bin .add .W64 (.lit 4) (.reg .rcx)) (.lit 7))) (by simp [toSlC]) ?_)
        (W.reg (v := .lit 0) (by simp [toSlC]) rfl) (W.reg (v := .bin .shl .W32 (.reg .rax) (.lit 7)) (by simp [toSlC]) ?_)
      · show BinOp.apply .add .W64 (reg st.data .r12) (BinOp.apply .shl .W64 ((Sym.bin .add .W64 (.lit 4) (.reg .rcx)).eval (VEnv st.data c.dc [(q + BitVec.ofNat 64 (512 * t), 512)] [] fun _ ↦ 0)) (BitVec.ofNat 64 7)) = _
        rw [ec, h12, Round.shl7, ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm]; rfl
      · show BinOp.apply .shl .W32 (reg st.data .rax) (BitVec.ofNat 64 7) = _
        rw [ax, shl32_7 (by omega)]

/-- **After `posix_memalign`**: the slots' block `q`, its address in the frame, and the job's words. -/
structure SlGot (k : Nat) (c : LCall) (P d : Nat) (rounds wt ob sb q : BitVec 64) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (i : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) c.sp c.pf c.h.proof σc i st
  words : FWs c st.data.dmem (Wjob c c.X.T ob sb ++ W471 c P rounds wt ob)
  data : JobData c P d rounds wt ob sb st.data.dmem
  align : q.toNat % 128 = 0
  r13 : reg st.data .r13 = BitVec.ofNat 64 (heldOf c.w.written (2 ^ (P - 5)))
  r14 : reg st.data .r14 = BitVec.ofNat 64 c.X.T

/-- **The allocation of the slots** (`471` to `532`). -/
theorem slots_alloc (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (N : Nums c P d) (hT : 640 * c.X.T < 2 ^ 63) (Q : At471 k c P d rounds wt ob sb lines σc st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ q σ', SlGot k c P d rounds wt ob sb q lines σ' 532 st' ∧ (reg st'.data .rax).setWidth 32 = 0 ∧ q ≠ 0 ∧ WordAt st'.data.dmem (c.l + BitVec.ofNat 64 11472) 8 q.toNat ∧
      reg st'.data .r12 = 128#64 ∧ BitVec.ofNat 64 c.X.T = reg st'.data .r15 + reg st'.data .rbx) st := by
  have H := Q.at_
  obtain ⟨pe, ef, t1, t2, t3, hsum, hT1⟩ := H.run.disp.pub.topo
  have hsum : c.X.T = pe + ef := hsum
  have hT1 : 1 ≤ c.X.T := hT1
  obtain ⟨w1, -, w3⟩ := H.run.wit_words he N
  have t4 : (BitVec.ofNat 64 (P + 4)).toNat = P + 4 := by rw [BitVec.toNat_ofNat]; have := N.high; omega
  have hw := N.written
  have hn := nb_lt N.high
  have t5 : (BitVec.ofNat 64 c.w.written).toNat = c.w.written := by rw [BitVec.toNat_ofNat]; omega
  rw [← t4] at w1
  rw [← t5] at w3
  have g := H.got he (f := "posix_memalign") (by decide)
  have tp : (BitVec.ofNat 64 pe).toNat = pe := by rw [BitVec.toNat_ofNat]; omega
  have te : (BitVec.ofNat 64 ef).toNat = ef := by rw [BitVec.toNat_ofNat]; omega
  have eT : slT.eval (VEnv st.data c.dc [(gotAddr "posix_memalign", 8), (c.wit, 88), (addrOf topologyLabel, 20)] [1, 2, 3] (vals [sb, ob, BitVec.ofNat 64 (P + 4), BitVec.ofNat 64 c.w.written, BitVec.ofNat 64 pe, BitVec.ofNat 64 ef])
      (Host.addrOf (k + 532)).toBitVec) = BitVec.ofNat 64 c.X.T := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 pe) (BitVec.ofNat 64 ef) = _
    rw [ProverX64V3Clmul.Trace.add_ofNat_apply, hsum]
  have eN : slN.eval (VEnv st.data c.dc [(gotAddr "posix_memalign", 8), (c.wit, 88), (addrOf topologyLabel, 20)] [1, 2, 3] (vals [sb, ob, BitVec.ofNat 64 (P + 4), BitVec.ofNat 64 c.w.written, BitVec.ofNat 64 pe, BitVec.ofNat 64 ef])
      (Host.addrOf (k + 532)).toBitVec) = BitVec.ofNat 64 (128 * c.X.T) := by
    rw [show slN.eval _ = BinOp.apply .shl .W64 (slT.eval _) (BitVec.ofNat 64 7) from rfl, eT, Round.shl7]; exact congrArg _ (by omega)
  refine H.go hp he [(gotAddr "posix_memalign", 8), (c.wit, 88), (addrOf topologyLabel, 20)] [1, 2, 3] (vals [sb, ob, BitVec.ofNat 64 (P + 4), BitVec.ofNat 64 c.w.written, BitVec.ofNat 64 pe, BitVec.ofNat 64 ef])
    (Host.addrOf (k + 532)).toBitVec (known := []) okslA ⟨rfl, rfl, rfl, trivial⟩ ⟨g.1, H.run.wit_reg he N, H.run.topoReg he H.rsp H.df, trivial⟩ (ap_ro (by simp; omega)) trivial
    ⟨g.2, Q.words.get 1 rfl, Q.words.get 0 rfl, ptrW (Q.words.get 7 rfl), w1, w3, by rw [← tp, ← BitVec.add_zero (addrOf topologyLabel)] at t1; exact t1, by rw [← te] at t2; exact t2, t3, trivial⟩
    trivial ⟨got_al "posix_memalign" (r := 1) (by decide) rfl, (BitVec.add_zero _).symm, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (slN.eval _) (slN.eval _)) (BitVec.ofNat 64 0) ≠ true
    rw [eN, and_self_ap, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    simp; omega
  · have n1 : (SBool.and (.not (.cmp .ult .W64 slN (.lit 9223372036854775680))) (.not (.cmp .eq .W64 slN (.lit 9223372036854775680)))).eval (VEnv st.data c.dc [(gotAddr "posix_memalign", 8), (c.wit, 88), (addrOf topologyLabel, 20)] [1, 2, 3]
        (vals [sb, ob, BitVec.ofNat 64 (P + 4), BitVec.ofNat 64 c.w.written, BitVec.ofNat 64 pe, BitVec.ofNat 64 ef]) (Host.addrOf (k + 532)).toBitVec) = false := by
      show (!CmpOp.apply .ult .W64 (slN.eval _) (BitVec.ofNat 64 9223372036854775680) && !CmpOp.apply .eq .W64 (slN.eval _) (BitVec.ofNat 64 9223372036854775680)) = false
      rw [eN, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide), ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
      simp; omega
    have n2 : (SBool.not (.cmp .eq .W64 (.bin .shr .W64 slT (.lit 57)) (.lit 0))).eval (VEnv st.data c.dc [(gotAddr "posix_memalign", 8), (c.wit, 88), (addrOf topologyLabel, 20)] [1, 2, 3]
        (vals [sb, ob, BitVec.ofNat 64 (P + 4), BitVec.ofNat 64 c.w.written, BitVec.ofNat 64 pe, BitVec.ofNat 64 ef]) (Host.addrOf (k + 532)).toBitVec) = false := by
      show (!CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (slT.eval _) (BitVec.ofNat 64 57)) (BitVec.ofNat 64 0)) = false
      rw [eT, ProverX64V3Clmul.Trace.shr_apply (by omega) 57 (by decide), ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
      simp; omega
    dsimp only [slBig]
    simp only [ev_cmp, ev_bin, ev_ite, n1, n2, ev_lit, Bool.false_eq_true, ite_false]
    rw [big_ok]
    decide
  have H1 := W1.call he H (ours0 rfl) (l := "posix_memalign") (j := 532) rfl rfl
  have f1 : FWs c st1.data.dmem (Wjob c c.X.T ob sb ++ W471 c P rounds wt ob) := by
    refine (W1.fws [(5328, .lit 24, 24#64), (5336, .var 1, ob), (5344, .lit 24, 24#64), (5352, .lit 24, 24#64), (5360, .var 0, sb), (5368, .lit 24, 24#64), (3024, .ptr 0 1104, c.l + 1104#64), (3032, .ptr 0 5328, c.l + 5328#64),
      (3040, .ptr 0 2448, c.l + 2448#64), (3816, .ptr 0 39, c.l + 39#64), (3824, .ptr 0 39, c.l + 39#64), (3832, .ptr 0 3024, c.l + 3024#64), (48, slN, BitVec.ofNat 64 (128 * c.X.T)), (656, .lit 9223372036854775680, 9223372036854775680#64)] (by simp [toSlA])
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, eN, rfl, trivial⟩).append (W1.fwKeep (Q.words.sub fun p hp ↦ ?_))
    simp only [W471, Wgr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    tauto
  have B1 := W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have D1 : JobData c P d rounds wt ob sb st1.data.dmem := (JobData.mk Q.rounds Q.weights Q.groups).same B1
  refine H1.memalign L he (o := 11472) (n := 128 * c.X.T) (W1.reg (v := .ptr 0 11472) (by simp [toSlA]) rfl) (by decide) (by decide) (W1.reg (v := .lit 128) (by simp [toSlA]) rfl)
    (by rw [W1.reg (r := .rdx) (v := slN) (by simp [toSlA]) eN, BitVec.toNat_ofNat]; omega) (by omega) (fun st2 σ2 H2 hax K2 re why ↦ ?_) fun st2 σ2 q H2 hax hne hal hq K2 B2 re ↦ .done _ (.inl ⟨q, σ2, ⟨H2, K2.fw f1, D1.same B2, hal, ?_, ?_⟩, hax, hne, hq, ?_, ?_⟩)
  · -- refused
    have a12 : reg st2.data .r12 = 128#64 := (K2.regs .r12 rfl).trans (W1.reg (v := .lit 128) (by simp [toSlA]) rfl)
    have hc : slR.eval (VEnv st2.data c.dc [] [] (fun _ ↦ 0) (Host.addrOf (k + 522)).toBitVec) = true := by
      show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = true
      rw [Round.eax0]
      simpa using hax
    have fin : ∀ b st3, Went k c lines (blG c P rounds wt ob sb) c.sp c.pf c.h.proof σ2 (VEnv st2.data c.dc [] [] (fun _ ↦ 0) (Host.addrOf (k + 522)).toBitVec) (toSlR [(slR, b)]) st2 st3 → Refused k st st3 := fun b st3 W3 ↦ by
      refine .inl (stop_lib (mem_libs call531 (f := "posix_memalign") (fails := fun v ↦ v.setWidth 32 ≠ 0) rfl) W1.reach H1.pc H1.ret re (H2.pc.trans H1.ret.symm) (by rw [H2.rsp, H1.rsp]; exact (add_add_ofNat c.l 8 8).symm) hax W3.reach (.inl ⟨W3.stop.1, ?_, why⟩))
      rw [W3.regs (.rdi, .lit 128) (List.mem_singleton_self _)]
      exact (by decide : BitVec.ofNat 64 128 ≠ 0)
    exact H2.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 522)).toBitVec (known := [(.r12, .lit 128)]) okslR trivial trivial (ap_ro (by simp)) ⟨a12, trivial⟩ trivial trivial trivial ⟨by dsimp only; rw [hc]; decide, trivial⟩ ⟨rfl, rfl, trivial⟩
      ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun st3 W3 _ ↦ .done _ (.inr (fin _ _ W3)), fun st3 W3 _ ↦ .done _ (.inr (fin _ _ W3)), trivial⟩
  · refine (K2.regs .r13 rfl).trans (W1.reg (v := heldS (.var 3) (blkS 2)) (by simp [toSlA]) ?_)
    simp only [heldS, blkS, ev_bin, ev_un, ev_lit, ev_var, ev_ite, ev_cmp, env_var, vals, List.getD_cons_zero, List.getD_cons_succ]
    rw [nb_eval N.low N.high, held_ap hw hn]
  · exact (K2.regs .r14 rfl).trans (W1.reg (v := slT) (by simp [toSlA]) eT)
  · exact (K2.regs .r12 rfl).trans (W1.reg (v := .lit 128) (by simp [toSlA]) rfl)
  · rw [(K2.regs .r15 rfl).trans (W1.reg (v := .var 5) (by simp [toSlA]) rfl), (K2.regs .rbx rfl).trans (W1.reg (v := .var 4) (by simp [toSlA]) rfl)]
    show _ = BitVec.ofNat 64 ef + BitVec.ofNat 64 pe
    rw [← BitVec.ofNat_add, hsum, Nat.add_comm]

/-- **The slots**, `471` to `603`. -/
theorem slots_run (hp : Placed Rows.layerCode k) (L : Lib c S) (htls : TlsGetAddrSpec c.rt Si c.X.tb) (hplt : PltJmp "__tls_get_addr") (hSi : Fits c Si) (he : LEntry c) (N : Nums c P d) (hT : 640 * c.X.T < 2 ^ 63)
    (Q : At471 k c P d rounds wt ob sb lines σc st) : Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ q σ', At603 k c P d rounds wt ob sb q lines σ' st') st := by
  refine bindR (slots_alloc hp L he N hT Q) fun st1 ⟨q, σ1, G, hax, hne, hq, a12, hsum⟩ _ ↦ ?_
  have hT1 : 1 ≤ c.X.T := by obtain ⟨_, _, _, _, _, _, h⟩ := G.at_.run.disp.pub.topo; exact h
  -- To the loops over the slots.
  have toLoop : Eventually (step1 Host.exe) (fun st2 ↦ SlotsE st2.data.dmem q c.X.T ∧ SlGot k c P d rounds wt ob sb q lines σ1 590 st2 ∧ reg st2.data .r12 = q ∧
      FWs c st2.data.dmem [(208, BitVec.ofNat 64 c.X.T), (272, q)]) st1 := by
    have H1 := G.at_
    have start : ∀ {T : To} {st2 : MachineState}, AtL k c lines ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) c.sp c.pf c.h.proof σ1 T.stop.ix st2 →
        Went k c lines ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) c.sp c.pf c.h.proof σ1 (VEnv st1.data c.dc [] [] (vals [q]) (Host.addrOf (k + 522)).toBitVec) T st1 st2 → T.fr = [(208, 216), (272, 280)] → T.hp = [] → (.r13, .reg .r13) ∈ T.regs →
        (.r14, .reg .r14) ∈ T.regs → (.r12, .var 0) ∈ T.regs → T.words = [(0, 208, .reg .r14), (0, 272, .var 0)] → SlGot k c P d rounds wt ob sb q lines σ1 T.stop.ix st2 ∧ reg st2.data .r12 = q ∧ FWs c st2.data.dmem [(208, BitVec.ofNat 64 c.X.T), (272, q)] :=
      fun {T st2} H' W e1 e2 e3 e4 e5 e6 ↦ ⟨⟨H', G.words.keep W.lst (offW_of (by rw [e1]; rfl)), G.data.same ((W.blocks he H1.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 e2).sub fun _ h ↦ List.mem_cons_of_mem _ h), G.align, W.sam G.r13 e3, W.sam G.r14 e4⟩, W.reg e5 rfl,
        W.fws [(208, .reg .r14, BitVec.ofNat 64 c.X.T), (272, .var 0, q)] (by rw [e6]; simp) ⟨G.r14, rfl, trivial⟩⟩
    have fin : ∀ {j : Nat} {st2 st3 : MachineState}, SlGot k c P d rounds wt ob sb q lines σ1 j st2 ∧ reg st2.data .r12 = q ∧ FWs c st2.data.dmem [(208, BitVec.ofNat 64 c.X.T), (272, q)] → SlAt k c lines (blG c P rounds wt ob sb) c.sp c.pf c.h.proof σ1 q st2 590 c.X.T st3 →
        SlotsE st3.data.dmem q c.X.T ∧ SlGot k c P d rounds wt ob sb q lines σ1 590 st3 ∧ reg st3.data .r12 = q ∧ FWs c st3.data.dmem [(208, BitVec.ofNat 64 c.X.T), (272, q)] := fun {j st2 st3} ⟨G', b12, f'⟩ E ↦
      ⟨E.empty, ⟨E.at_, E.ke.fw G'.words, G'.data.same (E.ke.blk he G'.at_.run (fun _ h ↦ List.mem_cons_of_mem _ h) fun b hb p hp ↦ ⟨id, G'.at_.run.head_off he hb hp⟩), G'.align, (E.ke.regs .r13 (by simp)).trans G'.r13, (E.ke.regs .r14 (by simp)).trans G'.r14⟩,
        (E.ke.regs .r12 (by simp)).trans b12, E.ke.fw f'⟩
    have e4 : sl4.eval (VEnv st1.data c.dc [] [] (vals [q]) (Host.addrOf (k + 522)).toBitVec) = BitVec.ofNat 64 (c.X.T % 4) := by
      show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg st1.data .r14)) (BitVec.ofNat 64 3) = _
      rw [G.r14, Round.mod4_apply]
    have eS : ∀ b, (SBool.not slF).eval (VEnv st1.data c.dc [] [] (vals [q]) (Host.addrOf (k + 522)).toBitVec) = b → (!decide (c.X.T < 4)) = b := fun b h ↦ by
      have h : (!decide (reg st1.data .r15 + reg st1.data .rbx - BitVec.ofNat 64 1 < BitVec.ofNat 64 3)) = b := h
      rw [← hsum, show BitVec.ofNat 64 c.X.T - BitVec.ofNat 64 1 = BitVec.ofNat 64 (c.X.T - 1) by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega] at h
      rw [← h]
      exact congrArg _ (decide_eq_decide.mpr (by rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega))
    refine H1.go hp he [] [] (vals [q]) (Host.addrOf (k + 522)).toBitVec (known := [(.r12, .lit 128)]) okslB trivial trivial (ap_ro (by simp)) ⟨a12, trivial⟩ ⟨hq, trivial⟩ trivial trivial ⟨?_, trivial⟩ ⟨rfl, rfl, trivial, trivial, trivial⟩
      ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩ ⟨fun st2 W _ ↦ ?_, fun st2 W _ ↦ ?_, fun st2 W _ ↦ ?_, fun st2 W _ ↦ ?_, trivial⟩
    · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st1.data .r14) (reg st1.data .r14)) (BitVec.ofNat 64 0) ≠ true
      rw [G.r14, and_self_ap, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
      simp; omega
    · have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st1.data .rax) (reg st1.data .rax)) (BitVec.ofNat 64 0)) = true := W.conds (slR, true) (List.mem_singleton_self _)
      rw [Round.eax0, hax] at hc
      exact absurd hc (by decide)
    · have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 q q) (BitVec.ofNat 64 0) = true := W.conds (slQ, true) (List.mem_singleton_self _)
      rw [and_self_ap] at hc
      exact absurd (by simpa [CmpOp.apply, low] using hc) hne
    · have H2 := W.at he H1 (ours0 rfl) (.inl rfl) rfl
      have g := start (T := toSlB) H2 W rfl rfl (by simp [toSlB, same]) (by simp [toSlB, same]) (by simp [toSlB]) rfl
      have h4 := eS true (W.conds (.not slF, true) (by simp [toSlB]))
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h4
      refine (slots_four hp he hT (c.X.T / 4 - 1) 0 (by omega) st2 ⟨H2, Ke.start he H2 _ (List.mem_singleton_self _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩ (W.reg (v := .lit 0) (by simp [toSlB]) rfl) (W.reg (v := .bin .add .W64 (.var 0) (.lit 384)) (by simp [toSlB]) rfl)
        (W.reg (v := .bin .and .W64 (.lit 144115188075855868) (.reg .r14)) (by simp [toSlB]) ?_) (W.reg (v := sl4) (by simp [toSlB]) e4) g.2.1).mono fun st3 h ↦ fin g h
      show BitVec.ofNat 64 144115188075855868 &&& reg st1.data .r14 = _
      have h54 : BitVec.ofNat 64 c.X.T = BitVec.ofNat 64 c.X.T &&& BitVec.ofNat 64 (2 ^ 54 - 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (BitVec.ofNat 64 (2 ^ 54 - 1)).toNat = 2 ^ 54 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
      rw [G.r14, BitVec.and_comm, h54, BitVec.and_assoc, show BitVec.ofNat 64 (2 ^ 54 - 1) &&& BitVec.ofNat 64 144115188075855868 = BitVec.ofNat 64 18014398509481980 by decide, Round.and_mask2 (by omega)]
    · have H2 := W.at he H1 (ours0 rfl) (.inl rfl) rfl
      have g := start (T := toSlB') H2 W rfl rfl (by simp [toSlB', same]) (by simp [toSlB', same]) (by simp [toSlB']) rfl
      have h4 := eS false (W.conds (.not slF, false) (by simp [toSlB']))
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h4
      refine (slots_last hp he (a := 0) (m := c.X.T) (by omega) h4 (c.X.T - 1) 0 (by omega) st2 ⟨H2, Ke.start he H2 _ (List.mem_singleton_self _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩ (W.reg (v := .var 0) (by simp [toSlB']) (BitVec.add_zero _).symm) (W.reg (v := .lit 0) (by simp [toSlB']) rfl)
        (W.reg (v := .bin .shl .W32 sl4 (.lit 7)) (by simp [toSlB']) ?_)).mono fun st3 h ↦ fin g h
      show BinOp.apply .shl .W32 (sl4.eval _) (BitVec.ofNat 64 7) = _
      rw [e4, Nat.mod_eq_of_lt h4, shl32_7 h4]
  refine toLoop.bind fun st2 ⟨E, G2, b12, f2⟩ ↦ ?_
  have H2 := G2.at_
  refine H2.go hp he [] [] (vals [BitVec.ofNat 64 c.X.T]) (Host.addrOf (k + 603)).toBitVec (known := []) okslE trivial trivial (ap_ro (by simp)) trivial ⟨f2.get 0 rfl, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩
    ⟨fun st3 W3 _ ↦ ?_, trivial⟩
  have H3 := W3.call he H2 (ours0 rfl) (l := "__tls_get_addr@PLT") (j := 603) rfl rfl
  have f3 : FWs c st3.data.dmem (Wsl c c.X.T q ++ (Wjob c c.X.T ob sb ++ W471 c P rounds wt ob)) :=
    ((W3.fws [(49872, .var 0, BitVec.ofNat 64 c.X.T), (49880, .reg .r12, q), (49888, .reg .r14, BitVec.ofNat 64 c.X.T), (11472, .reg .r12, q), (11480, .lit 1, 1#64), (11488, .reg .r14, BitVec.ofNat 64 c.X.T), (4944, .ptr 0 11472, c.l + 11472#64),
      (4952, .ptr 0 3816, c.l + 3816#64)] (by simp [toSlE]) ⟨rfl, b12, G2.r14, b12, rfl, G2.r14, rfl, rfl, trivial⟩).append (W3.fwKeep f2)).append (W3.fwKeep G2.words)
  have B3 := W3.blocks he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  refine H3.run.tls htls hplt hSi he H3.rsp H3.df H3.pc (W3.reg (v := .label inTaskTlsIndexLabel) (by simp [toSlE]) rfl) fun st4 σ4 h1 h2 h3 h4 h5 ↦ ?_
  have K4 : Kp c σ1 [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ4 st3 st4 := ⟨h2, h3.sub fun q hq ↦ hq.1⟩
  have B4 := K4.bl he H3.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have B := B3.trans B4
  have hsl : SlotsE st4.data.dmem q c.X.T := fun w hw ↦ B.word (m := 128 * c.X.T) (List.mem_cons_self ..) (by omega) (E w hw)
  exact .done _ (.inl ⟨q, σ4, H3.back he h1 h2 K4.lst (fun q hq ↦ hq.elim False.elim False.elim) h4, K4.fw f3, G2.data.same (B.sub fun _ h ↦ List.mem_cons_of_mem _ h), G.align, hsl, h5, (h2 .r12 rfl).trans (W3.sam b12 (by simp [toSlE, same])),
    (h2 .r13 rfl).trans (W3.sam G2.r13 (by simp [toSlE, same])), (h2 .r14 rfl).trans (W3.sam G2.r14 (by simp [toSlE, same]))⟩)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.slots_run
