module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.SlotsRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotHead
import ProverAsm.Heavy

/-!
# The first table's dispatch in `prove_layer`, from the numbers of the tasks to the test of `IN_TASK` (x86-64)

- `CapHeld`: the closure's environment, which the code writes before it allocates the slots; `.eff`: across a stretch of the run;
- `PtHeld.slots`: from `5011` or `5016` over the allocation of a slot for each thread and the loops that empty them to `5188`, or to the refusal of `posix_memalign`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (WRow)
open ProverAsm.Contract.Prove.Cut (allocOf)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round hiding toSA toSB toSC toSD toSE toSF toSG toSH

set_option Elab.async false

@[expose] public section

/-- **The closure's environment** in the frame. -/
structure CapHeld [Host] (a : LayerArgs) (m0 m : MachineData) : Prop where
  counts : FW m0 m 96 (firstTasks a) ∧ FW m0 m 160 (firstGroups a)
  tasks : FW m0 m 680 (firstTasks a) ∧ FW m0 m 1736 (firstGroups a)
  dstP : FW m0 m 1504 (half a false).1.toNat
  caps : FW m0 m 1312 (lf m0 680).toNat ∧ FW m0 m 1320 (lf m0 1792).toNat ∧ FW m0 m 1328 (lf m0 1120).toNat ∧ FW m0 m 1336 (lf m0 1528).toNat ∧ FW m0 m 1344 a.pads.1.toNat ∧ FW m0 m 1352 9600 ∧
    FW m0 m 1360 (lf m0 1136).toNat ∧ FW m0 m 1368 (lf m0 1248).toNat ∧ FW m0 m 1376 (lf m0 1736).toNat ∧ FW m0 m 1384 (lf m0 1504).toNat
  outer : FW m0 m 3008 (lf m0 1712).toNat ∧ FW m0 m 3024 (lf m0 1312).toNat ∧ FW m0 m 1712 (lf m0 1856).toNat ∧ FW m0 m 1720 (lf m0 1120).toNat

/-- The frame's ranges of `CapHeld`. -/
abbrev caR : List (Nat × Nat) := [(96, 104), (160, 168), (680, 688), (1736, 1744), (1504, 1512), (1312, 1392), (3008, 3016), (3024, 3032), (1712, 1728)]

end

public section

theorem CapHeld.eff [Host] {a : LayerArgs} {m0 m m' : MachineData} {rt : Runtime} {S : Nat} {K : List Region} {W : List (Nat × Nat)} (H : CapHeld a m0 m) (E : Eff (a.call rt S m0) K W m.dmem m'.dmem)
    (hW : offR caR W = true) : CapHeld a m0 m' := by
  have t : ∀ {o v : Nat}, inR caR o 8 = true → FW m0 m o v → FW m0 m' o v := fun h1 h2 ↦ fwSame (E.fr hW) h1 h2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := H.caps
  obtain ⟨o1, o2, o3, o4⟩ := H.outer
  exact ⟨⟨t (by decide) H.counts.1, t (by decide) H.counts.2⟩, ⟨t (by decide) H.tasks.1, t (by decide) H.tasks.2⟩, t (by decide) H.dstP,
    ⟨t (by decide) c1, t (by decide) c2, t (by decide) c3, t (by decide) c4, t (by decide) c5, t (by decide) c6, t (by decide) c7, t (by decide) c8, t (by decide) c9, t (by decide) c10⟩,
    t (by decide) o1, t (by decide) o2, t (by decide) o3, t (by decide) o4⟩

variable [Host] {k : Nat} {rt : Runtime} {S Sl : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}
  {st s0 : MachineState} {M : MachineState → Prop} {B V C w eb : BitVec 64} {padsW : Array WRow}

/-- **`posix_memalign` refused** (`5088`): the code goes to the handler of a failed allocation. -/
theorem slots_refused' {bl : List Region} (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {c r : MachineState} (A : AtL k (a.call rt S m0) lines bl sp pf pv σ 5088 r) (hax : (reg r.data .rax).setWidth 32 ≠ 0)
    (hbx : reg r.data .rbx = 128#64) (hT : reg r.data .r14 + reg r.data .r15 = BitVec.ofNat 64 a.X.T) (hT0 : 0 < a.X.T ∧ a.X.T < 2 ^ 64) (hc : CallsAt s0 "posix_memalign" r.pc c) (hcr : Reaches c r) (hrsp : rspOf r.data = rspOf c.data + 8#64) (why : Host.refuses) :
    Goes k s0 M r := fun h0 ↦ by
  refine A.toBase.walkS hp he A.pc 5077 (fx := []) (w := []) (r := []) qdRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hTm s1 W p1 L1 ↦ ?_
  have fin : Went k (a.call rt S m0) lines bl sp pf pv σ (sE r.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 5077)).toBitVec) T r s1 → (T = toLD1 ∨ T = toLD2) →
      Eventually (step1 Host.exe) (fun st' ↦ Reaches s0 st' ∧ (M st' ∨ Refused k s0 st')) s1 := by
    intro W hTm
    have hst : s1.pc = Kraken.label! hErrL := by rcases hTm with rfl | rfl <;> exact W.stop.1
    have hx : reg s1.data .rdi = 128#64 := by rcases hTm with rfl | rfl <;> exact (W.regs (.rdi, .reg .rbx) (List.mem_singleton_self _)).trans hbx
    refine .done _ ⟨h0.trans W.reach, .inr (.inl (.lib (mem_libs call_5087 (f := "posix_memalign") (fails := fun v ↦ v.setWidth 32 ≠ 0) rfl) (.inl ⟨hst, ?_, why⟩) ?_))⟩
    · rw [hx]; decide
    · exact ⟨c, r, (A.pc ▸ hc : CallsAt s0 "posix_memalign" (Host.addrOf (k + (5087 + 1))) c), hcr, A.pc, hrsp, hax, trivial, W.reach⟩
  have hra : (Round.raC, false) ∈ T.conds → False := fun h ↦ by
    have : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg r.data .rax) (reg r.data .rax)) (BitVec.ofNat 64 0)) = false := W.conds _ h
    rw [eax0, Bool.not_eq_false', decide_eq_true_eq] at this
    exact hax this
  simp only [toLD, List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with e | e | rfl | rfl | rfl
  · exact fin W (.inl e)
  · exact fin W (.inr e)
  · have hc : decide ((reg r.data .r14 + reg r.data .r15) &&& (reg r.data .r14 + reg r.data .r15) = BitVec.ofNat 64 0) = true := W.conds (.cmp .eq .W64 (.bin .and .W64 thR thR) (.lit 0), true) (by simp)
    rw [hT, BitVec.and_self, decNat hT0.2 (by decide), decide_eq_true_eq] at hc
    omega
  · exact (hra (by simp)).elim
  · exact (hra (by simp)).elim

/-- **The slots of the first table's dispatch** (`5011` or `5016` to `5188`). -/
theorem PtHeld.slots (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (packLog a.steps) d) (hs : a.pads.2 = 9600) (hT : 640 * a.X.T < 2 ^ 63) (b : Bool)
    (A : AtL k (a.call rt S m0) lines (ptBl a P B V C w eb) sp pf pv σ (if b then 5016 else 5011) st) (H : PtHeld a d m0 P B V C x w eb padsW st.data) (rdi : reg st.data .rdi = BitVec.ofNat 64 (firstTasks a))
    (rax : reg st.data .rax = BitVec.ofNat 64 (firstGroups a)) (rcx : reg st.data .rcx = BitVec.ofNat 64 (firstL a).live) (r15 : reg st.data .r15 = lf m0 1248)
    (cont : ∀ st' σ' sl, st'.pc = Host.addrOf (k + 5188) → Base (a.call rt S m0) lines ((sl, 640 * a.X.T) :: ptBl a P B V C w eb) sp pf pv σ' 16 st'.data → PtHeld a d m0 P B V C x w eb padsW st'.data → CapHeld a m0 st'.data →
      (∀ w < a.X.T, WordAt st'.data.dmem (sl + BitVec.ofNat 64 (640 * w)) 8 18446744073709551615) → (FW m0 st'.data 11456 sl.toNat ∧ FW m0 st'.data 11464 1 ∧ FW m0 st'.data 11472 a.X.T) →
      (FW m0 st'.data 1008 (lf m0 11456).toNat ∧ FW m0 st'.data 1016 (lf m0 3008).toNat) →
      (reg st'.data .r9 = BitVec.ofNat 64 a.X.T ∧ reg st'.data .rdi = sl ∧ reg st'.data .r8 = BitVec.ofNat 64 (640 * a.X.T) ∧ reg st'.data .r12 = BitVec.ofNat 64 a.X.T ∧ reg st'.data .r13 = 2#64 ∧ reg st'.data .r15 = a.X.it) → Goes k s0 M st') :
    Goes k s0 M st := by
  obtain ⟨pe, ef, w1, w2, w3, hsum, hT1⟩ := A.run.disp.pub.topo
  have hsum : a.X.T = pe + ef := hsum
  have hT1 : 1 ≤ a.X.T := hT1
  have hk : ∀ b ∈ ptK a P B V C w eb, KeptB (a.call rt S m0) (ptBl a P B V C w eb) b := fun b h ↦ (List.mem_cons.mp h).elim (fun e ↦ e ▸ pads_kept (c := a.call rt S m0)) fun h ↦ .inl h
  have kE : ∀ {bl : List Region}, (∀ b ∈ ptBl a P B V C w eb, b ∈ bl) → ∀ b ∈ ptK a P B V C w eb, KeptB (a.call rt S m0) bl b := fun h b hb ↦ (hk b hb).imp_left (h b)
  refine A.toBase.walkG hp he A.pc 5088 (fx := [.got "posix_memalign"]) (w := []) (r := [(addrOf topologyLabel, 20)]) (qcRun' b) rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil)
    (fun b hb ↦ List.mem_singleton.mp hb ▸ A.run.topoReg he A.rsp A.df) .nil (fun _ h ↦ absurd h List.not_mem_nil) trivial ⟨?_, trivial⟩ trivial trivial trivial fun T hTm s1 W p1 L1 ↦ ?_
  · show addrOf topologyLabel = Env.base _ 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := addrOf topologyLabel) (n := 20) rfl]
    exact (BitVec.add_zero _).symm
  set env := sE st.data (a.call rt S m0) [.got "posix_memalign"] [] [(addrOf topologyLabel, 20)] (Host.addrOf (k + 5088)).toBitVec with hEnv
  have hb2 : env.base 2 = addrOf topologyLabel := Env.base_eq (n := 20) rfl
  have l0 : (Sym.load 2 0 8).eval env = BitVec.ofNat 64 pe := ProverX64V3Clmul.Trace.eval_load (r := 2) (off := 0) (by rw [hb2, show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _]; exact w1)
  have l1 : (Sym.load 2 8 8).eval env = BitVec.ofNat 64 ef := ProverX64V3Clmul.Trace.eval_load (r := 2) (off := 8) (by rw [hb2]; exact w2)
  have l2 : (Sym.load 2 16 4).eval env = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (r := 2) (off := 16) (by rw [hb2]; exact w3)
  have lT : thW.eval env = BitVec.ofNat 64 a.X.T := by
    show (Sym.load 2 0 8).eval env + (Sym.load 2 8 8).eval env = _
    rw [l0, l1, ← BitVec.ofNat_add, hsum]
  have lB : byW.eval env = BitVec.ofNat 64 (640 * a.X.T) := by
    show BinOp.apply .shl .W64 (thW.eval env) (BitVec.ofNat 64 7) + BinOp.apply .shl .W64 (thW.eval env) (BitVec.ofNat 64 7) * BitVec.ofNat 64 4 = _
    rw [lT, bytes640]
  have ff : ∀ {o v : Nat}, FW m0 st.data o v → (fL o).eval env = BitVec.ofNat 64 v := fun h ↦ fe' (c := a.call rt S m0) h
  have fb : ∀ {o : Nat} {v : BitVec 64}, FW m0 st.data o v.toNat → (fL o).eval env = v := fun h ↦ fe (c := a.call rt S m0) h
  simp only [toLC, List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with rfl | rfl | rfl | rfl | rfl
  rotate_left
  · have hc : (!decide (tabW.eval env < (fL 816).eval env) && !decide (tabW.eval env = (fL 816).eval env)) = true := W.conds (tabC, true) (by simp)
    have h1 : tabW.eval env = BitVec.ofNat 64 ((firstL a).live * 2 * 4800) := by
      show reg st.data .rcx * (fL 1800).eval env * BitVec.ofNat 64 4800 = _
      rw [rcx, ff H.layout.2.2, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]
    have hl : (firstL a).live = 2 * a.witness.written := rfl
    have hwr : a.witness.written ≤ 2 ^ (packLog a.steps - 5) := N.written
    have h5 := N.low
    have hr : nRows a = 4 * 2 ^ (packLog a.steps - 5) := by
      unfold nRows
      rw [show packLog a.steps - 3 = packLog a.steps - 5 + 2 by omega, Nat.pow_add, Nat.mul_comm]
    have hle : 2 ^ (packLog a.steps - 5) ≤ 2 ^ 46 := Nat.pow_le_pow_right (by decide) (by have := N.high; omega)
    rw [h1, ff H.core.held.sizes.table.2, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_false_iff_not, BitVec.lt_def, ← BitVec.toNat_inj, nat64 (by omega), nat64 (by omega)] at hc
    omega
  · have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((Sym.load 2 16 4).eval env) ((Sym.load 2 16 4).eval env)) (BitVec.ofNat 64 0)) = true := W.conds (tpC, true) (by simp)
    rw [l2] at hc
    exact absurd hc (by decide)
  · have hc : (decide (thW.eval env < BitVec.ofNat 64 14411518807585587) || decide (thW.eval env = BitVec.ofNat 64 14411518807585587)) = false := W.conds (fewC, false) (by simp)
    rw [lT, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, BitVec.lt_def, ← BitVec.toNat_inj, nat64 (by omega), nat64 (by omega)] at hc
    omega
  · have hc : decide (byW.eval env &&& byW.eval env = BitVec.ofNat 64 0) = true := W.conds (nsC, true) (by simp)
    rw [lB, BitVec.and_self, decide_eq_true_eq, ← BitVec.toNat_inj, nat64 (by omega), nat64 (by omega)] at hc
    omega
  -- The environment.
  have E1 : Eff (a.call rt S m0) (ptK a P B V C w eb) ((0, 16) :: qcF) st.data.dmem s1.data.dmem := walk_eff he A.run L1 (kE fun _ h ↦ h) fun _ h ↦ absurd h List.not_mem_nil
  have H1 := H.eff hs E1 (by decide)
  have hpz : ∀ {o : Nat}, (Sym.ptr 0 (.ofNat (o + 16))).eval env = lf m0 o := fun {o} ↦ (ev_ptr0 (c := a.call rt S m0) (o + 16)).trans (lf_eq (a.call rt S m0) o).symm
  have wp : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, v.eval env = y → (0, o + 16, v) ∈ (toLC.head (by simp [toLC])).words → FW m0 s1.data o y.toNat := fun he' hv ↦ fw_of (c := a.call rt S m0) (W.fw hv he')
  have wn : ∀ {o : Nat} {v : Sym} {y : Nat}, v.eval env = BitVec.ofNat 64 y → y < 2 ^ 64 → (0, o + 16, v) ∈ (toLC.head (by simp [toLC])).words → FW m0 s1.data o y := fun {o v y} he' hy hv ↦ by
    have := wp he' hv
    rwa [nat64 hy] at this
  have hlv : (firstL a).live < 2 ^ 64 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 H.layout.2.1
  have hmm : (firstL a).m < 2 ^ 64 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 H.layout.1
  have hg2 : 2 ≤ min (firstL a).m 4 := by
    have : 2 ≤ (firstL a).m := by show 2 ≤ 2 * 2 ^ (packLog a.steps - 5); have := Nat.two_pow_pos (packLog a.steps - 5); omega
    omega
  have hg4 : min (firstL a).m 4 ≤ 4 := Nat.min_le_right _ _
  have hlv1 : (firstL a).live ≤ 2 ^ 47 := by
    have h1 : a.witness.written ≤ 2 ^ (packLog a.steps - 5) := N.written
    have hle : 2 ^ (packLog a.steps - 5) ≤ 2 ^ 46 := Nat.pow_le_pow_right (by decide) (by have := N.high; omega)
    show 2 * a.witness.written ≤ _
    omega
  have ht64 : firstTasks a < 2 ^ 64 := (Nat.div_le_self ..).trans_lt (by omega)
  have hg64 : firstGroups a < 2 ^ 64 := (Nat.div_le_self ..).trans_lt hmm
  have K1 : CapHeld a m0 s1.data := ⟨⟨wn (v := .reg .rdi) rdi ht64 (by simp [toLC]), wn (v := .reg .rax) rax hg64 (by simp [toLC])⟩, ⟨wn (v := .reg .rdi) rdi ht64 (by simp [toLC]), wn (v := .reg .rax) rax hg64 (by simp [toLC])⟩, wp (fb H.core.held.sizes.table.1) (by simp [toLC]),
    ⟨wp (hpz (o := 680)) (by simp [toLC]), wp (hpz (o := 1792)) (by simp [toLC]), wp (hpz (o := 1120)) (by simp [toLC]), wp (hpz (o := 1528)) (by simp [toLC]), wp (fb H.core.held.sizes.pads.1) (by simp [toLC]),
      wn (ff H.core.held.sizes.pads.2) (by decide) (by simp [toLC]), wp (hpz (o := 1136)) (by simp [toLC]), wp (v := .reg .r15) r15 (by simp [toLC]), wp (hpz (o := 1736)) (by simp [toLC]), wp (hpz (o := 1504)) (by simp [toLC])⟩,
    wp (hpz (o := 1712)) (by simp [toLC]), wp (hpz (o := 1312)) (by simp [toLC]), wp (hpz (o := 1856)) (by simp [toLC]), wp (hpz (o := 1120)) (by simp [toLC])⟩
  -- The allocation.
  have A1 : AtCall k (a.call rt S m0) lines (ptBl a P B V C w eb) sp pf pv σ "posix_memalign" 5088 s1 := ⟨p1, W.stop.1, W.stop.2⟩
  have hdi : reg s1.data .rdi = (a.call rt S m0).l + BitVec.ofNat 64 11472 := (W.regs (.rdi, .ptr 0 11472) (by simp)).trans (ev_ptr0 (c := a.call rt S m0) 11472)
  have hsi : reg s1.data .rsi = 128#64 := W.regs (.rsi, .lit 128) (by simp)
  have hdx : reg s1.data .rdx = BitVec.ofNat 64 (640 * a.X.T) := (W.regs (.rdx, byW) (by simp)).trans lB
  refine Goes.cpsR (P := fun st' ↦ ∃ σ', st'.pc = retOf s1.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg s1.data r) ∧
      LSt (a.call rt S m0).dc 16 (Keep (a.call rt S m0) σ s1.data.dmem) [(0, 16), (11472, 11472 + 8)] s1.data σ' st'.data ∧
      (((reg st'.data .rax).setWidth 32 ≠ 0 ∧ LRun (a.call rt S m0) lines (ptBl a P B V C w eb) sp pf pv σ' st'.data ∧ Host.refuses) ∨
        ((reg st'.data .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64, WordAt st'.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 11472) 8 q.toNat ∧ q.toNat % (reg s1.data .rsi).toNat = 0 ∧
          Got (a.call rt S m0) lines (ptBl a P B V C w eb) sp pf pv σ s1.data.dmem q (640 * a.X.T) σ' st'.data)))
    (fun R cont ↦ A1.run.memalign L.memalign L.fits he A1.rsp A1.df A1.pc (o := 11472) (n := 640 * a.X.T) hdi (by decide) (by decide) ⟨7, by decide, by rw [hsi]; rfl⟩ (by rw [hdx, nat64 (by omega)]) (by omega)
      fun st' σ' a1 a2 a3 a4 ↦ cont st' ⟨σ', a1, a2, a3, a4⟩) ?_
  rintro s2 ⟨σ2, h1, h2, L2, h4⟩ hre hr0
  have L2' := L2.sub (X' := KeepBut (a.call rt S m0) σ s1.data.dmem (fun _ ↦ False) fun _ ↦ False) fun q hq ↦ hq.1
  have bx2 : reg s2.data .rbx = 128#64 := (h2 .rbx rfl).trans (W.regs (.rbx, .lit 128) (by simp))
  have r14 : reg s2.data .r14 = BitVec.ofNat 64 pe := (h2 .r14 rfl).trans ((W.regs (.r14, .load 2 0 8) (by simp)).trans l0)
  have r15' : reg s2.data .r15 = BitVec.ofNat 64 ef := (h2 .r15 rfl).trans ((W.regs (.r15, .load 2 8 8) (by simp)).trans l1)
  have r12 : reg s2.data .r12 = BitVec.ofNat 64 (640 * a.X.T) := (h2 .r12 rfl).trans ((W.regs (.r12, byW) (by simp)).trans lB)
  have r13 : reg s2.data .r13 = 2#64 := (h2 .r13 rfl).trans ((W.regs (.r13, fL 1800) (by simp)).trans (ff H.layout.2.2))
  have sm : reg s2.data .r14 + reg s2.data .r15 = BitVec.ofNat 64 a.X.T := by rw [r14, r15', ← BitVec.ofNat_add, hsum]
  have back : ∀ {bl : List Region}, LRun (a.call rt S m0) lines bl sp pf pv σ2 s2.data → AtL k (a.call rt S m0) lines bl sp pf pv σ2 5088 s2 := fun R ↦ A1.back he h1 h2 L2' (fun q hq ↦ (hq.elim id id).elim) R
  rcases h4 with ⟨hax, R, why⟩ | ⟨hax, q, hq, -, hne, R, -⟩
  · refine slots_refused' hp he (back R) hax bx2 sm ⟨hT1, by omega⟩ (c := s1) ⟨hr0, A1.pc, h1.symm⟩ hre ?_ why
    rw [L2.rsp, A1.rsp, BitVec.add_assoc]; rfl
  have A2 := back R
  have E2 : Eff (a.call rt S m0) (ptK a P B V C w eb) [(0, 16), (11472, 11480)] s1.data.dmem s2.data.dmem := L2.eff fun b hb q hq ↦ ((kE fun _ h ↦ h) b hb).keep he A1.run hq
  have H2 := H1.eff hs E2 (by decide)
  have K2 := K1.eff E2 (by decide)
  have q2 : (fL 11456).eval (sE s2.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 5077)).toBitVec) = q := fl_eval64 (c := a.call rt S m0) (by show WordAt _ _ _ _; rw [lf_eq (a.call rt S m0) 11456]; exact hq)
  -- After the loops.
  have fin : ∀ {s5 : MachineState}, s5.pc = Host.addrOf (k + 5176) → SlJ (a.call rt S m0) lines (ptBl a P B V C w eb) sp pf pv σ2 q (ptK a P B V C w eb) s2.data.dmem 2#64 a.X.T s5.data → Goes k s0 M s5 := fun {s5} hpc5 J ↦ by
    have A5 : AtL k (a.call rt S m0) lines ((q, 640 * a.X.T) :: ptBl a P B V C w eb) sp pf pv σ2 5176 s5 := ⟨J.pt, hpc5⟩
    have H5 := H2.eff hs J.eff (by decide)
    have K5 := K2.eff J.eff (by decide)
    refine walk0 hp he A5 0 (fx := []) qhRun (by decide) fun T hTm s6 W6 b6 E6 ↦ ?_
    obtain rfl := List.mem_singleton.mp hTm
    have E6' : Eff (a.call rt S m0) ((q, 640 * a.X.T) :: ptK a P B V C w eb) ((0, 16) :: toLH.fr) s5.data.dmem s6.data.dmem :=
      E6 _ fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ .inl (List.mem_cons_self ..)) (kE (fun _ h ↦ List.mem_cons_of_mem _ h) b)
    have E6'' : Eff (a.call rt S m0) (ptK a P B V C w eb) ((0, 16) :: toLH.fr) s5.data.dmem s6.data.dmem := E6'.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)
    have kr : ∀ r ∈ lqR, reg s6.data r = reg s5.data r := fun r hr ↦ W6.regs (r, .reg r) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    have wq : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toLH.words → v.eval (oE s5.data (a.call rt S m0) [] [] [] (k + 0)) = y → FW m0 s6.data o y.toNat := fun hv he' ↦ fw_of (c := a.call rt S m0) (W6.fw hv he')
    have hpq : ∀ {o : Nat}, (Sym.ptr 0 (.ofNat (o + 16))).eval (oE s5.data (a.call rt S m0) [] [] [] (k + 0)) = lf m0 o := fun {o} ↦ (ev_ptr0 (c := a.call rt S m0) (o + 16)).trans (lf_eq (a.call rt S m0) o).symm
    refine cont s6 σ2 q W6.stop b6 (H5.eff hs E6'' (by decide)) (K5.eff E6'' (by decide)) (fun w hw ↦ E6'.word (b := (q, 640 * a.X.T)) (List.mem_cons_self ..) (show 640 * w + 8 ≤ 640 * a.X.T by omega) (J.empty w hw))
      ⟨wq (v := .reg .rdi) (by simp [toLH]) J.rdi, wq (v := .lit 1) (by simp [toLH]) rfl, ?_⟩ ⟨wq (v := .ptr 0 11472) (by simp [toLH]) (hpq (o := 11456)), wq (v := .ptr 0 3024) (by simp [toLH]) (hpq (o := 3008))⟩
      ⟨(kr _ (by simp)).trans J.r9, (kr _ (by simp)).trans J.rdi, (kr _ (by simp)).trans J.r8, (kr _ (by simp)).trans J.r12, (kr _ (by simp)).trans J.r13,
        (W6.regs (.r15, fL 24) (by simp [toLH])).trans (fe (c := a.call rt S m0) H5.core.held.sk.words1.inTask)⟩
    have := wq (o := 11472) (v := .reg .r12) (by simp [toLH]) J.r12
    rwa [show (a.call rt S m0).X.T = a.X.T from rfl, nat64 (by omega)] at this
  have rest : ∀ {s5 : MachineState}, s5.pc = Host.addrOf (k + 5163) → 0 < a.X.T % 4 → SlJ (a.call rt S m0) lines (ptBl a P B V C w eb) sp pf pv σ2 q (ptK a P B V C w eb) s2.data.dmem 2#64 (4 * (a.X.T / 4)) s5.data →
      reg s5.data .rcx = BitVec.ofNat 64 (4 * (a.X.T / 4)) → reg s5.data .rax = BitVec.ofNat 64 (a.X.T % 4) → Goes k s0 M s5 := fun hpc5 h0 J cx ax ↦ (Goes.of (J.rest hp he hk h0 hpc5 cx ax)).bind fun _ ⟨g1, g2⟩ ↦ fin g1 g2
  refine A2.toBase.walkG hp he A2.pc 5077 (fx := []) (w := []) (r := []) qdRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hTm s4 W4 p4 L4 ↦ ?_
  have E4 : T.fr = [] → Eff (a.call rt S m0) (ptK a P B V C w eb) [(0, 16)] s2.data.dmem s4.data.dmem := fun h ↦ by
    have := walk_eff he A2.run L4 (kE fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ absurd h List.not_mem_nil
    rwa [h] at this
  have I4 : ∀ {u : Nat} {cs : List (SBool × Bool)} {rs : List (Reg64 × Sym)}, T = { stop := .at u, conds := cs, regs := rs ++ sdR' } →
      SlJ (a.call rt S m0) lines (ptBl a P B V C w eb) sp pf pv σ2 q (ptK a P B V C w eb) s2.data.dmem 2#64 0 s4.data := by
    rintro u cs rs rfl
    have g : ∀ p ∈ sdR', reg s4.data p.1 = p.2.eval _ := fun p hp ↦ W4.regs p (List.mem_append_right _ hp)
    exact ⟨p4, E4 rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), (g (.rdi, fL 11456) (by simp [sdR'])).trans q2, (g (.r8, .reg .r12) (by simp [sdR'])).trans r12, (g (.r9, thR) (by simp [sdR'])).trans sm,
      (g (.r12, thR) (by simp [sdR'])).trans sm, (g (.r13, .reg .r13) (by simp [sdR'])).trans r13⟩
  have e4 : t4.eval (sE s2.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 5077)).toBitVec) = BitVec.ofNat 64 (a.X.T % 4) := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg s2.data .r14 + reg s2.data .r15)) (BitVec.ofNat 64 3) = _
    rw [sm, mod4_apply]
  have eS : smT.eval (sE s2.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 5077)).toBitVec) = decide (a.X.T < 4) := by
    show decide (reg s2.data .r15 + reg s2.data .r14 - BitVec.ofNat 64 1 < BitVec.ofNat 64 3) = _
    rw [BitVec.add_comm, sm, show BitVec.ofNat 64 a.X.T - BitVec.ofNat 64 1 = BitVec.ofNat 64 (a.X.T - 1) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
    exact decide_eq_decide.mpr (by rw [BitVec.lt_def, nat64 (by omega), nat64 (by decide)]; omega)
  simp only [toLD, List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with e | e | e | e | e
  · subst e
    have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg s2.data .rax) (reg s2.data .rax)) (BitVec.ofNat 64 0)) = true := W4.conds (Round.raC, true) (by simp [toLD1])
    rw [eax0, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact absurd hax hc
  · subst e
    have hc : decide ((fL 11456).eval _ &&& (fL 11456).eval _ = BitVec.ofNat 64 0) = true := W4.conds (tzC 11456, true) (by simp [toLD2])
    rw [q2, BitVec.and_self, decide_eq_true_eq] at hc
    exact absurd hc hne
  · subst e
    have hc : decide ((reg s2.data .r14 + reg s2.data .r15) &&& (reg s2.data .r14 + reg s2.data .r15) = BitVec.ofNat 64 0) = true := W4.conds (.cmp .eq .W64 (.bin .and .W64 thR thR) (.lit 0), true) (by simp)
    rw [sm, BitVec.and_self, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  · have J := I4 e
    subst e
    have hc : (!smT.eval _) = true := W4.conds (.not smT, true) (by simp)
    rw [eS, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    refine (Goes.of (SlJ.four hp he hk hT (a.X.T / 4 - 1) (t := 0) (by show a.X.T / 4 = _; omega) W4.stop J (W4.regs (.rcx, .lit 0) (by simp)) ?_ ?_ ((W4.regs (.rax, t4) (by simp)).trans e4))).bind fun s5 hs ↦ ?_
    · exact ((W4.regs (.rsi, fL 11456) (by simp)).trans q2).trans (BitVec.add_zero _).symm
    · refine (W4.regs (.rdx, .bin .and .W64 thR (.lit 18014398509481980)) (by simp)).trans ?_
      show (reg s2.data .r14 + reg s2.data .r15) &&& BitVec.ofNat 64 18014398509481980 = _
      rw [sm, and_mask2 (by omega)]
      rfl
    · rcases hs with ⟨g1, g2⟩ | ⟨g1, g2, g3, g4, g5⟩
      · exact fin g1 g2
      · exact rest g1 g2 g3 g4 g5
  · have J := I4 e
    subst e
    have hc : (!smT.eval _) = false := W4.conds (.not smT, false) (by simp)
    rw [eS, Bool.not_eq_false', decide_eq_true_eq] at hc
    have h0 : 4 * (a.X.T / 4) = 0 := by omega
    exact rest W4.stop (by omega) (by rw [h0]; exact J) (by rw [h0]; exact W4.regs (.rcx, .lit 0) (by simp)) ((W4.regs (.rax, t4) (by simp)).trans e4)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PtHeld.slots
