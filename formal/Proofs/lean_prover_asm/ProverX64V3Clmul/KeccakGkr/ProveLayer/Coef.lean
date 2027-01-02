module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CoefWalks
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.GroupOrder
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.CoefWalks
import ProverX64V3Clmul.KeccakGkr.RowsSums.Vals

/-!
# `prove_layer`: the product polynomial's coefficients (x86-64)

`coef_run`: from directive `970` to `1093`: the frame has, for each `c < 47`, the sum over the `32` packs `q` of `w q * G q c`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.FieldE (F192 mul F192.toE toE_mul toE_add)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The elements of a walk. -/
def elF (x y a z : E) : Nat → F192
  | 0 => lE x
  | 1 => lE y
  | 2 => lE a
  | _ => lE z

/-- Coefficient `c` after `n` packs. -/
def cfF (w : Nat → E) (G : Nat → Nat → E) (c n : Nat) : E := sumF (fun q ↦ w q * G q c) 0 n

/-- **The registers that the products only read**: the element `x`, the reduction's table. -/
structure CfFix (d : MachineData) (x : E) : Prop where
  v0 : Lanes (d.zmms.get512 .mm0) [lm x 0, lm x 1]
  v1 : Lanes (d.zmms.get512 .mm1) [lm x 2, lm x 0 ^^^ lm x 1]
  v2 : Lanes (d.zmms.get512 .mm2) [lm x 0 ^^^ lm x 2, lm x 1 ^^^ lm x 2]
  t : Lanes (d.zmms.get512 .mm12) [BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0, BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1]

end

public section

/-! ## Values -/

section
variable {f : Nat → BitVec 64} {T : Tab} {x y a z : E}

theorem gv_b {b : Nat → BitVec 64} {g : Nat} (h : 100 ≤ g ∧ g < 172) : gv f b T g = b (g - 100) := by unfold gv; rw [ite_eq_left h]

theorem gv100 : gv f (limbN (elF x y a z)) T 100 = lm x 0 := gv_b (by decide)
theorem gv101 : gv f (limbN (elF x y a z)) T 101 = lm x 1 := gv_b (by decide)
theorem gv102 : gv f (limbN (elF x y a z)) T 102 = lm x 2 := gv_b (by decide)
theorem gv103 : gv f (limbN (elF x y a z)) T 103 = lm y 0 := gv_b (by decide)
theorem gv104 : gv f (limbN (elF x y a z)) T 104 = lm y 1 := gv_b (by decide)
theorem gv105 : gv f (limbN (elF x y a z)) T 105 = lm y 2 := gv_b (by decide)
theorem gv106 : gv f (limbN (elF x y a z)) T 106 = lm a 0 := gv_b (by decide)
theorem gv107 : gv f (limbN (elF x y a z)) T 107 = lm a 1 := gv_b (by decide)
theorem gv108 : gv f (limbN (elF x y a z)) T 108 = lm a 2 := gv_b (by decide)
theorem gv109 : gv f (limbN (elF x y a z)) T 109 = lm z 0 := gv_b (by decide)
theorem gv110 : gv f (limbN (elF x y a z)) T 110 = lm z 1 := gv_b (by decide)
theorem gv111 : gv f (limbN (elF x y a z)) T 111 = lm z 2 := gv_b (by decide)

theorem ofE_toE (u : F192) : lE u.toE = u := by cases u; rfl

theorem prodE_add : prodE (elF x y a z) [2] = lE (x * y + a) := by
  unfold prodE
  rw [sumE_one, sumE_one, sumE_one, ← ofE_toE (F192.add _ _), toE_add, toE_mul]
  rfl

theorem prodE_mul : prodE (elF x y a z) [] = lE (x * y) := by
  unfold prodE
  rw [sumE_one, sumE_one, ← ofE_toE (F192.add _ _), toE_add, toE_mul]
  refine congrArg lE ?_
  show x * y + 0 = x * y
  rw [add_zero]

theorem cfF_zero (w : Nat → E) (G : Nat → Nat → E) (c : Nat) : cfF w G c 1 = w 0 * G 0 c := by
  unfold cfF
  rw [sumF_succ, sumF_zero, zero_add]

theorem cfF_succ (w : Nat → E) (G : Nat → Nat → E) (c n : Nat) : cfF w G c (n + 1) = w n * G n c + cfF w G c n := by
  unfold cfF
  rw [sumF_succ, Nat.zero_add, add_comm]

end

theorem allOf_app {α : Type} {P : α → Prop} : ∀ {l l' : List α}, AllOf P l → AllOf P l' → AllOf P (l ++ l')
  | [], _, _, h => h
  | _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, allOf_app h2 h⟩

/-- The values of the words of a product's walk. -/
macro "evl" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [List.map_cons, List.map_nil, xV, tabS, ev_bin, ev_var, ev_lit, xor_ap, env_var, gv100, gv101, gv102, gv103, gv104, gv105, gv106, gv107, gv108, gv109, gv110, gv111] $(loc)?)

section
variable [Kraken.Labels] {c : LCall} {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {f : Nat → BitVec 64} {T : Tab} {x y a z : E}

theorem CfFix.at100 (h : CfFix m' x) : AllOf (fun p ↦ Lanes (m'.zmms.get512 p.1) (p.2.map (·.eval (VEnv m c.dc rs ro (gv f (limbN (elF x y a z)) T))))) (fxS 100) :=
  ⟨by evl; exact h.v0, by evl; exact h.v1, by evl; exact h.v2, by evl; exact h.t, trivial⟩

theorem CfFix.at109 (h : CfFix m' z) : AllOf (fun p ↦ Lanes (m'.zmms.get512 p.1) (p.2.map (·.eval (VEnv m c.dc rs ro (gv f (limbN (elF x y a z)) T))))) (fxS 109) :=
  ⟨by evl; exact h.v0, by evl; exact h.v1, by evl; exact h.v2, by evl; exact h.t, trivial⟩

theorem CfFix.of100 (h : ∀ p ∈ fxS 100, Lanes (m'.zmms.get512 p.1) (p.2.map (·.eval (VEnv m c.dc rs ro (gv f (limbN (elF x y a z)) T))))) : CfFix m' x := by
  have h0 := h (.mm0, [.var 100, .var 101]) (by simp [fxS])
  have h1 := h (.mm1, [.var 102, xV 100 101]) (by simp [fxS])
  have h2 := h (.mm2, [xV 100 102, xV 101 102]) (by simp [fxS])
  have h3 := h (.mm12, tabS) (by simp [fxS])
  evl at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

theorem CfFix.of109 (h : ∀ p ∈ fxS 109, Lanes (m'.zmms.get512 p.1) (p.2.map (·.eval (VEnv m c.dc rs ro (gv f (limbN (elF x y a z)) T))))) : CfFix m' z := by
  have h0 := h (.mm0, [.var 109, .var 110]) (by simp [fxS])
  have h1 := h (.mm1, [.var 111, xV 109 110]) (by simp [fxS])
  have h2 := h (.mm2, [xV 109 111, xV 110 111]) (by simp [fxS])
  have h3 := h (.mm12, tabS) (by simp [fxS])
  evl at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

end

theorem tab_mem : ((".LCPI228_3", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]) : Label × List UInt8) ∈ proveImageAll.tables ∧ (".LCPI228_3", 16) ∈ proveImageAll.aligns := by
  decide +kernel

theorem tab_bytes : (∀ i < 8, ([0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195] : List UInt8)[i]? = some (UInt8.ofNat (ProverAsm.Field.Lanes.tab0 / 256 ^ i))) ∧
    (∀ i < 8, ([0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195] : List UInt8)[8 + i]? = some (UInt8.ofNat (ProverAsm.Field.Lanes.tab1 / 256 ^ i))) ∧
      ProverAsm.Field.Lanes.tab0 < 2 ^ 64 ∧ ProverAsm.Field.Lanes.tab1 < 2 ^ 64 := by decide +kernel

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}

/-- The reduction's table in the linked file. -/
theorem LRun.tab (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) : Reg1 c.dc d (addrOf ".LCPI228_3", 16) ∧ WordAt d.dmem (addrOf ".LCPI228_3" + BitVec.ofNat 64 0) 8 ProverAsm.Field.Lanes.tab0 ∧
    WordAt d.dmem (addrOf ".LCPI228_3" + BitVec.ofNat 64 8) 8 ProverAsm.Field.Lanes.tab1 ∧ (addrOf ".LCPI228_3").toNat % 16 = 0 := by
  have hb := (h.table he tab_mem.1).1
  have get : ∀ (i : Nat) (v : UInt8), ([0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195] : List UInt8)[i]? = some v → d.dmem.get? (addrOf ".LCPI228_3" + BitVec.ofNat 64 i) = some v := fun i v hv ↦ by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hv
    exact hb i hi
  refine ⟨h.table_reg he tab_mem.1 (by decide), wordAt_of_digits tab_bytes.2.2.1 fun i hi ↦ ?_, wordAt_of_digits tab_bytes.2.2.2 fun i hi ↦ ?_, he.link.align _ tab_mem.2⟩
  · rw [Prove.add_add_ofNat, Nat.zero_add]
    exact get i _ (tab_bytes.1 i hi)
  · rw [Prove.add_add_ofNat]
    exact get (8 + i) _ (tab_bytes.2.1 i hi)

/-- An aligned region's fact. -/
theorem al_ok {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {r n : Nat} {b : BitVec 64} (hr : rs[r]? = some (b, n)) (hb : b.toNat % 16 = 0) :
    ((alignFact (r + 1) 16).1.eval (VEnv m c.dc rs ro vs)).toNat < (alignFact (r + 1) 16).2 := by
  show (BinOp.apply .and .W64 ((VEnv m c.dc rs ro vs).base (r + 1) + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
  rw [Env.base_eq (b := b) (n := n) hr, ProverX64V3Clmul.Trace.add_ofInt_zero]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hb]
  decide

end

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {W pp : BitVec 64} {w : Nat → E} {G : Nat → Nat → E}

/-- **The factors in memory**: the packs' weights `w` at `W`, the packs' coefficients `G` at `pp`. -/
structure CfMem (c : LCall) (bl : List Region) (W pp : BitVec 64) (w : Nat → E) (G : Nat → Nat → E) (d : DataMem) : Prop where
  hw : EsF d W 32 w
  hG : ∀ q < 32, EsF d (pp + BitVec.ofNat 64 (1128 * q)) 47 (G q)

omit [Host] in
theorem CfMem.same (h : CfMem c bl W pp w G s.data.dmem) (hB : BlSame [(W, 768), (pp, 36096)] s.data.dmem st.data.dmem) : CfMem c bl W pp w G st.data.dmem :=
  ⟨h.hw.same hB (List.mem_cons_self ..) (by decide), fun q hq ↦ (h.hG q hq).agree fun j hj ↦ by
    rw [Prove.add_add_ofNat]
    exact hB _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ (inRange_of_lt _ (by show _ < 36096; omega))⟩

omit [Host] in
theorem CfMem.g (h : CfMem c bl W pp w G s.data.dmem) {q i : Nat} (hq : q < 32) (hi : i < 47) : EAt s.data.dmem (pp + BitVec.ofNat 64 (1128 * q + 24 * i)) (G q i) := by
  have := h.hG q hq i hi
  rwa [Prove.add_add_ofNat] at this

omit [Host] in
/-- The three words of an element. -/
theorem e3_ok [Kraken.Labels] {d : MachineData} {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {p : BitVec 64} {y : E} {r n : Nat} (hr : (VEnv m c.dc rs ro vs).base r = p) (h : EAt d.dmem p y)
    (h0 : vs n = lm y 0) (h1 : vs (n + 1) = lm y 1) (h2 : vs (n + 2) = lm y 2) :
    AllOf (fun w : Write ↦ WordAt d.dmem ((VEnv m c.dc rs ro vs).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (VEnv m c.dc rs ro vs)).toNat) (e3 r n) := by
  obtain ⟨a0, a1, a2⟩ := h.at3
  refine ⟨?_, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [hr, ev_var, env_var]
  · rw [h0]; exact a0
  · rw [h1]; exact a1
  · rw [h2]; exact a2

/-- **The packs from the second on.** -/
theorem cf_inner (hp : Placed Rows.layerCode k) (he : LEntry c) (Hs : AtL k c lines bl sp' pf' pv σc 1030 s) (hbW : (W, 768) ∈ bl) (hbp : (pp, 36096) ∈ bl) (M : CfMem c bl W pp w G s.data.dmem) (r14 : reg s.data .r14 = W) {j : Nat} (hj : j < 47) {z : E} :
    ∀ m i, m + 1 + i = 32 → ∀ st, AtL k c lines bl sp' pf' pv σc 1030 st → Ke c (.rdx :: cfR) [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st → reg st.data .rdi = BitVec.ofNat 64 (24 * i + 16) →
      reg st.data .r8 = pp + BitVec.ofNat 64 (1128 * i + 24 * j + 16) → CfFix st.data z → Lanes (st.data.zmms.get512 .mm3) [lm (cfF w G j i) 0, lm (cfF w G j i) 1] → reg st.data .rsi = lm (cfF w G j i) 2 →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 1087 st' ∧ Ke c (.rdx :: cfR) [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st' ∧ CfFix st'.data z ∧
        Lanes (st'.data.zmms.get512 .mm3) [lm (cfF w G j 32) 0, lm (cfF w G j 32) 1] ∧ reg st'.data .rsi = lm (cfF w G j 32) 2) st := by
  intro m
  induction m with
  | zero | succ m ih => ?_
  all_goals
    intro i hi st H K rdi r8 F lo hi2
    have Mt := M.same (K.blk he Hs.run (bl' := [(W, 768), (pp, 36096)]) (fun b h ↦ by rcases List.mem_cons.mp h with rfl | h; exact hbW; exact List.mem_singleton.mp h ▸ hbp) fun _ _ _ _ ↦ ⟨id, id⟩)
    have r14' := (K.regs .r14 (by simp [cfR])).trans r14
    have eE := Mt.hw i (by omega)
    have gE := Mt.g (q := i) (i := j) (by omega) hj
    refine H.goW hp he [(W + BitVec.ofNat 64 (24 * i), 24), (pp + BitVec.ofNat 64 (1128 * i + 24 * j), 24)] (gv (fun _ ↦ 0) (limbN (elF (w i) (G i j) (cfF w G j i) z)) []) okcf4 ⟨rfl, rfl, trivial⟩ rfl
      ⟨(H.run.block_reg he hbW).sub (by decide) (by omega), (H.run.block_reg he hbp).sub (by decide) (by omega), trivial⟩ (ap_ro (by simp; omega)) trivial
      (allOf_app (e3_ok rfl eE gv100 gv101 gv102) (e3_ok rfl gE gv103 gv104 gv105)) ⟨?_, ?_, trivial⟩ ⟨by evl; exact lo, F.at109⟩ trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
    · show (Sym.bin _ _ _ _).eval _ = W + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16
      ev [r14', rdi]
      rw [ProverX64V3Clmul.Trace.add_apply, Prove.add_add_ofNat]
    · show reg st.data .r8 = pp + BitVec.ofNat 64 (1128 * i + 24 * j) + BitVec.ofNat 64 16
      rw [r8, Prove.add_add_ofNat]
    obtain ⟨o1, o2, -, -⟩ := W1.pm_ok (T := toCf4) rfl rfl
    have F1 : CfFix st1.data z := .of109 fun p hp ↦ o1 p (List.mem_cons_of_mem _ hp)
    have lo1 := o1 (.mm3, [.var 106, .var 107]) (List.mem_cons_self ..)
    evl at lo1
    have hi1 : reg st1.data .rsi = lm (cfF w G j i) 2 := W1.sam hi2 (by simp [toCf4, same])
    have rdi1 := W1.sam rdi (by simp [toCf4, same])
    have r81 := W1.sam r8 (by simp [toCf4, same])
    have K1 := K.tf (W1.kf (rs := .rdx :: cfR) (by simp [toCf4, same, cfR]))
    have a4 := o2 (fun _ ↦ 0) (200, .mm4) (by simp [cf4o])
    have a5 := o2 (fun _ ↦ 0) (202, .mm5) (by simp [cf4o])
    have a6 := o2 (fun _ ↦ 0) (204, .mm6) (by simp [cf4o])
    refine H1.goW hp he [] (gv (fun _ ↦ 0) (limbN (elF (w i) (G i j) (cfF w G j i) z)) T1061) okcf5 trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) ⟨by evl; exact hi1, trivial⟩ trivial trivial
      ⟨by evl; exact lo1, a4, a5, a6, F1.at109⟩ trivial trivial ⟨ours0 rfl, ours0 rfl, trivial⟩ ?_
    have key : ∀ j' b st2, Went k c lines bl sp' pf' pv σc (VEnv st1.data c.dc [] [] (gv (fun _ ↦ 0) (limbN (elF (w i) (G i j) (cfF w G j i) z)) T1061)) (toCf5 j' b) st1 st2 →
        Ke c (.rdx :: cfR) [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st2 ∧ reg st2.data .rdi = BitVec.ofNat 64 (24 * (i + 1) + 16) ∧ reg st2.data .r8 = pp + BitVec.ofNat 64 (1128 * (i + 1) + 24 * j + 16) ∧ CfFix st2.data z ∧
          Lanes (st2.data.zmms.get512 .mm3) [lm (cfF w G j (i + 1)) 0, lm (cfF w G j (i + 1)) 1] ∧ reg st2.data .rsi = lm (cfF w G j (i + 1)) 2 ∧ b = !decide (24 * (i + 1) + 16 = 784) := fun j' b st2 W2 ↦ by
      obtain ⟨q1, -, q3, q4⟩ := W2.pm_ok (T := toCf5 j' b) rfl rfl
      have q3 := q3 .mm3 (List.mem_singleton_self _)
      have q4 := q4 .rsi (List.mem_singleton_self _)
      rw [prodE_add, ← cfF_succ] at q3 q4
      have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 (24 * (i + 1) + 16) := by
        rw [ProverX64V3Clmul.Trace.add_ofNat_apply]
        congr 1
        omega
      refine ⟨K1.tf (W2.kf (by simp [toCf5, same, cfR])), W2.reg (v := .bin .add .W64 (.lit 24) (.reg .rdi)) (by simp [toCf5]) (by rw [ev_bin, ev_lit, ev_reg, env_reg, rdi1, e1]), W2.reg (v := .bin .add .W64 (.lit 1128) (.reg .r8)) (by simp [toCf5]) ?_,
        .of109 q1, q3, q4, ?_⟩
      · rw [ev_bin, ev_lit, ev_reg, env_reg, r81, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, Prove.add_add_ofNat]
        congr 2
        omega
      · have := W2.conds _ (List.mem_singleton_self _)
        dsimp only at this
        rw [← this, ev_not, ev_cmp, ev_bin, ev_lit, ev_reg, env_reg, rdi1, e1, ev_lit, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
  · refine ⟨fun st2 _ W2 ↦ ?_, fun st2 H2 W2 ↦ ?_, trivial⟩
    · have h := (key _ _ _ W2).2.2.2.2.2.2
      simp at h
      omega
    · obtain ⟨k1, -, -, k4, k5, k6, -⟩ := key _ _ _ W2
      obtain rfl : i = 31 := by omega
      exact .done _ ⟨H2, k1, k4, k5, k6⟩
  · refine ⟨fun st2 H2 W2 ↦ ?_, fun st2 _ W2 ↦ ?_, trivial⟩
    · obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := key _ _ _ W2
      exact ih (i + 1) (by omega) st2 H2 k1 k2 k3 k4 k5 k6
    · have h := (key _ _ _ W2).2.2.2.2.2.2
      simp at h
      omega

/-- The ranges of the frame that the coefficients take. -/
abbrev cfD : List (Nat × Nat) := [(0, 16), (11472, 12600)]

/-- **`j` coefficients are made.** -/
structure CfAt (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (pp : BitVec 64) (w : Nat → E) (G : Nat → Nat → E) (s : MachineState) (i j : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc i st
  ke : Ke c [.r14, .r15] cfD (fun _ ↦ False) (fun _ ↦ False) σc σc s st
  rax : reg st.data .rax = pp + BitVec.ofNat 64 (1144 + 24 * j)
  rcx : reg st.data .rcx = BitVec.ofNat 64 j
  fix : CfFix st.data (w 0)
  out : EsF st.data.dmem (c.l + BitVec.ofNat 64 11472) j fun j ↦ cfF w G j 32

/-- **One coefficient.** -/
theorem cf_step (hp : Placed Rows.layerCode k) (he : LEntry c) (Hs : LRun c lines bl sp' pf' pv σc s.data) (hbW : (W, 768) ∈ bl) (hbp : (pp, 36096) ∈ bl) (M : CfMem c bl W pp w G s.data.dmem) (r14 : reg s.data .r14 = W)
    (f : FWs c s.data.dmem [(616, pp)]) {j : Nat} (hj : j < 47) (Q : CfAt k c lines bl sp' pf' pv σc pp w G s 983 j st) :
    Eventually (step1 Host.exe) (CfAt k c lines bl sp' pf' pv σc pp w G s (if j = 46 then 1093 else 983) (j + 1)) st := by
  have hM : ∀ {st : MachineState}, Ke c [.r14, .r15] cfD (fun _ ↦ False) (fun _ ↦ False) σc σc s st → CfMem c bl W pp w G st.data.dmem := fun K ↦
    M.same (K.blk he Hs (bl' := [(W, 768), (pp, 36096)]) (fun b h ↦ by rcases List.mem_cons.mp h with rfl | h; exact hbW; exact List.mem_singleton.mp h ▸ hbp) fun _ _ _ _ ↦ ⟨id, id⟩)
  obtain ⟨H, K, rax, rcx, F, O⟩ := Q
  have ei : ∀ {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64}, reg m .rcx = BitVec.ofNat 64 j → i3.eval (VEnv m c.dc rs ro vs) = BitVec.ofNat 64 (3 * j) := fun h ↦ by
    unfold i3
    ev [h]
    congr 1
    omega
  have gE := (hM K).g (q := 0) (i := j) (by decide) hj
  have hR : ∀ {i : Nat} {st : MachineState}, AtL k c lines bl sp' pf' pv σc i st → Reg1 c.dc st.data (pp + BitVec.ofNat 64 (1128 * 0 + 24 * j), 24) := fun H ↦ (H.run.block_reg he hbp).sub (by decide) (by omega)
  have f1 := K.fw f
  -- the first product
  refine H.goW hp he [(pp + BitVec.ofNat 64 (1128 * 0 + 24 * j), 24)] (gv (fun _ ↦ pp) (limbN (elF (w 0) (G 0 j) 0 0)) []) okcf1 ⟨rfl, trivial⟩ rfl ⟨hR H, trivial⟩ (ap_ro (by simp)) trivial ⟨f1.get 0 rfl, e3_ok rfl gE gv103 gv104 gv105⟩
    ⟨?_, trivial⟩ F.at100 trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
  · show (Sym.bin _ _ _ _).eval _ = pp + BitVec.ofNat 64 (1128 * 0 + 24 * j) + BitVec.ofInt 64 0
    rw [ev_bin, ev_bin, ei rcx, ev_var, env_var, ev_lit, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_ofInt_zero]
    show pp + _ = _
    congr 2
    omega
  obtain ⟨o1, o2, -, -⟩ := W1.pm_ok (T := toCf1) rfl rfl
  have F1 : CfFix st1.data (w 0) := .of100 fun p hp ↦ o1 p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
  have y3 := o1 (.mm3, [.var 103, .var 104]) (List.mem_cons_self ..)
  have y5 := o1 (.mm5, [xV 105 103, xV 105 104]) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  evl at y3 y5
  have a4 := o2 (fun _ ↦ pp) (200, .mm4) (by simp [cf1o])
  have a6 := o2 (fun _ ↦ pp) (202, .mm6) (by simp [cf1o])
  have a7 := o2 (fun _ ↦ pp) (204, .mm7) (by simp [cf1o])
  have K1 : Ke c cfR [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st1 := W1.kf (by simp [toCf1, same, cfR])
  have r101 : reg st1.data .r10 = pp := W1.reg (v := .var 1) (by simp [toCf1]) rfl
  have rdx1 : reg st1.data .rdx = BitVec.ofNat 64 (3 * j) := W1.reg (v := i3) (by simp [toCf1]) (ei rcx)
  have rdi1 : reg st1.data .rdi = lm (G 0 j) 2 := W1.reg (v := .var 105) (by simp [toCf1]) (gv105 (f := fun _ ↦ pp) (T := []) (x := w 0) (a := 0) (z := 0))
  have gE1 : EAt st1.data.dmem (pp + BitVec.ofNat 64 (1128 * 0 + 24 * j)) (G 0 j) := (CfMem.same (hM K) (K1.blk he H.run (bl' := [(W, 768), (pp, 36096)])
    (fun b h ↦ by rcases List.mem_cons.mp h with rfl | h; exact hbW; exact List.mem_singleton.mp h ▸ hbp) fun _ _ _ _ ↦ ⟨id, id⟩)).g (by decide) hj
  refine H1.goW hp he [(pp + BitVec.ofNat 64 (1128 * 0 + 24 * j), 24)] (gv (fun _ ↦ pp) (limbN (elF (w 0) (G 0 j) 0 0)) T996) okcf2 ⟨rfl, trivial⟩ rfl ⟨hR H1, trivial⟩ (ap_ro (by simp)) ⟨by evl; exact rdi1, trivial⟩
    (e3_ok rfl gE1 gv103 gv104 gv105) ⟨?_, trivial⟩ ⟨a4, a6, a7, by evl; exact y3, by evl; exact y5, F1.at100⟩ trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st2 H2 W2 ↦ ?_, trivial⟩
  · show (Sym.bin _ _ _ _).eval _ = pp + BitVec.ofNat 64 (1128 * 0 + 24 * j) + BitVec.ofInt 64 0
    ev [r101, rdx1]
    rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_ofInt_zero]
    congr 2
    omega
  obtain ⟨o1, o2, -, o4⟩ := W2.pm_ok (T := toCf2) rfl rfl
  have F2 : CfFix st2.data (w 0) := .of100 o1
  have b3 := o2 (fun _ ↦ pp) (206, .mm3) (by simp [cf2o])
  have b5 := o2 (fun _ ↦ pp) (208, .mm5) (by simp [cf2o])
  have rsi2 := o4 .rsi (List.mem_singleton_self _)
  rw [prodE_mul, ← cfF_zero] at rsi2
  have K2 := K1.tf (W2.kf (by simp [toCf2, same, cfR]))
  have rdx2 := W2.sam rdx1 (by simp [toCf2, same])
  refine H2.goW hp he [] (gv (fun _ ↦ pp) (limbN (elF (w 0) (G 0 j) 0 0)) T1019) okcf3 trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial ⟨b3, b5, F2.at100⟩ trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st3 H3 W3 ↦ ?_, trivial⟩
  obtain ⟨o1, -, o3, -⟩ := W3.pm_ok (T := toCf3) rfl rfl
  have F3 : CfFix st3.data (w 0) := .of100 o1
  have lo3 := o3 .mm3 (List.mem_singleton_self _)
  rw [prodE_mul, ← cfF_zero] at lo3
  have K3 := K2.tf (W3.kf (by simp [toCf3, same, cfR]))
  have rdx3 := W3.sam rdx2 (by simp [toCf3, same])
  have rsi3 := W3.sam rsi2 (by simp [toCf3, same])
  have rax2 := (K2.regs .rax (by simp [cfR])).trans rax
  have KC : Ke c [.r14, .r15] cfD (fun _ ↦ False) (fun _ ↦ False) σc σc s st3 := K.tt ((K3.mono (rs' := [.r14, .r15]) (by simp [cfR]) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h).cover (by simp) fun ab h ↦ ⟨ab, by simp at h ⊢; exact .inl h, Nat.le_refl _, Nat.le_refl _⟩)
  -- the other packs
  refine (cf_inner hp he H3 hbW hbp (hM KC) ((KC.regs .r14 (by simp)).trans r14) hj (z := w 0) 30 1 rfl st3 H3 (Ke.start he H3 _ (by simp)) (W3.reg (v := .lit 40) (by simp [toCf3]) rfl)
    (W3.reg (v := .reg .rax) (by simp [toCf3]) (rax2.trans (by congr 2; omega))) F3 lo3 rsi3).bind fun st4 ⟨H4, K4, F4, lo4, hi4⟩ ↦ ?_
  have rdx4 := (K4.regs .rdx (by simp)).trans rdx3
  have rcx4 := (K4.regs .rcx (by simp [cfR])).trans ((K3.regs .rcx (by simp [cfR])).trans rcx)
  have rax4 := (K4.regs .rax (by simp [cfR])).trans ((K3.regs .rax (by simp [cfR])).trans rax)
  have KD := KC.tt ((K4.mono (rs' := [.r14, .r15]) (by simp [cfR]) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h).cover (dr' := cfD) (by simp) fun ab h ↦ ⟨ab, by simp at h ⊢; exact .inl h, Nat.le_refl _, Nat.le_refl _⟩)
  -- the store
  refine H4.goW hp he [] (gv (fun _ ↦ 0) (limbN (elF 0 0 (cfF w G j 32) (w 0))) []) (okcf6' hj) trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) ⟨by evl; exact hi4, rcx4, rdx4, trivial⟩ trivial trivial
    ⟨by evl; exact lo4, F4.at109⟩ trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st5 H5 W5 ↦ .done _ ?_, trivial⟩
  have O4 : EsF st4.data.dmem (c.l + BitVec.ofNat 64 11472) j fun j ↦ cfF w G j 32 := O.agree fun i hi ↦ by
    rw [Prove.add_add_ofNat]
    have e1 := K3.lst.frame (11472 + i) (by omega) fun ab h hq ↦ by obtain rfl := List.mem_singleton.mp h; dsimp only at hq; omega
    have e2 := K4.lst.frame (11472 + i) (by omega) fun ab h hq ↦ by obtain rfl := List.mem_singleton.mp h; dsimp only at hq; omega
    exact e2.trans e1
  have hfx := fun (r : RegMm) (ls : List Sym) h ↦ W5.lanes (T := toCf6 j) (rg := []) rfl (r := r) (ls := ls) h
  refine ⟨by convert H5 using 1; show _ = Stop.ix (.at _); rfl, KD.tt (W5.kc rfl (by simp [toCf6, same]) (by simp) (fun ab h ↦ ?_) fun _ h ↦ absurd h (heap0 rfl)), W5.reg (v := .bin .add .W64 (.lit 24) (.reg .rax)) (by simp [toCf6]) ?_,
    W5.reg (v := .lit (j + 1)) (by simp [toCf6]) rfl, .of109 fun p h ↦ hfx p.1 p.2 h, fun i hi ↦ ?_⟩
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨(11472, 12600), by simp, by show 11472 ≤ _; omega, by show _ ≤ 12600; omega⟩
  · rw [ev_bin, ev_lit, ev_reg, env_reg, rax4, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, Prove.add_add_ofNat]
    congr 2
  · rcases Nat.lt_or_ge i j with h | h
    · refine EsF.agree (n := j) O4 (fun t ht ↦ ?_) i h
      rw [Prove.add_add_ofNat]
      refine W5.lst.frame _ (by omega) fun ab hab hq ↦ ?_
      rcases List.mem_cons.mp hab with rfl | hab
      · dsimp only at hq; omega
      · obtain rfl := List.mem_singleton.mp hab
        dsimp only at hq
        omega
    · obtain rfl : i = j := by omega
      have w0 := W5.fw (o := 11472 + 24 * i) (v := .var 106) (by simp [toCf6]) (x := lm (cfF w G i 32) 0) (gv106 (f := fun _ ↦ 0) (T := []) (x := 0) (y := 0) (z := w 0))
      have w1 := W5.fw (o := 11480 + 24 * i) (v := .var 107) (by simp [toCf6]) (x := lm (cfF w G i 32) 1) (gv107 (f := fun _ ↦ 0) (T := []) (x := 0) (y := 0) (z := w 0))
      have w2 := W5.fw (o := 11488 + 24 * i) (v := .var 108) (by simp [toCf6]) (x := lm (cfF w G i 32) 2) (gv108 (f := fun _ ↦ 0) (T := []) (x := 0) (y := 0) (z := w 0))
      dsimp only
      rw [Prove.add_add_ofNat]
      refine eAt_of3 ?_ ?_ ?_ <;> rw [Prove.add_add_ofNat]
      · exact w0
      · rw [show 11472 + 24 * i + 8 = 11480 + 24 * i by omega]; exact w1
      · rw [show 11472 + 24 * i + 16 = 11488 + 24 * i by omega]; exact w2

/-- **The coefficients of the product polynomial.** -/
theorem coef_run (hp : Placed Rows.layerCode k) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc 970 s) (hbW : (W, 768) ∈ bl) (hbp : (pp, 36096) ∈ bl) (M : CfMem c bl W pp w G s.data.dmem) (r14 : reg s.data .r14 = W)
    (f : FWs c s.data.dmem [(616, pp)]) : Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 1093 st' ∧ Ke c [.r14, .r15] cfD (fun _ ↦ False) (fun _ ↦ False) σc σc s st' ∧
      EsF st'.data.dmem (c.l + BitVec.ofNat 64 11472) 47 fun j ↦ cfF w G j 32) s := by
  obtain ⟨t1, t2, t3, t4⟩ := H.run.tab he
  have loop : ∀ m j, m + 1 + j = 47 → ∀ st, CfAt k c lines bl sp' pf' pv σc pp w G s 983 j st → Eventually (step1 Host.exe) (CfAt k c lines bl sp' pf' pv σc pp w G s 1093 47) st := by
    intro m
    induction m with
    | zero =>
      intro j hj st Q
      obtain rfl : j = 46 := by omega
      exact cf_step hp he H.run hbW hbp M r14 f (by decide) Q
    | succ m ih =>
      intro j hj st Q
      refine (cf_step hp he H.run hbW hbp M r14 f (by omega) Q).bind fun st' Q' ↦ ?_
      rw [ite_eq_right (by omega)] at Q'
      exact ih (j + 1) (by omega) st' Q'
  have e0 := M.hw 0 (by decide)
  rw [show W + BitVec.ofNat 64 (24 * 0) = W from BitVec.add_zero _] at e0
  have A1 := e3_ok (c := c) (d := s.data) (m := s.data) (rs := [(W, 24), (addrOf ".LCPI228_3", 16)]) (ro := [1, 2]) (vs := gv (fun _ ↦ pp) (limbN (elF (w 0) 0 0 0)) []) (r := 1) (n := 100) rfl e0 gv100 gv101 gv102
  refine H.goW hp he [(W, 24), (addrOf ".LCPI228_3", 16)] (gv (fun _ ↦ pp) (limbN (elF (w 0) 0 0 0)) []) okcf0 ⟨rfl, rfl, trivial⟩ rfl ⟨?_, t1, trivial⟩ (ap_ro (by simp; omega)) trivial
    ⟨f.get 0 rfl, A1.1, A1.2.1, A1.2.2.1, ?_, ?_, trivial⟩ ⟨(BitVec.add_zero _).symm, ?_, trivial⟩ trivial ⟨al_ok (r := 1) rfl t4, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
  · have := (H.run.block_reg he hbW).sub (o := 0) (k := 24) (by decide) (by show _ ≤ 768; decide)
    rwa [show W + BitVec.ofNat 64 0 = W from BitVec.add_zero _] at this
  · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.1]
    exact t2
  · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.2]
    exact t3
  · show reg s.data .r14 = W + BitVec.ofInt 64 0
    rw [r14, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have l := fun (r : RegMm) (ls : List Sym) h ↦ W1.lanes (T := toCf0) (rg := []) rfl (r := r) (ls := ls) h
  have l0 := l .mm0 [.var 100, .var 101] (by simp)
  have l1 := l .mm1 [.var 102, xV 101 100] (by simp)
  have l2 := l .mm2 [xV 102 100, xV 102 101] (by simp)
  have l3 := l .mm12 tabS (by simp)
  evl at l0 l1 l2 l3
  have F1 : CfFix st1.data (w 0) := ⟨l0, by rw [BitVec.xor_comm (lm (w 0) 0)]; exact l1, by rw [BitVec.xor_comm (lm (w 0) 0), BitVec.xor_comm (lm (w 0) 1)]; exact l2, l3⟩
  refine (loop 46 0 rfl st1 ⟨H1, W1.kc rfl (by simp [toCf0, same]) (by simp) (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ absurd h (heap0 rfl), W1.reg (v := .bin .add .W64 (.lit 1144) (.var 1)) (by simp [toCf0]) ?_, W1.reg (v := .lit 0) (by simp [toCf0]) rfl, F1,
    fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩).mono fun st' Q ↦ ⟨Q.at_, Q.ke, Q.out⟩
  exact (ProverX64V3Clmul.Trace.add_apply _ _).trans (BitVec.add_comm _ _)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.coef_run
