module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.PolysWalks
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldPoly
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Cuts
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Lookup
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldEq
import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Keep
import ProverAsm.Heavy

/-!
# Elements in the power basis, one after the other (x86-64)

- `eb_val`: the 24 lookups of a walk are `to_poly` of the element that it reads;
- `ps_loop`: the loop over the claim's weights (`2274` to `2309`);
- `gs_loop`: the loop over the groups' weights (`2341` to `2376`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192 mul)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

public section

section
variable [Kraken.Labels] {env : Env} {f : F192} {tb : Nat → Nat → Limbs}

theorem ebZ_val (hv : ∀ t < 3, env.load 2 (8 * t) 8 = toLimbs f t) {j : Nat} (hj : j < 24) : ((ebZ j).eval env).toNat = byF f j := by
  show ((UnOp.zext .W8).apply .W32 (BinOp.apply .shr .W64 (env.load 2 (8 * (j / 8)) 8) (BitVec.ofNat 64 (8 * (j % 8))))).toNat = _
  have := shr_lit (toLimbs f (j / 8)) (j := j % 8) (by omega)
  rw [show j % 8 / 32 = 0 by omega, show 256 * 0 + 8 * (j % 8 % 8) = 8 * (j % 8) by omega] at this
  rw [hv _ (by omega), this, zext8_toNat, byF, byte_ap, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show j % 8 % 8 = j % 8 by omega]

theorem ebI_lt (hv : ∀ t < 3, env.load 2 (8 * t) 8 = toLimbs f t) : ∀ p ∈ ebB, (p.1.eval env).toNat < p.2 := fun p hp ↦ by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have hz := ebZ_val hv (List.mem_range.mp hj)
  have hb := byF_lt f j
  have := (ProveLayer.tri_toNat (a := (ebZ j).eval env) (by rw [hz]; exact hb)).1
  show (BinOp.apply .add .W64 ((ebZ j).eval env) (BinOp.apply .mul .W64 ((ebZ j).eval env) (BitVec.ofNat 64 2))).toNat < 766
  rw [this, hz]; omega

/-- **The walk's 24 lookups** are `to_poly`'s. -/
theorem eb_val (hv : ∀ t < 3, env.load 2 (8 * t) 8 = toLimbs f t) (ht : Layer.RoundAdd.WordsAt env.mem0 (env.base 1) (3 * 256 * 24) fun n ↦ (tb (n / 768) (n % 768 / 3) (n % 3)).toNat) {t : Nat} (h3 : t < 3) :
    (ebS t 24).eval env = PowerBasis.toPoly tb f t := by
  suffices h : ∀ n ≤ 24, (ebS t n).eval env = (List.range n).foldl (fun p k ↦ xorL p (tb k (((toLimbs f (k / 8)) >>> (8 * (k % 8))).toNat &&& 0xff))) (fun _ ↦ 0#64) t from h 24 (Nat.le_refl _)
  intro n
  induction n with
  | zero => exact fun _ ↦ rfl
  | succ n ih =>
    intro hn
    have hz := ebZ_val hv (j := n) (by omega)
    have hb := byF_lt f n
    have hidx : ((Sym.bin .mul .W64 (ebI n) (.lit 8)).eval env).toNat = 24 * byF f n := by
      rw [← hz]; exact (ProveLayer.tri_toNat (by rw [hz]; exact hb)).2
    have hw := ht.2 (768 * n + 3 * byF f n + t) (by omega)
    dsimp only at hw
    rw [show (768 * n + 3 * byF f n + t) / 768 = n by omega, show (768 * n + 3 * byF f n + t) % 768 / 3 = byF f n by omega, show (768 * n + 3 * byF f n + t) % 3 = t by omega,
      show 8 * (768 * n + 3 * byF f n + t) = 6144 * n + 8 * t + 24 * byF f n by omega] at hw
    have hl : (ebL t n).eval env = tb n (byF f n) t := by
      show env.load 1 (6144 * n + 8 * t + ((Sym.bin .mul .W64 (ebI n) (.lit 8)).eval env).toNat) 8 = _
      rw [hidx]
      exact KeccakF.load_of_wordAt (Round.word_kw hw)
    show BinOp.apply .xor .W64 ((ebS t n).eval env) ((ebL t n).eval env) = _
    rw [xor_ap, ih (by omega), hl, List.range_succ, List.foldl_append]
    rfl

/-- The address of element `i`. -/
theorem elA_ap {p : Sym} {r : Reg64} {b : BitVec 64} {i : Nat} (hp : p.eval env = b) (hr : env.regs r = BitVec.ofNat 64 i) : (elA p r).eval env = b + BitVec.ofNat 64 (24 * i) := by
  unfold elA
  rw [ev_bin, ev_bin, ev_bin, ev_bin, ev_reg, hp, hr, ev_lit, ev_lit, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, ProverX64V3Clmul.Trace.mul_apply]
  exact congrArg (b + BitVec.ofNat 64 ·) (by omega)

omit [Kraken.Labels] in
/-- Three regions, the last one written. -/
theorem ap_three {r s t : BitVec 64 × Nat} (h1 : Apart t.1 t.2 r.1 r.2) (h2 : Apart t.1 t.2 s.1 s.2) : ∀ i j a b, [r, s, t][i]? = some a → [r, s, t][j]? = some b → i ≠ j → i + 1 ∉ [1, 2] → Apart a.1 a.2 b.1 b.2
  | 0, _, _, _, _, _, _, hn => absurd (by simp) hn
  | 1, _, _, _, _, _, _, hn => absurd (by simp) hn
  | 2, 0, _, _, ha, hb, _, _ => by cases ha; cases hb; exact h1
  | 2, 1, _, _, ha, hb, _, _ => by cases ha; cases hb; exact h2
  | 2, 2, _, _, _, _, h, _ => absurd rfl h
  | 2, _ + 3, _, _, _, h, _, _ => by cases h
  | _ + 3, _, _, _, h, _, _, _ => by cases h

end

/-- Word `n` of the elements `w` in the power basis. -/
@[expose] def pbF (tb : Nat → Nat → Limbs) (w : Nat → E) (n : Nat) : Nat := (PowerBasis.toPoly tb (toF (w (n / 3))) (n % 3)).toNat

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {tb : Nat → Nat → Limbs} {w : Nat → E} {Q p u : BitVec 64} {i m N : Nat}

/-- One more element. -/
theorem ps_next (he : LEntry c) (R : LRun c lines bl sp' pf' pv σc st.data) (hb : (p, m) ∈ bl) (hm : 24 * (i + 1) ≤ m) {st' : MachineState} {rs : List Reg64} {dr : List (Nat × Nat)} (K : Ke c rs dr (fun _ ↦ False) (InRange (p + BitVec.ofNat 64 (24 * i)) 24) σc σc st st')
    (h : Arr 8 st.data.dmem p (3 * i) (pbF tb w)) (hw : ∀ t < 3, WordAt st'.data.dmem (p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * t)) 8 (PowerBasis.toPoly tb (toF (w i)) t).toNat) : Arr 8 st'.data.dmem p (3 * (i + 1)) (pbF tb w) := fun n hn ↦ by
  have hm64 : m ≤ 2 ^ 64 := by have := (R.block_reg he hb).2.2.1; unfold NoWrap at this; omega
  by_cases h' : n < 3 * i
  · refine (h n h').of_agree fun t ht ↦ ?_
    rw [Prove.add_add_ofNat]
    exact R.block_keep he hb K.lst (inRange_of_lt _ (by show _ < m; omega)) id (not_part (by omega) (by omega) (by omega))
  · have := hw (n - 3 * i) (by omega)
    rw [Prove.add_add_ofNat, show 24 * i + 8 * (n - 3 * i) = 8 * n by omega] at this
    unfold pbF
    rw [show n / 3 = i by omega, show n % 3 = n - 3 * i by omega]
    exact this

/-- **The first `i` weights are in the power basis.** -/
structure PsAt (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (tb : Nat → Nat → Limbs) (w : Nat → E) (Q p : BitVec 64) (s : MachineState) (j i : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc j st
  ke : Ke c [.r13, .r15] [(0, 16), (11472, 11496)] (fun _ ↦ False) (InRange p 38400) σc σc s st
  rsi : reg st.data .rsi = BitVec.ofNat 64 i
  rax : reg st.data .rax = Q + 16#64
  rcx : reg st.data .rcx = 24#64
  rdx : reg st.data .rdx = 147456#64
  out : Arr 8 st.data.dmem p (3 * i) (pbF tb w)

/-- What the loop over the weights reads: the tables at `Q`, the weights at `u`. -/
structure PsIn (lines : Nat → BitVec 64 × Nat) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (c : LCall) (bl : List Region) (tb : Nat → Nat → Limbs) (w : Nat → E) (Q p u : BitVec 64) (s : MachineState) : Prop where
  memQ : (Q, 147456) ∈ bl
  memP : (p, 38400) ∈ bl
  ne : p ≠ Q
  tab : Layer.RoundAdd.WordsAt s.data.dmem Q (3 * 256 * 24) fun n ↦ (tb (n / 768) (n % 768 / 3) (n % 3)).toNat
  wp : WordAt s.data.dmem (c.l + BitVec.ofNat 64 360) 8 p.toNat
  wu : WordAt s.data.dmem (c.l + BitVec.ofNat 64 1088) 8 u.toNat
  nw : NoWrap u 38400
  clb : ∀ q, InRange u 38400 q → ClB c q
  els : ∀ {m : MachineData}, LRun c lines bl sp' pf' pv σc m → ∀ i < 1600, ElemAt m.dmem (u + BitVec.ofNat 64 (24 * i)) (w i)
  r13 : reg s.data .r13 = 1600#64

/-- A walk's facts on the element that it reads and the tables. -/
theorem eb_env {m : MachineData} {vs : Nat → BitVec 64} {b o : BitVec 64} {y : E} (hx : ElemAt m.dmem b y) : ∀ t < 3, (VEnv m c.dc [(Q, 147456), (b, 24), (o, 24)] [1, 2] vs).load 2 (8 * t) 8 = toLimbs (toF y) t := fun t ht ↦ by
  obtain ⟨g0, g1, g2⟩ := elem_words.mp hx
  interval_cases t
  · exact load_ap (b := b) (sz := 24) rfl (by rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; exact g0)
  · exact load_ap (b := b) (sz := 24) rfl g1
  · exact load_ap (b := b) (sz := 24) rfl g2

theorem ps_step (hp : Placed Rows.layerCode k) (he : LEntry c) (I : PsIn lines sp' pf' pv σc c bl tb w Q p u s) (R : LRun c lines bl sp' pf' pv σc s.data) (hi : i < 1600) (P : PsAt k c lines bl sp' pf' pv σc tb w Q p s 2274 i st) :
    Eventually (step1 Host.exe) (PsAt k c lines bl sp' pf' pv σc tb w Q p s (if i = 1599 then 2309 else 2274) (i + 1)) st := by
  have H := P.at_
  have hQr := H.run.block_reg he I.memQ
  have hPr := H.run.block_reg he I.memP
  have hnP : NoWrap p 38400 := hPr.2.2.1
  have BQ : ∀ q, InRange Q 147456 q → st.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦ R.block_keep he I.memQ P.ke.lst hq id (R.blk_off he I.memP I.memQ (fun e ↦ I.ne (congrArg Prod.fst e)) hq)
  have ht : Layer.RoundAdd.WordsAt st.data.dmem Q (3 * 256 * 24) fun n ↦ (tb (n / 768) (n % 768 / 3) (n % 3)).toNat := ⟨I.tab.1, fun j hj ↦ (I.tab.2 j hj).of_agree fun t ht ↦ by
    rw [Prove.add_add_ofNat]; exact BQ _ (inRange_of_lt _ (by omega))⟩
  have fw : ∀ {o v : Nat}, 16 ≤ o → o + 8 ≤ 11472 → WordAt s.data.dmem (c.l + BitVec.ofNat 64 o) 8 v → WordAt st.data.dmem (c.l + BitVec.ofNat 64 o) 8 v := fun h1 h2 h ↦ h.of_agree fun t ht ↦ by
    rw [Prove.add_add_ofNat]
    exact P.ke.lst.frame _ (by omega) fun ab hab hin ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl <;> dsimp only at hin <;> omega
  have hu : ∀ q, InRange (u + BitVec.ofNat 64 (24 * i)) 24 q → InRange u 38400 q := fun q hq ↦ inRange_sub hq (by omega)
  have hpi : ∀ q, InRange (p + BitVec.ofNat 64 (24 * i)) 24 q → InRange p 38400 q := fun q hq ↦ inRange_sub hq (by omega)
  have nu : NoWrap (u + BitVec.ofNat 64 (24 * i)) 24 := by have := I.nw; unfold NoWrap at this ⊢; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have np : NoWrap (p + BitVec.ofNat 64 (24 * i)) 24 := by unfold NoWrap at hnP ⊢; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have ru := H.run.clb_reg he (by decide) nu fun q hq ↦ I.clb q (hu q hq)
  have rp : Reg1 c.dc st.data (p + BitVec.ofNat 64 (24 * i), 24) := (Sub.refl (p, 38400)).reg he H.run I.memP (by decide) (by show _ ≤ 38400; omega)
  have aQ : Apart (p + BitVec.ofNat 64 (24 * i)) 24 Q 147456 := (apart_of_off np hQr.2.2.1 (by decide) (show 0 < 147456 by decide) fun q h1 h2 ↦ H.run.blk_off he I.memP I.memQ (fun e ↦ I.ne (congrArg Prod.fst e)) h2 (hpi q h1)).symm
  have au : Apart (p + BitVec.ofNat 64 (24 * i)) 24 (u + BitVec.ofNat 64 (24 * i)) 24 := (apart_of_off np nu (by decide) (by decide) fun q h1 h2 ↦ (he.prov_off ((H.run.blocks _ I.memP).2.2 q (hpi q h1))).2.2 (clb_rs (I.clb q (hu q h2)))).symm
  have hv := eb_env (c := c) (Q := Q) (vs := vals [p, u]) (o := p + BitVec.ofNat 64 (24 * i)) (I.els H.run i hi)
  have e1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add ..).symm
  have val := fun t h3 ↦ eb_val (t := t) hv ht h3
  refine H.goW hp he [(Q, 147456), (u + BitVec.ofNat 64 (24 * i), 24), (p + BitVec.ofNat 64 (24 * i), 24)] (vals [p, u]) (known := [(.rax, .ptr 1 16), (.rcx, .lit 24), (.rdx, .lit 147456)]) okpb ⟨rfl, rfl, rfl, trivial⟩ rfl ⟨hQr, ru, rp, trivial⟩ (ap_three aQ au)
    ⟨P.rax, P.rcx, P.rdx, trivial⟩ ⟨fw (by decide) (by decide) I.wp, fw (by decide) (by decide) I.wu, trivial⟩ ⟨(elA_ap rfl P.rsi).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm, (elA_ap rfl P.rsi).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm, trivial⟩ trivial
    ⟨frAl_ok he, Cfg.allOf_of_forall (ebI_lt hv)⟩ trivial ⟨fun q hq ↦ .inr ⟨_, I.memP, hpi q (heap1 rfl rfl hq)⟩, fun q hq ↦ .inr ⟨_, I.memP, hpi q (heap1 rfl rfl hq)⟩, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, fun st1 H1 W1 ↦ ?_, trivial⟩
  all_goals
    have cnd := W1.conds (pbC, _) (List.mem_singleton_self _)
    have hc : pbC.eval (VEnv st.data c.dc [(Q, 147456), (u + BitVec.ofNat 64 (24 * i), 24), (p + BitVec.ofNat 64 (24 * i), 24)] [1, 2] (vals [p, u])) = decide (i = 1599) := by
      rw [pbC, ev_cmp, ev_bin, ev_reg, ev_reg, env_reg, env_reg, P.rsi, (P.ke.regs .r13 (by simp)).trans I.r13, ev_lit, ProverX64V3Clmul.Trace.add_apply, e1, show (1600#64 : BitVec 64) = BitVec.ofNat 64 1600 from rfl, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
      exact decide_eq_decide.mpr (by omega)
    have cnd := hc.symm.trans cnd
    have K := W1.kd (rs := [.r13, .r15]) (dr := [(0, 16), (11472, 11496)]) (D := InRange (p + BitVec.ofNat 64 (24 * i)) 24) rfl (by simp [toPb, same]) (by simp [toPb]) fun q hq ↦ heap1 rfl rfl hq
    refine .done _ ⟨?_, P.ke.tt (K.mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) hpi), W1.reg (v := .bin .add .W64 (.reg .rsi) (.lit 1)) (by simp [toPb]) (by rw [ev_bin, ev_reg, env_reg, P.rsi, ev_lit, ProverX64V3Clmul.Trace.add_apply, e1]), W1.reg (v := .ptr 1 16) (by simp [toPb]) rfl,
      W1.reg (v := .lit 24) (by simp [toPb]) rfl, W1.reg (v := .lit 147456) (by simp [toPb]) rfl, ps_next he H.run I.memP (by omega) K P.out fun t ht ↦ ?_⟩
  · rw [ite_eq_left (of_decide_eq_true cnd)]; exact H1
  · exact W1.wordS (r := 3) (o := 8 * t) (v := ebS t 24) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩) rfl (val t ht)
  · rw [ite_eq_right (of_decide_eq_false cnd)]; exact H1
  · exact W1.wordS (r := 3) (o := 8 * t) (v := ebS t 24) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩) rfl (val t ht)

/-- **The weights go to the power basis.** -/
theorem ps_loop (hp : Placed Rows.layerCode k) (he : LEntry c) (I : PsIn lines sp' pf' pv σc c bl tb w Q p u s) (R : LRun c lines bl sp' pf' pv σc s.data) : ∀ m i, m + 1 + i = 1600 → ∀ st, PsAt k c lines bl sp' pf' pv σc tb w Q p s 2274 i st →
    Eventually (step1 Host.exe) (PsAt k c lines bl sp' pf' pv σc tb w Q p s 2309 1600) st := by
  intro m
  induction m with
  | zero =>
    intro i hi st P
    obtain rfl : i = 1599 := by omega
    exact ps_step hp he I R (by decide) P
  | succ m ih =>
    intro i hi st P
    refine (ps_step hp he I R (by omega) P).bind fun st' P ↦ ?_
    rw [ite_eq_right (by omega)] at P
    exact ih (i + 1) (by omega) st' P

/-- **The first `i` groups' weights are in the power basis.** -/
structure GsAt (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (tb : Nat → Nat → Limbs) (w : Nat → E) (N : Nat) (Q p : BitVec 64) (s : MachineState) (j i : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc j st
  ke : Ke c [.rbx, .r12, .r15] [(0, 16), (11472, 11496)] (fun _ ↦ False) (InRange p (24 * N)) σc σc s st
  rdx : reg st.data .rdx = BitVec.ofNat 64 i
  rax : reg st.data .rax = Q + 16#64
  rcx : reg st.data .rcx = 147456#64
  out : Arr 8 st.data.dmem p (3 * i) (pbF tb w)

/-- What the loop over the groups reads: the tables at `Q`, `N` weights at `u`. -/
structure GsIn (c : LCall) (bl : List Region) (tb : Nat → Nat → Limbs) (w : Nat → E) (N : Nat) (Q p u : BitVec 64) (s : MachineState) : Prop where
  memQ : (Q, 147456) ∈ bl
  memP : (p, 24 * N) ∈ bl
  memU : (u, 24 * N) ∈ bl
  neQ : (p, 24 * N) ≠ (Q, 147456)
  neU : p ≠ u
  tab : Layer.RoundAdd.WordsAt s.data.dmem Q (3 * 256 * 24) fun n ↦ (tb (n / 768) (n % 768 / 3) (n % 3)).toNat
  els : ∀ i < N, ElemAt s.data.dmem (u + BitVec.ofNat 64 (24 * i)) (w i)
  rbx : reg s.data .rbx = u
  r12 : reg s.data .r12 = BitVec.ofNat 64 N
  r15 : reg s.data .r15 = p

theorem gs_step (hp : Placed Rows.layerCode k) (he : LEntry c) (I : GsIn c bl tb w N Q p u s) (R : LRun c lines bl sp' pf' pv σc s.data) (hi : i < N) (P : GsAt k c lines bl sp' pf' pv σc tb w N Q p s 2341 i st) :
    Eventually (step1 Host.exe) (GsAt k c lines bl sp' pf' pv σc tb w N Q p s (if i + 1 = N then 2376 else 2341) (i + 1)) st := by
  have H := P.at_
  have hQr := H.run.block_reg he I.memQ
  have hPr := H.run.block_reg he I.memP
  have hUr := H.run.block_reg he I.memU
  have hnP : NoWrap p (24 * N) := hPr.2.2.1
  have hnU : NoWrap u (24 * N) := hUr.2.2.1
  have hN : 24 * N ≤ 2 ^ 64 := by unfold NoWrap at hnP; omega
  have neU : (p, 24 * N) ≠ (u, 24 * N) := fun e ↦ I.neU (congrArg Prod.fst e)
  have keep : ∀ {b : Region}, b ∈ bl → (p, 24 * N) ≠ b → ∀ q, InRange b.1 b.2 q → st.data.dmem.get? q = s.data.dmem.get? q := fun hb hne q hq ↦ R.block_keep he hb P.ke.lst hq id (R.blk_off he I.memP hb hne hq)
  have ht : Layer.RoundAdd.WordsAt st.data.dmem Q (3 * 256 * 24) fun n ↦ (tb (n / 768) (n % 768 / 3) (n % 3)).toNat := ⟨I.tab.1, fun j hj ↦ (I.tab.2 j hj).of_agree fun t ht ↦ by
    rw [Prove.add_add_ofNat]; exact keep I.memQ I.neQ _ (inRange_of_lt _ (by show _ < 147456; omega))⟩
  have hx : ElemAt st.data.dmem (u + BitVec.ofNat 64 (24 * i)) (w i) := elemSame (X := InRange u (24 * N)) (keep I.memU neU) (I.els i hi) fun t ht ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
  have hu : ∀ q, InRange (u + BitVec.ofNat 64 (24 * i)) 24 q → InRange u (24 * N) q := fun q hq ↦ inRange_sub hq (by omega)
  have hpi : ∀ q, InRange (p + BitVec.ofNat 64 (24 * i)) 24 q → InRange p (24 * N) q := fun q hq ↦ inRange_sub hq (by omega)
  have nu : NoWrap (u + BitVec.ofNat 64 (24 * i)) 24 := by unfold NoWrap at hnU ⊢; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have np : NoWrap (p + BitVec.ofNat 64 (24 * i)) 24 := by unfold NoWrap at hnP ⊢; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have ru : Reg1 c.dc st.data (u + BitVec.ofNat 64 (24 * i), 24) := (Sub.refl (u, 24 * N)).reg he H.run I.memU (by decide) (by show _ ≤ 24 * N; omega)
  have rp : Reg1 c.dc st.data (p + BitVec.ofNat 64 (24 * i), 24) := (Sub.refl (p, 24 * N)).reg he H.run I.memP (by decide) (by show _ ≤ 24 * N; omega)
  have aQ : Apart (p + BitVec.ofNat 64 (24 * i)) 24 Q 147456 := (apart_of_off np hQr.2.2.1 (by decide) (show 0 < 147456 by decide) fun q h1 h2 ↦ H.run.blk_off he I.memP I.memQ I.neQ h2 (hpi q h1)).symm
  have au : Apart (p + BitVec.ofNat 64 (24 * i)) 24 (u + BitVec.ofNat 64 (24 * i)) 24 := (apart_of_off np nu (by decide) (by decide) fun q h1 h2 ↦ H.run.blk_off he I.memP I.memU neU (hu q h2) (hpi q h1)).symm
  have hv := eb_env (c := c) (Q := Q) (vs := fun _ ↦ 0) (o := p + BitVec.ofNat 64 (24 * i)) hx
  have e1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add ..).symm
  have val := fun t h3 ↦ eb_val (t := t) hv ht h3
  have r15 : reg st.data .r15 = p := (P.ke.regs .r15 (by simp)).trans I.r15
  have rbx : reg st.data .rbx = u := (P.ke.regs .rbx (by simp)).trans I.rbx
  have a15 : (Sym.reg .r15).eval (VEnv st.data c.dc [(Q, 147456), (u + BitVec.ofNat 64 (24 * i), 24), (p + BitVec.ofNat 64 (24 * i), 24)] [1, 2] fun _ ↦ 0) = p := r15
  have abx : (Sym.reg .rbx).eval (VEnv st.data c.dc [(Q, 147456), (u + BitVec.ofNat 64 (24 * i), 24), (p + BitVec.ofNat 64 (24 * i), 24)] [1, 2] fun _ ↦ 0) = u := rbx
  refine H.goW hp he [(Q, 147456), (u + BitVec.ofNat 64 (24 * i), 24), (p + BitVec.ofNat 64 (24 * i), 24)] (fun _ ↦ 0) (known := [(.rax, .ptr 1 16), (.rcx, .lit 147456)]) okgb ⟨rfl, rfl, rfl, trivial⟩ rfl ⟨hQr, ru, rp, trivial⟩ (ap_three aQ au)
    ⟨P.rax, P.rcx, trivial⟩ trivial ⟨(elA_ap (r := .rdx) (i := i) a15 P.rdx).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm, (elA_ap (r := .rdx) (i := i) abx P.rdx).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm, trivial⟩ trivial
    ⟨frAl_ok he, Cfg.allOf_of_forall (ebI_lt hv)⟩ trivial ⟨fun q hq ↦ .inr ⟨_, I.memP, hpi q (heap1 rfl rfl hq)⟩, fun q hq ↦ .inr ⟨_, I.memP, hpi q (heap1 rfl rfl hq)⟩, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, fun st1 H1 W1 ↦ ?_, trivial⟩
  all_goals
    have cnd := W1.conds (gbC, _) (List.mem_singleton_self _)
    have hc : gbC.eval (VEnv st.data c.dc [(Q, 147456), (u + BitVec.ofNat 64 (24 * i), 24), (p + BitVec.ofNat 64 (24 * i), 24)] [1, 2] fun _ ↦ 0) = !decide (i + 1 = N) := by
      rw [gbC, ev_not, ev_cmp, ev_bin, ev_reg, ev_reg, env_reg, env_reg, P.rdx, (P.ke.regs .r12 (by simp)).trans I.r12, ev_lit, ProverX64V3Clmul.Trace.add_apply, e1, ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega)]
    have cnd := hc.symm.trans cnd
    have K := W1.kd (rs := [.rbx, .r12, .r15]) (dr := [(0, 16), (11472, 11496)]) (D := InRange (p + BitVec.ofNat 64 (24 * i)) 24) rfl (by simp [toGb, same]) (by simp [toGb]) fun q hq ↦ heap1 rfl rfl hq
    refine .done _ ⟨?_, P.ke.tt (K.mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) hpi), W1.reg (v := .bin .add .W64 (.reg .rdx) (.lit 1)) (by simp [toGb]) (by rw [ev_bin, ev_reg, env_reg, P.rdx, ev_lit, ProverX64V3Clmul.Trace.add_apply, e1]), W1.reg (v := .ptr 1 16) (by simp [toGb]) rfl,
      W1.reg (v := .lit 147456) (by simp [toGb]) rfl, ps_next he H.run I.memP (by omega) K P.out fun t ht ↦ ?_⟩
  · rw [ite_eq_right (by simpa using cnd)]; exact H1
  · exact W1.wordS (r := 3) (o := 8 * t) (v := ebS t 24) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩) rfl (val t ht)
  · rw [ite_eq_left (by simpa using cnd)]; exact H1
  · exact W1.wordS (r := 3) (o := 8 * t) (v := ebS t 24) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩) rfl (val t ht)

/-- **The groups' weights go to the power basis.** -/
theorem gs_loop (hp : Placed Rows.layerCode k) (he : LEntry c) (I : GsIn c bl tb w N Q p u s) (R : LRun c lines bl sp' pf' pv σc s.data) : ∀ m i, m + 1 + i = N → ∀ st, GsAt k c lines bl sp' pf' pv σc tb w N Q p s 2341 i st →
    Eventually (step1 Host.exe) (GsAt k c lines bl sp' pf' pv σc tb w N Q p s 2376 N) st := by
  intro m
  induction m with
  | zero =>
    intro i hi st P
    obtain rfl : N = i + 1 := by omega
    have := gs_step hp he I R (by omega) P
    rwa [ite_eq_left rfl] at this
  | succ m ih =>
    intro i hi st P
    refine (gs_step hp he I R (by omega) P).bind fun st' P ↦ ?_
    rw [ite_eq_right (by omega)] at P
    exact ih (i + 1) (by omega) st' P

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.ps_loop
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.gs_loop
