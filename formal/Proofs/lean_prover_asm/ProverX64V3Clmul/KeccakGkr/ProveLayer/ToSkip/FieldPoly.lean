module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Field
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Lookup
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldEq
import ProverAsm.Heavy

/-!
# `to_poly` of an element in registers (x86-64)

`poly_run`: from `1716`, an element in three registers, to `1993`: its polynomial by the 24 tables in three registers, and the long division's numbers in the frame.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192 mul)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Protocol.Compile

set_option Elab.async false

public section

/-! ## The lookups -/

theorem byte_ap (x : BitVec 64) {r : Nat} : (x >>> r).toNat &&& 0xff = x.toNat / 2 ^ r % 256 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

section
variable [Kraken.Labels] {env : Env} {f : F192} {tb : Nat → Nat → Limbs}

/-- Byte `j` of the element. -/
@[expose] def byF (f : F192) (j : Nat) : Nat := (toLimbs f (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff

omit [Kraken.Labels] in
theorem byF_lt (f : F192) (j : Nat) : byF f j < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)

theorem tpR_ev (h0 : env.regs .rbx = f.c0) (h1 : env.regs .rcx = f.c1) (h2 : env.regs .rax = f.c2) {j : Nat} (hj : j < 24) : (tpR j).eval env = toLimbs f (j / 8) := by
  unfold tpR
  split
  · rw [show j / 8 = 0 by omega]; exact h0
  · split
    · rw [show j / 8 = 1 by omega]; exact h1
    · rw [show j / 8 = 2 by omega]; exact h2

omit [Kraken.Labels] in
theorem tpZ_ap (x : BitVec 64) : ((UnOp.zext .W8).apply .W32 x).toNat = x.toNat % 256 ∧ ((UnOp.zext .W8).apply .W32 ((UnOp.bytes 1 1).apply .W64 x)).toNat = x.toNat / 2 ^ 8 % 256 ∧
    ((UnOp.zext .W8).apply .W32 (BinOp.apply .shr .W32 (UnOp.trunc.apply .W32 x) (BitVec.ofNat 64 16))).toNat = x.toNat / 2 ^ 16 % 256 ∧ (BinOp.apply .shr .W32 (UnOp.trunc.apply .W32 x) (BitVec.ofNat 64 24)).toNat = x.toNat / 2 ^ 24 % 256 ∧
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 56)).toNat = x.toNat / 2 ^ 56 % 256 := by
  have h := x.isLt
  have sh : ∀ r < 32, (BinOp.apply .shr .W32 (UnOp.trunc.apply .W32 x) (BitVec.ofNat 64 r)).toNat = x.toNat % 2 ^ 32 / 2 ^ r := fun r hr ↦ by
    have hc : shiftCount .W32 (BitVec.ofNat 64 r) = r := (by decide : ∀ r < 32, shiftCount .W32 (BitVec.ofNat 64 r) = r) r hr
    have hd : x.toNat % 2 ^ 32 / 2 ^ r ≤ x.toNat % 2 ^ 32 := Nat.div_le_self ..
    simp only [BinOp.apply, UnOp.apply, hc, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.toNat_setWidth]
    show ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x))) >>> r).toNat % 2 ^ 64 = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, show x.toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = x.toNat % 2 ^ 32 by omega]
    generalize x.toNat % 2 ^ 32 / 2 ^ r = y at hd ⊢
    omega
  refine ⟨zext8_toNat x, ?_, ?_, ?_, ?_⟩
  · rw [zext8_toNat]
    show (Sym.bytesOf x 1 1).toNat % 256 = _
    unfold Sym.bytesOf
    simp
  · rw [zext8_toNat, sh 16 (by decide)]
    omega
  · rw [sh 24 (by decide)]
    omega
  · have := shr_lit x (j := 7) (by decide)
    rw [show 256 * (7 / 32) + 8 * (7 % 8) = 56 from rfl] at this
    rw [this, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 8 * (7 % 8) = 56 from rfl]
    omega

theorem tpZ_val (h0 : env.regs .rbx = f.c0) (h1 : env.regs .rcx = f.c1) (h2 : env.regs .rax = f.c2) {j : Nat} (hj : j < 24) : ((tpZ j).eval env).toNat = byF f j := by
  have hR := tpR_ev h0 h1 h2 hj
  obtain ⟨a0, a1, a2, a3, a7⟩ := tpZ_ap (toLimbs f (j / 8))
  rw [byF, byte_ap]
  unfold tpZ
  split
  · rename_i h; rw [h]; show ((UnOp.zext .W8).apply .W32 ((tpR j).eval env)).toNat = _; rw [hR, a0]; simp
  split
  · rename_i h; rw [h]; show ((UnOp.zext .W8).apply .W32 ((UnOp.bytes 1 1).apply .W64 ((tpR j).eval env))).toNat = _; rw [hR, a1]
  split
  · rename_i h; rw [h]; show ((UnOp.zext .W8).apply .W32 (BinOp.apply .shr .W32 (UnOp.trunc.apply .W32 ((tpR j).eval env)) (BitVec.ofNat 64 16))).toNat = _; rw [hR, a2]
  split
  · rename_i h; rw [h]; show (BinOp.apply .shr .W32 (UnOp.trunc.apply .W32 ((tpR j).eval env)) (BitVec.ofNat 64 24)).toNat = _; rw [hR, a3]
  split
  · rename_i h; rw [h]; show (BinOp.apply .shr .W64 ((tpR j).eval env) (BitVec.ofNat 64 56)).toNat = _; rw [hR, a7]
  · show ((UnOp.zext .W8).apply .W32 (BinOp.apply .shr .W64 ((tpR j).eval env) (BitVec.ofNat 64 (8 * (j % 8))))).toNat = _
    have := shr_lit (toLimbs f (j / 8)) (j := j % 8) (by omega)
    rw [show j % 8 / 32 = 0 by omega, show 256 * 0 + 8 * (j % 8 % 8) = 8 * (j % 8) by omega] at this
    rw [hR, this, zext8_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show j % 8 % 8 = j % 8 by omega]

/-- **A lookup.** -/
theorem tpL_val (h0 : env.regs .rbx = f.c0) (h1 : env.regs .rcx = f.c1) (h2 : env.regs .rax = f.c2) (ht : Layer.RoundAdd.WordsAt env.mem0 (env.base 1) (3 * 256 * 24) fun n ↦ (tb (n / 768) (n % 768 / 3) (n % 3)).toNat)
    {t j : Nat} (h3 : t < 3) (hj : j < 24) : (tpL t j).eval env = tb j (byF f j) t := by
  have hz := tpZ_val h0 h1 h2 hj
  have hb := byF_lt f j
  have hidx : ((Sym.bin .mul .W64 (tpI j) (.lit 8)).eval env).toNat = 24 * byF f j := by
    rw [← hz]; exact (ProveLayer.tri_toNat (by rw [hz]; exact hb)).2
  have hw := ht.2 (768 * j + 3 * byF f j + t) (by omega)
  dsimp only at hw
  rw [show (768 * j + 3 * byF f j + t) / 768 = j by omega, show (768 * j + 3 * byF f j + t) % 768 / 3 = byF f j by omega, show (768 * j + 3 * byF f j + t) % 3 = t by omega,
    show 8 * (768 * j + 3 * byF f j + t) = 6144 * j + 8 * t + 24 * byF f j by omega] at hw
  show env.load 1 (6144 * j + 8 * t + ((Sym.bin .mul .W64 (tpI j) (.lit 8)).eval env).toNat) 8 = _
  rw [hidx]
  exact KeccakF.load_of_wordAt (Round.word_kw hw)

theorem tpI_lt (h0 : env.regs .rbx = f.c0) (h1 : env.regs .rcx = f.c1) (h2 : env.regs .rax = f.c2) {j : Nat} (hj : j < 24) : ((tpI j).eval env).toNat < 766 := by
  have hz := tpZ_val h0 h1 h2 hj
  have hb := byF_lt f j
  have := (ProveLayer.tri_toNat (a := (tpZ j).eval env) (by rw [hz]; exact hb)).1
  show (BinOp.apply .add .W64 ((tpZ j).eval env) (BinOp.apply .mul .W64 ((tpZ j).eval env) (BitVec.ofNat 64 2))).toNat < 766
  rw [this, hz]; omega

/-- **The code's 24 lookups** are `to_poly`'s. -/
theorem tpX_val (h0 : env.regs .rbx = f.c0) (h1 : env.regs .rcx = f.c1) (h2 : env.regs .rax = f.c2) (ht : Layer.RoundAdd.WordsAt env.mem0 (env.base 1) (3 * 256 * 24) fun n ↦ (tb (n / 768) (n % 768 / 3) (n % 3)).toNat)
    {t : Nat} (h3 : t < 3) : (tpX t).eval env = PowerBasis.toPoly tb f t := by
  have L := fun j (hj : j < 24) ↦ tpL_val h0 h1 h2 ht h3 hj
  have R : PowerBasis.toPoly tb f t = (List.range 24).foldl (fun a j ↦ a ^^^ tb j (byF f j) t) 0#64 := by
    unfold PowerBasis.toPoly
    generalize List.range 24 = l
    generalize hz : (fun _ ↦ 0#64 : Limbs) = z
    rw [show 0#64 = z t by rw [← hz]]
    clear hz
    induction l generalizing z with
    | nil => rfl
    | cons j l ih => rw [List.foldl_cons, List.foldl_cons, ih]; rfl
  rw [R]
  simp only [tpX, tp12, tp3, xS, ev_bin, xor_ap, Nat.zero_add, Nat.reduceAdd]
  rw [L 0 (by decide), L 1 (by decide), L 2 (by decide), L 3 (by decide), L 4 (by decide), L 5 (by decide), L 6 (by decide), L 7 (by decide), L 8 (by decide), L 9 (by decide), L 10 (by decide), L 11 (by decide), L 12 (by decide), L 13 (by decide),
    L 14 (by decide), L 15 (by decide), L 16 (by decide), L 17 (by decide), L 18 (by decide), L 19 (by decide), L 20 (by decide), L 21 (by decide), L 22 (by decide), L 23 (by decide)]
  simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil, BitVec.zero_xor]
  ac_rfl

end

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {f : F192} {tb : Nat → Nat → Limbs} {Q : BitVec 64}

/-- **The element's polynomial**, and the long division's start. -/
theorem poly_run (hp : Placed Rows.layerCode k) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc 1716 st) (hQ : (Q, 147456) ∈ bl) (rbx : reg st.data .rbx = f.c0) (rcx : reg st.data .rcx = f.c1) (rax : reg st.data .rax = f.c2)
    (hw : WordAt st.data.dmem (c.l + BitVec.ofNat 64 112) 8 Q.toNat) (ht : Layer.RoundAdd.WordsAt st.data.dmem Q (3 * 256 * 24) fun n ↦ (tb (n / 768) (n % 768 / 3) (n % 3)).toNat) {x15 x13 : BitVec 64}
    (w15 : WordAt st.data.dmem (c.l + BitVec.ofNat 64 576) 8 x15.toNat) (w13 : WordAt st.data.dmem (c.l + BitVec.ofNat 64 336) 8 x13.toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 1993 st' ∧ Ke c [] [(0, 16), (5328, 5352), (11472, 11528)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st' ∧ reg st'.data .r15 = x15 ∧ reg st'.data .r13 = x13 ∧
      reg st'.data .rcx = 385#64 ∧ reg st'.data .rax = 1#64 ∧ (reg st'.data .r14 = PowerBasis.toPoly tb f 0 ∧ reg st'.data .r12 = PowerBasis.toPoly tb f 1 ∧ reg st'.data .rbx = PowerBasis.toPoly tb f 2) ∧
      XmmAt st'.data .mm0 (PowerBasis.toPoly tb f 0) (PowerBasis.toPoly tb f 1) ∧ Arr 8 st'.data.dmem (c.l + BitVec.ofNat 64 11472) 7 (fun n ↦ if n = 6 then 1 else 0) ∧ Arr 8 st'.data.dmem (c.l + BitVec.ofNat 64 5328) 3 fun _ ↦ 0) st := by
  have hr := H.run.block_reg he hQ
  have X := fun t ht3 ↦ tpX_val (env := VEnv st.data c.dc [(Q, 147456)] [1] fun _ ↦ 0) (t := t) rbx rcx rax ht ht3
  have hb : ∀ p ∈ (List.range 24).map (fun j ↦ (tpI j, 766)), (p.1.eval (VEnv st.data c.dc [(Q, 147456)] [1] fun _ ↦ 0)).toNat < p.2 := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact tpI_lt rbx rcx rax (List.mem_range.mp hj)
  have q0 : Q = Q + BitVec.ofInt 64 0 := (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm
  refine H.goW hp he [(Q, 147456)] (fun _ ↦ 0) (known := []) oktp ⟨rfl, trivial⟩ rfl ⟨hr, trivial⟩ (ap_one _ _) trivial ⟨?_, trivial⟩ trivial trivial ⟨al32_ok he, frAl_ok he, Cfg.allOf_of_forall hb⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ .done _ ⟨H1, W1.kd (rs := []) rfl (by simp) (by simp [toTp]) fun _ h ↦ heap0 rfl h, ?_⟩, trivial⟩
  · show WordAt _ _ 8 (Q + BitVec.ofInt 64 0).toNat
    rw [← q0]; exact hw
  have l0 := W1.lanes (T := toTp) (rg := [(.r14, tpX 0), (.r12, tpX 1), (.rbx, tpX 2)]) rfl (r := .mm0) (ls := [tpX 0, tpX 1]) (by simp)
  rw [List.map_cons, List.map_cons, X 0 (by decide), X 1 (by decide)] at l0
  have z := fun (o : Nat) (v : Nat) h ↦ W1.fw (T := toTp) (o := o) (v := .lit v) (x := BitVec.ofNat 64 v) h rfl
  refine ⟨W1.reg (v := lS 576) (by simp [toTp]) (load_ap (b := c.l) (sz := 74480) rfl w15), W1.reg (v := lS 336) (by simp [toTp]) (load_ap (b := c.l) (sz := 74480) rfl w13), W1.reg (v := .lit 385) (by simp [toTp]) rfl, W1.reg (v := .lit 1) (by simp [toTp]) rfl,
    ⟨(W1.nreg (T := toTp) rfl (r := .r14) (v := tpX 0) (by simp)).trans (X 0 (by decide)), (W1.nreg (T := toTp) rfl (r := .r12) (v := tpX 1) (by simp)).trans (X 1 (by decide)), (W1.nreg (T := toTp) rfl (r := .rbx) (v := tpX 2) (by simp)).trans (X 2 (by decide))⟩, l0, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have := z (11472 + 8 * n) (if n = 6 then 1 else 0) (List.mem_append_right _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩))
    rw [Prove.add_add_ofNat]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> decide)] at this
    exact this
  · rw [Prove.add_add_ofNat]
    exact z (5328 + 8 * n) 0 (List.mem_append_left _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩))

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.poly_run
