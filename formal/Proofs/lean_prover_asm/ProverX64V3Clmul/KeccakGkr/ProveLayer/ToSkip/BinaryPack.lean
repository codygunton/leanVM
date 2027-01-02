module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.BinaryWalks
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Basis
import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Keep
import ProverAsm.Heavy

/-!
# A pack's sum at the binary points (x86-64)

`pack_run`: one turn of the loop at `2055`, two Horner loops and two products: `(1 + h) a(s) + h b(s)` for the pack's two polynomials `a`, `b`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192 mul)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The two factors `g` and `h` of the products as the code holds them, and the reduction's table. -/
structure BvAt (d : MachineData) (g h : F192) : Prop where
  v1 : XmmAt d .mm1 g.c0 g.c1
  v2 : XmmAt d .mm2 g.c2 (g.c0 ^^^ g.c1)
  v3 : XmmAt d .mm3 h.c2 (h.c0 ^^^ h.c1)
  v4 : XmmAt d .mm4 (g.c0 ^^^ g.c2) (g.c1 ^^^ g.c2)
  v5 : XmmAt d .mm5 (h.c0 ^^^ h.c2) (h.c1 ^^^ h.c2)
  t : XmmAt d .mm15 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0) (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1)

/-- The elements' limbs in the variables from `100`. -/
def bE (H0 g H1 h s : F192) (j : Nat) : BitVec 64 := limb (match (j - 100) / 3 with | 0 => H0 | 1 => g | 2 => H1 | 3 => h | _ => s) ((j - 100) % 3)

/-- The words of the registers that the Horner loops keep, in the variables from `62`. -/
def bK (g h A : F192) (j : Nat) : BitVec 64 := [g.c0, g.c1, g.c2, g.c0 ^^^ g.c1, h.c2, h.c0 ^^^ h.c1, g.c0 ^^^ g.c2, g.c1 ^^^ g.c2, h.c0 ^^^ h.c2, h.c1 ^^^ h.c2, A.c0, A.c1].getD (j - 62) 0

end

public section

section
variable [Kraken.Labels] {m d : MachineData} {c : DispCtx} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {H0 g H1 h s : F192}

theorem bv_all (B : BvAt d g h) : AllOf (fun p ↦ Lanes (d.zmms.get512 p.1) (p.2.map (·.eval (VEnv m c rs ro (bE H0 g H1 h s) ret)))) bpV := by
  refine ⟨B.v1, ?_, ?_, ?_, ?_, B.t, trivial⟩ <;> simp only [List.map_cons, List.map_nil, ev_xV, env_var]
  · exact B.v2
  · exact B.v3
  · exact B.v4
  · exact B.v5

theorem bv_of (H : ∀ p ∈ bpV, Lanes (d.zmms.get512 p.1) (p.2.map (·.eval (VEnv m c rs ro (bE H0 g H1 h s) ret)))) : BvAt d g h := by
  have a2 := H (.mm2, [.var 105, xV 103 104]) (by simp [bpV])
  have a3 := H (.mm3, [.var 111, xV 109 110]) (by simp [bpV])
  have a4 := H (.mm4, [xV 103 105, xV 104 105]) (by simp [bpV])
  have a5 := H (.mm5, [xV 109 111, xV 110 111]) (by simp [bpV])
  simp only [List.map_cons, List.map_nil, ev_xV, env_var] at a2 a3 a4 a5
  exact ⟨H (.mm1, [.var 103, .var 104]) (by simp [bpV]), a2, a3, a4, a5, H (.mm15, tabS) (by simp [bpV])⟩

end

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {g h x : E} {l0 l1 : List E} {C : BitVec 64} {q : Nat}

omit [Host] in
/-- Elements in the run's blocks stay where the blocks do. -/
theorem els_keep {d d' : DataMem} (h : BlSame bl d d') {p : BitVec 64} {R : Region} (hR : R ∈ bl) {n : Nat} (hin : ∀ i < 24 * n, InRange R.1 R.2 (p + BitVec.ofNat 64 i)) {f : Nat → E} (E0 : ElemsAt d p n f) : ElemsAt d' p n f :=
  elemsSame h.sm E0 fun i hi ↦ ⟨R, hR, hin i hi⟩

/-- **A pack's sum.** -/
theorem pack_run (hp : Placed Rows.layerCode k) (he : LEntry c) (hq : q < 16) (h0 : l0.length = 47) (h1 : l1.length = 47) (H : AtL k c lines bl sp' pf' pv σc 2055 st) (rax : reg st.data .rax = BitVec.ofNat 64 q) (rcx : reg st.data .rcx = C)
    (B : BvAt st.data (toF g) (toF h)) (w0 : WordAt st.data.dmem (c.l + BitVec.ofNat 64 112) 8 (toF h).c0.toNat) (w1 : WordAt st.data.dmem (c.l + BitVec.ofNat 64 120) 8 (toF h).c1.toNat)
    (hs : ∀ p ∈ [(48, (toF x).c0), (56, (toF x).c1), (80, (toF x).c2), (88, (toF x).c0 ^^^ (toF x).c1), (176, (toF x).c0 ^^^ (toF x).c2), (184, (toF x).c1 ^^^ (toF x).c2)], WordAt st.data.dmem (c.l + BitVec.ofNat 64 p.1) 8 p.2.toNat)
    (hN : NoWrap C 19176) {R : Region} (hR : R ∈ bl) (hin : ∀ i < 19176, InRange R.1 R.2 (C + BitVec.ofNat 64 i)) (E0 : ElemsAt st.data.dmem C 47 fun i ↦ l0.getD i 0) (E1 : ElemsAt st.data.dmem (C + BitVec.ofNat 64 18048) 47 fun i ↦ l1.getD i 0) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc (if q = 15 then 2245 else 2055) st' ∧ Ke c [.r13, .r15] [(0, 16), (11472 + 24 * q, 11496 + 24 * q)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st' ∧
      reg st'.data .rax = BitVec.ofNat 64 (q + 1) ∧ reg st'.data .rcx = C + BitVec.ofNat 64 1128 ∧ BvAt st'.data (toF g) (toF h) ∧
      ElemAt st'.data.dmem (c.l + BitVec.ofNat 64 (11472 + 24 * q)) (g * polyEval l0 x + h * polyEval l1 x)) st := by
  have N0 : NoWrap C (24 * l0.length) := by rw [h0]; unfold NoWrap at hN ⊢; omega
  have N1 : NoWrap (C + BitVec.ofNat 64 18048) (24 * l1.length) := by rw [h1]; unfold NoWrap at hN ⊢; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  let Z : F192 := ⟨0, 0, 0⟩
  -- the operands come from the frame
  refine H.goW hp he [] (bE Z (toF g) Z (toF h) Z) (known := []) okb1 trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial (bv_all B) ⟨frAl_ok he, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun s1 H1 W1 ↦ ?_, trivial⟩
  have K1 := W1.kf (rs := [.rax, .rcx, .r13, .r15]) (by simp [toB1, same])
  have l := fun (r : RegMm) (ls : List Sym) h ↦ W1.lanes (T := toB1) (rg := []) rfl (r := r) (ls := ls) h
  have ld : ∀ {o : Nat} {y : BitVec 64}, WordAt st.data.dmem (c.l + BitVec.ofNat 64 o) 8 y.toNat → (lS o).eval (VEnv st.data c.dc [] [] (bE Z (toF g) Z (toF h) Z)) = y := fun {o y} h ↦ load_ap (b := c.l) (sz := 74480) rfl h
  have a13 := l .mm13 [lS 48, lS 56] (by simp)
  have a14 := l .mm14 [lS 80, lS 88] (by simp)
  have a0 := l .mm0 [lS 176, lS 184] (by simp)
  simp only [List.map_cons, List.map_nil] at a13 a14 a0
  rw [ld (hs (48, (toF x).c0) (by simp)), ld (hs (56, (toF x).c1) (by simp))] at a13
  rw [ld (hs (80, (toF x).c2) (by simp)), ld (hs (88, (toF x).c0 ^^^ (toF x).c1) (by simp))] at a14
  rw [ld (hs (176, (toF x).c0 ^^^ (toF x).c2) (by simp)), ld (hs (184, (toF x).c1 ^^^ (toF x).c2) (by simp))] at a0
  have B1 : BvAt s1.data (toF g) (toF h) := bv_of fun p hp ↦ W1.lanes (T := toB1) (rg := []) rfl (List.mem_append_right _ hp)
  have E0' := els_keep (K1.blk he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) hR (fun i hi ↦ hin i (by omega)) E0
  have hin1 : ∀ i < 24 * 47, InRange R.1 R.2 (C + BitVec.ofNat 64 18048 + BitVec.ofNat 64 i) := fun i hi ↦ by rw [Prove.add_add_ofNat]; exact hin _ (by omega)
  have E1' := els_keep (K1.blk he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) hR hin1 E1
  have V2 : L2.keepsV s1.data (bK (toF g) (toF h) Z) := fun p hp ↦ by
    have : p ∈ [(RegMm.mm1, 0), (.mm2, 1), (.mm3, 2), (.mm4, 3), (.mm5, 4)] := by simpa [L2, List.zipIdx] using hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact B1.v1
    · exact B1.v2
    · exact B1.v3
    · exact B1.v4
    · exact B1.v5
  have bv : ∀ {L : HL} {d : MachineData} {A : F192}, L.keepsV d (bK (toF g) (toF h) A) → (∀ p ∈ [(RegMm.mm1, 0), (.mm2, 1), (.mm3, 2), (.mm4, 3), (.mm5, 4)], p ∈ L.xv.zipIdx) →
      XmmAt d .mm15 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0) (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1) → BvAt d (toF g) (toF h) := fun V s t ↦
    ⟨V _ (s (.mm1, 0) (by simp)), V _ (s (.mm2, 1) (by simp)), V _ (s (.mm3, 2) (by simp)), V _ (s (.mm4, 3) (by simp)), V _ (s (.mm5, 4) (by simp)), t⟩
  -- the first Horner loop
  refine HL.loop (v := bK (toF g) (toF h) Z) (b := C) (p := C) (s := x) (l := l0) hp L2_ok (by decide) (by omega) (by rw [h0]; decide) N0 ?_ 46 (by omega) ?_ H1.pc ((K1.regs .rcx (by simp)).trans rcx) (W1.reg (r := .rsi) (v := .lit 1128) (by simp [toB1]) rfl) ?_
    ⟨a13, a14, a0, B1.t⟩ V2 fun s2 pc2 b2 A2 F2 V2' m2 d2 k2 ↦ ?_
  · rfl
  · rw [h0]; exact E0'
  · rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨l .mm6 [.lit 0, .lit 0] (by simp), W1.reg (r := .rdx) (v := .lit 0) (by simp [toB1]) rfl⟩
  obtain ⟨H2, K2⟩ := H1.quiet he m2 (k2 .rsp (by simp [L2])) (k2 .rbp (by simp [L2])) d2 pc2 (rs := [.rax, .r13, .r15]) fun r h ↦ k2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> simp [L2])
  have B2 := bv V2' (by simp [L2, List.zipIdx]) F2.t
  -- between the loops
  set A := toF (polyEval l0 x) with hA
  refine H2.goW hp he [] (bE A (toF g) Z (toF h) (toF x)) (known := []) okb2 trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial ⟨A2.1, F2.v0, ?_, ?_, bv_all B2⟩ trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun s3 H3 W3 ↦ ?_, trivial⟩
  · simp only [List.map_cons, List.map_nil, ev_xV, env_var]; exact F2.v1
  · simp only [List.map_cons, List.map_nil, ev_xV, env_var]; exact F2.v2
  have K3 := W3.kf (rs := [.rax, .rcx, .rdx, .r13, .r15]) (by simp [toB2, same])
  have l' := fun (r : RegMm) (ls : List Sym) h ↦ W3.lanes (T := toB2) (rg := []) rfl (r := r) (ls := ls) h
  have b14 := l' .mm14 [.var 114, xV 112 113] (by simp [b2V])
  have b0 := l' .mm0 [xV 112 114, xV 113 114] (by simp [b2V])
  simp only [List.map_cons, List.map_nil, ev_xV, env_var] at b14 b0
  have B3 : BvAt s3.data (toF g) (toF h) := bv_of fun p hp ↦ W3.lanes (T := toB2) (rg := []) rfl (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
  have V3 : L3.keepsV s3.data (bK (toF g) (toF h) A) := fun p hp ↦ by
    have : p ∈ [(RegMm.mm1, 0), (.mm2, 1), (.mm3, 2), (.mm4, 3), (.mm5, 4), (.mm6, 5)] := by simpa [L3, List.zipIdx] using hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact B3.v1
    · exact B3.v2
    · exact B3.v3
    · exact B3.v4
    · exact B3.v5
    · exact l' .mm6 [.var 100, .var 101] (by simp [b2V])
  -- the second Horner loop
  refine HL.loop (v := bK (toF g) (toF h) A) (b := C) (p := C + BitVec.ofNat 64 18048) (s := x) (l := l1) hp L3_ok (by decide) (by omega) (by rw [h1]; decide) N1 ?_ 46 (by omega) ?_ H3.pc ((K3.regs .rcx (by simp)).trans b2) (W3.reg (r := .rdi) (v := .lit 19168) (by simp [toB2]) rfl) ?_
    ⟨l' .mm13 [.var 112, .var 113] (by simp [b2V]), b14, b0, B3.t⟩ V3 fun s4 pc4 b4 A4 F4 V4 m4 d4 k4 ↦ ?_
  · show C + 18064#64 = C + 18048#64 + 16#64
    bv_omega
  · rw [h1]
    exact els_keep (K3.blk he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) hR hin1 (by rw [m2]; exact E1')
  · rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨l' .mm7 [.lit 0, .lit 0] (by simp), W3.reg (r := .rsi) (v := .lit 0) (by simp [toB2]) rfl⟩
  obtain ⟨H4, K4⟩ := H3.quiet he m4 (k4 .rsp (by simp [L3])) (k4 .rbp (by simp [L3])) d4 pc4 (rs := [.rax, .rdx, .r13, .r15]) fun r h ↦ k4 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp [L3])
  have B4 := bv V4 (by simp [L3, List.zipIdx]) F4.t
  set A' := toF (polyEval l1 x) with hA'
  have K14 : Ke c [.rax, .r13, .r15] [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st s4 := (((K1.mono (fun r h ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> simp) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h).tt K2).tt (K3.mono (fun r h ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> simp) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h)).tt
    (K4.mono (fun r h ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> simp) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h)
  have w : ∀ {o : Nat} {y : BitVec 64}, 16 ≤ o → o + 8 ≤ 74480 → WordAt st.data.dmem (c.l + BitVec.ofNat 64 o) 8 y.toNat → WordAt s4.data.dmem (c.l + BitVec.ofNat 64 o) 8 y.toNat := fun h1 h2 h ↦ h.of_agree fun t ht ↦ by
    rw [Prove.add_add_ofNat]
    exact K14.lst.frame _ (by omega) fun ab hab hin ↦ by obtain rfl := List.mem_singleton.mp hab; dsimp only at hin; omega
  -- the two products
  have hw := walkOk.ex (List.all_eq_true.mp okb3 q (List.mem_range.mpr hq))
  have x7 : XmmAt s4.data .mm7 A'.c0 A'.c1 := A4.1
  have x6 : XmmAt s4.data .mm6 A.c0 A.c1 := V4 (.mm6, 5) (by simp [L3, List.zipIdx])
  have rdx : reg s4.data .rdx = A.c2 := (k4 .rdx (by simp [L3])).trans ((K3.regs .rdx (by simp)).trans A2.2)
  refine H4.goW hp he [] (bE A (toF g) A' (toF h) (toF x)) (known := [(.rax, .lit q), (.rdx, .var 102), (.rsi, .var 108)]) hw trivial (by simp only [List.all_cons, List.all_nil, Bool.and_true, To.body, toB3, decide_true]) trivial (fun _ _ _ _ h ↦ by cases h)
    ⟨(K14.regs .rax (by simp)).trans rax, rdx, A4.2, trivial⟩ ⟨w (by decide) (by decide) w0, w (by decide) (by decide) w1, trivial⟩ trivial ⟨x6, x7, bv_all B4⟩ ⟨frAl_ok he, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun s5 H5 W5 ↦ .done _ ⟨H5, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩
  · exact ((K14.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by simp) (fun _ h ↦ h) fun _ h ↦ h)).tt (W5.kd (rs := [.r13, .r15]) rfl (by simp [toB3, same]) (by simp [toB3]) fun _ h ↦ heap0 rfl h)
  · exact W5.reg (v := .lit (q + 1)) (by simp [toB3]) rfl
  · refine W5.reg (v := .bin .add .W64 (.lit 1128) (.reg .rcx)) (by simp [toB3]) ?_
    rw [ev_bin, ev_lit, ev_reg, env_reg, show reg s4.data .rcx = C from b4, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm]
  · exact bv_of fun p hp ↦ W5.lanes (T := toB3 q) (rg := []) rfl hp
  · have hv : ∀ p ∈ atB, p.1.eval (VEnv s4.data c.dc [] [] (bE A (toF g) A' (toF h) (toF x))) = xorN (limbN fun j ↦ match j with | 0 => A | 1 => toF g | 2 => A' | 3 => toF h | _ => toF x) p.2 := fun p hp ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj := List.mem_range.mp hj
      interval_cases j <;> exact (BitVec.xor_zero).symm
    have hb : ∀ t < 3, WordAt s5.data.dmem (c.l + BitVec.ofNat 64 (11472 + 24 * q + 8 * t)) 8 (limb (toF (g * polyEval l0 x + h * polyEval l1 x)) t).toNat := fun t ht ↦ by
      refine W5.fw (T := toB3 q) (v := b3W t) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩) ?_
      refine (Round.isLimb_sound hv ht (List.all_eq_true.mp b3W_ok t (List.mem_range.mpr ht))).trans ?_
      have e1 := toF_step (polyEval l0 x) g (polyEval l1 x * h)
      have e2 := toF_step (polyEval l1 x) h 0
      rw [add_zero] at e2
      rw [e2, mul_comm (polyEval l0 x) g, mul_comm (polyEval l1 x) h] at e1
      rw [e1]
      show limb ((mul (sumE _ [0]) (sumE _ [1])).add ((mul (sumE _ [2]) (sumE _ [3])).add _)) t = _
      rw [sumE_one, sumE_one, sumE_one, sumE_one]
      rfl
    exact elem_frame.mpr ⟨hb 0 (by decide), hb 1 (by decide), hb 2 (by decide)⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.pack_run
