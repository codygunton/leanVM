module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Value
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Times
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.BasisModel
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Groups
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Coef
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Times
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Groups
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunArr
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: the columns of `PowerBasis::new` before the elimination (x86-64)

- `kappa_run`: from the return of `calloc` (`1417`) to the loop over the powers (`1475`): the instance weights' sum;
- `powers_run`: from `1475` to `1530`: column `b` has the limbs of `s^b` and the unit `b`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192 mul)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverAsm.Model.KeccakGkr.Clmul (initColumns toLimbs unitL oneF)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

def lS (o : Nat) : Sym := .load 0 o 8
def xS (a b : Sym) : Sym := .bin .xor .W64 a b

/-- The sum of the instance weights: its limbs. -/
def kp0 : Sym := (xS (xS (xS (xS (xS (xS (xS (xS (lS 1664) (lS 1680)) (lS 1856)) (lS 848)) (lS 448)) (lS 256)) (lS 432)) (lS 816)) (xS (xS (xS (xS (xS (xS (xS (lS 272) (lS 208)) (lS 528)) (lS 752)) (lS 496)) (lS 720)) (lS 832)) (lS 1056)))
def kp1 : Sym := (xS (xS (xS (xS (xS (xS (xS (xS (lS 1672) (lS 1688)) (lS 1864)) (lS 856)) (lS 456)) (lS 264)) (lS 440)) (lS 824)) (xS (xS (xS (xS (xS (xS (xS (lS 280) (lS 216)) (lS 536)) (lS 760)) (lS 504)) (lS 728)) (lS 840)) (lS 1064)))
def kp2 : Sym := (xS (xS (lS 1016) (lS 480)) (xS (xS (.reg .r12) (xS (.reg .r13) (xS (lS 912) (xS (lS 1232) (xS (lS 328) (xS (lS 360) (lS 672))))))) (xS (lS 112) (xS (lS 864) (xS (lS 624) (xS (lS 944) (xS (lS 880) (xS (lS 1488) (lS 304)))))))))

/-- The reduction's table and the word `1` as the regions `1` and `2`. -/
def redW : List Write := [⟨1, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨1, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩, ⟨2, 0, 4, .lit 1⟩]
def redA : List (Sym × Nat × Int) := [(.label ".LCPI228_3", 1, 0), (.label ".LCPI228_33", 2, 0)]

def kpS : SState := withB [frAl, alignFact 1 16] (withV [] (vS [16, 4] [1, 2] [(.rsp, .ptr 0 16)] redW [] redA))
def toKp : To where
  stop := .at 1475
  regs := same [.r15] ++ [(.rax, .lit 0), (.rbx, .reg .rax), (.rcx, .lit 0), (.rdx, .lit 0), (.r13, kp2)]
  words := [(0, 24, .reg .r14), (0, 1664, kp0), (0, 1672, kp1)]
  fr := [(24, 32), (1664, 1680)]
  more := nrm [] [(.mm0, [.lit 0, .lit 0]), (.mm1, [.lit 1]), (.mm7, tabS), (.mm8, [lS 48, lS 56]), (.mm9, [lS 80, lS 88]), (.mm10, [lS 176, lS 184])]

/-- The element in the variables from `0`, the point in those from `3`. -/
def pwV : List (RegMm × List Sym) := [(.mm0, [.lit 0, .lit 0]), (.mm1, [.var 0, .var 1]), (.mm7, tabS), (.mm8, [.var 3, .var 4]), (.mm9, [.var 5, xV 3 4]), (.mm10, [xV 3 5, xV 4 5])]
def cAd : Sym := .bin .add .W64 (.reg .rbx) (.reg .rcx)
/-- The column at region `1`, its bit in word `t` of the powers. -/
def pwS (t : Nat) : SState := withB [] (withV pwV (vS [48] [] [(.rsp, .ptr 0 16), (.r15, .lit 1)] [] [] [(cAd, 1, 0), (.bin .add .W64 cAd (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 6)) (.lit 8)), 1, 8 * t)]))
def pwB : Sym := .bin .shl .W64 (.lit 1) (.un .trunc .W32 (.reg .rax))
def toPwA (t : Nat) : To where
  stop := .at 1488
  regs := same [.rbx, .r13, .rdx] ++ [(.r15, .lit 1), (.rax, .bin .add .W64 (.reg .rax) (.lit 1)), (.rcx, .bin .add .W64 (.lit 48) (.reg .rcx))]
  words := (1, 0, .var 0) :: (1, 8, .var 1) :: (1, 16, .reg .rdx) :: (List.range 3).map fun j ↦ (1, 24 + 8 * j, if j = t then pwB else .lit 0)
  hp := [(1, [(0, 48)])]
  more := nrm [] pwV

/-- The product by `s` in the loop over the powers. -/
def M1 : PM where
  i := 1488
  inR := [(.rdx, 2)]
  inV := [(.mm1, 0, 1)]
  s0 := .mm8
  s1 := .mm9
  s2 := .mm10
  tab := .mm7
  xr := [.rsp, .rbp, .rbx, .rax, .rcx, .r12, .r13, .r14, .r15]
  xv := [.mm0]
  outs := [([(.not (.cmp .eq .W64 (.reg .rcx) (.lit 9216)), true)], 1475), ([(.not (.cmp .eq .W64 (.reg .rcx) (.lit 9216)), false)], 1530)]
  outR := [(.rdx, 2)]
  outV := [(.mm1, 0, 1)]
/-- The leaves of a product's last walk, which differ in their ends only. -/
def PM.lvs (L : PM) (S : SState) : List Leaf := L.outs.map fun o ↦ ⟨o.1, S, .at o.2⟩

abbrev M1c : Cut2 := M1.cut 1508 [] [(.mm4, [.var 200, .var 201]), (.mm1, [.var 202, .var 203]), (.mm2, [.var 204, .var 205])]

end

public section

sym_walk kkp := run Rows.layerCode jumpTargets [1475, 10533] 1417 kpS
sym_walk kpw0 := run Rows.layerCode jumpTargets [1488] 1475 (pwS 0)
sym_walk kpw1 := run Rows.layerCode jumpTargets [1488] 1475 (pwS 1)
sym_walk kpw2 := run Rows.layerCode jumpTargets [1488] 1475 (pwS 2)
sym_walk krf1417 := run Rows.layerCode jumpTargets [] 1417 rf51
sym_walk kM1 := run Rows.layerCode jumpTargets [1475, 1508, 1530] M1.head.i M1.head.S
sym_walk kM1c := run Rows.layerCode jumpTargets [1475, 1508, 1530] M1c.i M1c.S

theorem okkp : ∃ lv, run Rows.layerCode jumpTargets [1475, 10533] 1417 kpS = some lv ∧ lv.all (fun lf ↦ deadLf nullD lf || [toKp].any (·.ok lf)) = true := ⟨_, kkp, by heavy_decide⟩
theorem okrf1417 : ∃ lv, run Rows.layerCode jumpTargets [] 1417 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10536 8].any (·.ok lf)) = true := ⟨_, krf1417, by heavy_decide⟩
theorem okpw {t : Nat} (ht : t < 3) : ∃ lv, run Rows.layerCode jumpTargets [1488] 1475 (pwS t) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPwA t].any (·.ok lf)) = true := by
  match t, ht with
  | 0, _ => exact ⟨_, kpw0, by heavy_decide⟩
  | 1, _ => exact ⟨_, kpw1, by heavy_decide⟩
  | 2, _ => exact ⟨_, kpw2, by heavy_decide⟩
theorem call1416 : (1416, some "calloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

/-- The checks of the product. -/
theorem M1_ok [Kraken.Labels] : M1.Ok Rows.layerCode jumpTargets [1475, 1508, 1530] := by
  have h : ((stepTab (fun i ↦ [(0, .v i)]) [] (mkσ M1c kM1.S0) HL.gs []).any fun e ↦ roStage [] HL.gs M1.xr M1.head M1c kM1.S0 [] e && (M1.lvs kM1c.S0).all (M1.leafOk e)) = true := by heavy_decide
  generalize stepTab _ _ _ _ _ = o at h
  cases o with
  | none => cases h
  | some e => exact ⟨rfl, rfl, by decide, M1c, M1.lvs kM1c.S0, e, .cons kM1 (Bool.and_eq_true_iff.mp h).1 .nil, kM1c, (Bool.and_eq_true_iff.mp h).2⟩

/-! ## The instance weights' sum -/

theorem c0_lm (x : E) : (toF x).c0 = lm x 0 := rfl
theorem c1_lm (x : E) : (toF x).c1 = lm x 1 := rfl
theorem c2_lm (x : E) : (toF x).c2 = lm x 2 := rfl

/-- The limbs of a sum of sixteen elements. -/
theorem lm_sum16 {l : List E} (h : l.length = 16) (t : Nat) : lm (LeanVM.Protocol.Verifier.sumE l) t = (List.range 16).foldl (fun acc i ↦ acc ^^^ lm (l.getD i 0) t) 0 := by
  match l, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => simp [LeanVM.Protocol.Verifier.sumE, lm_add, List.range, List.range.loop]

theorem length_mu (s : E) : (keccakInstanceWeights s).length = 16 := by
  unfold keccakInstanceWeights
  rw [List.length_map]
  rfl

theorem lm_kappa (s : E) (t : Nat) : lm (kappaOf s) t = (List.range 16).foldl (fun acc i ↦ acc ^^^ lm (muOf s i) t) 0 := lm_sum16 (length_mu s) t

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {i : Nat} {st : MachineState} {s : E}

omit [Host] in
/-- The word `1` of four bytes in the linked file. -/
theorem one_reg [Kraken.Labels] (he : LEntry c) {d : MachineData} (h : LRun c lines bl sp' pf' pv σc d) : Reg1 c.dc d (addrOf ".LCPI228_33", 4) ∧ WordAt d.dmem (addrOf ".LCPI228_33" + BitVec.ofNat 64 0) 4 1 := by
  have K := h.const he one_mem
  refine ⟨K.reg he (by decide), wordAt_of_digits (by decide) fun i hi ↦ ?_⟩
  rw [Prove.add_add_ofNat, Nat.zero_add]
  refine (K.bytes i hi).trans ?_
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

omit [Host] in
/-- The pointer that an allocation gave is not null. -/
theorem nn_rax [Kraken.Labels] {d : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64} (h : reg d .rax ≠ 0) :
    AllOf (fun p : SBool × Bool ↦ p.1.eval (VEnv d c.dc rs ro vs ret) ≠ p.2) nullD := by
  refine ⟨?_, trivial⟩
  simp only [ev_cmp, ev_bin, ev_reg, env_reg, ev_lit, and_self_ap]
  intro h'
  exact h (by simpa [CmpOp.apply, low] using h')

/-- **The instance weights' sum**, and the registers before the loop over the powers. -/
theorem kappa_run (hp : Placed Rows.layerCode k) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc 1417 st) (hne : reg st.data .rax ≠ 0) (r15 : reg st.data .r15 = 1#64)
    (mu : ∀ i < 12, SplitAt st.data.dmem (lf c.m0 (muSlots.getD i (0, 0)).1) (lf c.m0 (muSlots.getD i (0, 0)).2) (muOf s i)) (muL : ∀ i < 4, LowAt st.data.dmem (lf c.m0 (muLast.getD i 0)) (muOf s (12 + i)))
    (r13 : reg st.data .r13 = lm (muOf s 12) 2) (r12 : reg st.data .r12 = lm (muOf s 13) 2) (h14 : WordAt st.data.dmem (lf c.m0 464) 8 (lm (muOf s 14) 2).toNat) (h15 : WordAt st.data.dmem (lf c.m0 1000) 8 (lm (muOf s 15) 2).toNat)
    (hk : KarAt st.data.dmem (lf c.m0 32) (lf c.m0 64) (lf c.m0 160) s) {R : MachineState → Prop}
    (cont : ∀ st', AtL k c lines bl sp' pf' pv σc 1475 st' → Ke c [] [(0, 16), (24, 32), (1664, 1680)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st' → reg st'.data .rbx = reg st.data .rax → reg st'.data .r13 = (toF (kappaOf s)).c2 →
      LowAt st'.data.dmem (lf c.m0 1648) (kappaOf s) → WordAt st'.data.dmem (lf c.m0 8) 8 (reg st.data .r14).toNat → reg st'.data .rax = 0#64 → reg st'.data .rcx = 0#64 → reg st'.data .rdx = 0#64 → reg st'.data .r15 = 1#64 →
      XmmAt st'.data .mm0 0 0 → XmmAt st'.data .mm1 1#64 0 → M1.Fixed st'.data (toF s) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨t1, t2, t3, t4⟩ := H.run.tab he
  obtain ⟨o1, o2⟩ := one_reg he H.run
  refine H.goW hp he [(addrOf ".LCPI228_3", 16), (addrOf ".LCPI228_33", 4)] (fun _ ↦ 0) okkp ⟨rfl, rfl, trivial⟩ rfl ⟨t1, o1, trivial⟩ (ap_ro (by simp; omega)) trivial ⟨?_, ?_, o2, trivial⟩ ⟨?_, ?_, trivial⟩ trivial
    ⟨frAl_ok he, al_ok (r := 0) rfl t4, trivial⟩ (nn_rax hne) ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.1]
    exact t2
  · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.2]
    exact t3
  · exact (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm
  · exact (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm
  generalize hE : VEnv st.data c.dc [(addrOf ".LCPI228_3", 16), (addrOf ".LCPI228_33", 4)] [1, 2] (fun _ ↦ 0) = E1 at W1
  have e0 : E1.regions[0]? = some (c.l, 74480) := by rw [← hE]; rfl
  have em : E1.mem0 = st.data.dmem := by rw [← hE]; rfl
  have er : ∀ r, E1.regs r = reg st.data r := fun r ↦ by rw [← hE]; rfl
  have ld : ∀ {o : Nat} {x : BitVec 64}, WordAt st.data.dmem (lf c.m0 o) 8 x.toNat → E1.load 0 (o + 16) 8 = x := fun h ↦ load_ap e0 (by rw [em, ← lf_eq]; exact h)
  have ld8 : ∀ {o : Nat} {x : BitVec 64}, WordAt st.data.dmem (lf c.m0 o + 8#64) 8 x.toNat → WordAt st.data.dmem (lf c.m0 (o + 8)) 8 x.toNat := fun h ↦ by rw [← lf_add]; exact h
  have v0_0 : E1.load 0 208 8 = lm (muOf s 0) 0 := ld (o := 192) ((mu 0 (by decide)).1)
  have v0_1 : E1.load 0 216 8 = lm (muOf s 0) 1 := ld (o := 200) (ld8 (mu 0 (by decide)).2.1)
  have v0_2 : E1.load 0 304 8 = lm (muOf s 0) 2 := ld (o := 288) ((mu 0 (by decide)).2.2)
  have v1_0 : E1.load 0 272 8 = lm (muOf s 1) 0 := ld (o := 256) ((mu 1 (by decide)).1)
  have v1_1 : E1.load 0 280 8 = lm (muOf s 1) 1 := ld (o := 264) (ld8 (mu 1 (by decide)).2.1)
  have v1_2 : E1.load 0 1488 8 = lm (muOf s 1) 2 := ld (o := 1472) ((mu 1 (by decide)).2.2)
  have v2_0 : E1.load 0 528 8 = lm (muOf s 2) 0 := ld (o := 512) ((mu 2 (by decide)).1)
  have v2_1 : E1.load 0 536 8 = lm (muOf s 2) 1 := ld (o := 520) (ld8 (mu 2 (by decide)).2.1)
  have v2_2 : E1.load 0 880 8 = lm (muOf s 2) 2 := ld (o := 864) ((mu 2 (by decide)).2.2)
  have v3_0 : E1.load 0 752 8 = lm (muOf s 3) 0 := ld (o := 736) ((mu 3 (by decide)).1)
  have v3_1 : E1.load 0 760 8 = lm (muOf s 3) 1 := ld (o := 744) (ld8 (mu 3 (by decide)).2.1)
  have v3_2 : E1.load 0 944 8 = lm (muOf s 3) 2 := ld (o := 928) ((mu 3 (by decide)).2.2)
  have v4_0 : E1.load 0 496 8 = lm (muOf s 4) 0 := ld (o := 480) ((mu 4 (by decide)).1)
  have v4_1 : E1.load 0 504 8 = lm (muOf s 4) 1 := ld (o := 488) (ld8 (mu 4 (by decide)).2.1)
  have v4_2 : E1.load 0 624 8 = lm (muOf s 4) 2 := ld (o := 608) ((mu 4 (by decide)).2.2)
  have v5_0 : E1.load 0 720 8 = lm (muOf s 5) 0 := ld (o := 704) ((mu 5 (by decide)).1)
  have v5_1 : E1.load 0 728 8 = lm (muOf s 5) 1 := ld (o := 712) (ld8 (mu 5 (by decide)).2.1)
  have v5_2 : E1.load 0 864 8 = lm (muOf s 5) 2 := ld (o := 848) ((mu 5 (by decide)).2.2)
  have v6_0 : E1.load 0 832 8 = lm (muOf s 6) 0 := ld (o := 816) ((mu 6 (by decide)).1)
  have v6_1 : E1.load 0 840 8 = lm (muOf s 6) 1 := ld (o := 824) (ld8 (mu 6 (by decide)).2.1)
  have v6_2 : E1.load 0 112 8 = lm (muOf s 6) 2 := ld (o := 96) ((mu 6 (by decide)).2.2)
  have v7_0 : E1.load 0 1056 8 = lm (muOf s 7) 0 := ld (o := 1040) ((mu 7 (by decide)).1)
  have v7_1 : E1.load 0 1064 8 = lm (muOf s 7) 1 := ld (o := 1048) (ld8 (mu 7 (by decide)).2.1)
  have v7_2 : E1.load 0 672 8 = lm (muOf s 7) 2 := ld (o := 656) ((mu 7 (by decide)).2.2)
  have v8_0 : E1.load 0 1680 8 = lm (muOf s 8) 0 := ld (o := 1664) ((mu 8 (by decide)).1)
  have v8_1 : E1.load 0 1688 8 = lm (muOf s 8) 1 := ld (o := 1672) (ld8 (mu 8 (by decide)).2.1)
  have v8_2 : E1.load 0 360 8 = lm (muOf s 8) 2 := ld (o := 344) ((mu 8 (by decide)).2.2)
  have v9_0 : E1.load 0 1664 8 = lm (muOf s 9) 0 := ld (o := 1648) ((mu 9 (by decide)).1)
  have v9_1 : E1.load 0 1672 8 = lm (muOf s 9) 1 := ld (o := 1656) (ld8 (mu 9 (by decide)).2.1)
  have v9_2 : E1.load 0 328 8 = lm (muOf s 9) 2 := ld (o := 312) ((mu 9 (by decide)).2.2)
  have v10_0 : E1.load 0 1856 8 = lm (muOf s 10) 0 := ld (o := 1840) ((mu 10 (by decide)).1)
  have v10_1 : E1.load 0 1864 8 = lm (muOf s 10) 1 := ld (o := 1848) (ld8 (mu 10 (by decide)).2.1)
  have v10_2 : E1.load 0 1232 8 = lm (muOf s 10) 2 := ld (o := 1216) ((mu 10 (by decide)).2.2)
  have v11_0 : E1.load 0 848 8 = lm (muOf s 11) 0 := ld (o := 832) ((mu 11 (by decide)).1)
  have v11_1 : E1.load 0 856 8 = lm (muOf s 11) 1 := ld (o := 840) (ld8 (mu 11 (by decide)).2.1)
  have v11_2 : E1.load 0 912 8 = lm (muOf s 11) 2 := ld (o := 896) ((mu 11 (by decide)).2.2)
  have v12_0 : E1.load 0 448 8 = lm (muOf s 12) 0 := ld (o := 432) ((muL 0 (by decide)).1)
  have v12_1 : E1.load 0 456 8 = lm (muOf s 12) 1 := ld (o := 440) (ld8 (muL 0 (by decide)).2)
  have v13_0 : E1.load 0 256 8 = lm (muOf s 13) 0 := ld (o := 240) ((muL 1 (by decide)).1)
  have v13_1 : E1.load 0 264 8 = lm (muOf s 13) 1 := ld (o := 248) (ld8 (muL 1 (by decide)).2)
  have v14_0 : E1.load 0 432 8 = lm (muOf s 14) 0 := ld (o := 416) ((muL 2 (by decide)).1)
  have v14_1 : E1.load 0 440 8 = lm (muOf s 14) 1 := ld (o := 424) (ld8 (muL 2 (by decide)).2)
  have v15_0 : E1.load 0 816 8 = lm (muOf s 15) 0 := ld (o := 800) ((muL 3 (by decide)).1)
  have v15_1 : E1.load 0 824 8 = lm (muOf s 15) 1 := ld (o := 808) (ld8 (muL 3 (by decide)).2)
  have v14_2 : E1.load 0 480 8 = lm (muOf s 14) 2 := ld (o := 464) (h14)
  have v15_2 : E1.load 0 1016 8 = lm (muOf s 15) 2 := ld (o := 1000) (h15)
  have w : ∀ {o : Nat} {v : Sym} {x : BitVec 64}, (0, o + 16, v) ∈ toKp.words → v.eval E1 = x → WordAt st1.data.dmem (lf c.m0 o) 8 x.toNat := fun h hx ↦ by rw [lf_eq]; exact W1.fw h hx e0
  have k0 : kp0.eval E1 = lm (kappaOf s) 0 := by
    rw [lm_kappa]
    simp only [kp0, xS, lS, ev_bin, ev_loadE, xor_ap, v0_0, v1_0, v2_0, v3_0, v4_0, v5_0, v6_0, v7_0, v8_0, v9_0, v10_0, v11_0, v12_0, v13_0, v14_0, v15_0, List.range, List.range.loop, List.foldl_cons, List.foldl_nil]
    ac_rfl
  have k1 : kp1.eval E1 = lm (kappaOf s) 1 := by
    rw [lm_kappa]
    simp only [kp1, xS, lS, ev_bin, ev_loadE, xor_ap, v0_1, v1_1, v2_1, v3_1, v4_1, v5_1, v6_1, v7_1, v8_1, v9_1, v10_1, v11_1, v12_1, v13_1, v14_1, v15_1, List.range, List.range.loop, List.foldl_cons, List.foldl_nil]
    ac_rfl
  have k2 : kp2.eval E1 = lm (kappaOf s) 2 := by
    rw [lm_kappa]
    simp only [kp2, xS, lS, ev_bin, ev_loadE, ev_reg, er, r12, r13, xor_ap, v0_2, v1_2, v2_2, v3_2, v4_2, v5_2, v6_2, v7_2, v8_2, v9_2, v10_2, v11_2, v14_2, v15_2, List.range, List.range.loop, List.foldl_cons, List.foldl_nil]
    ac_rfl
  have l := fun (r : RegMm) (ls : List Sym) h ↦ W1.lanes (T := toKp) (rg := []) rfl (r := r) (ls := ls) h
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hk
  have a0 := ld s0
  have a1 := ld (ld8 s1)
  have a2 := ld s2
  have a3 := ld (ld8 s3)
  have a4 := ld s4
  have a5 := ld (ld8 s5)
  have l7 := l .mm7 tabS (by simp)
  have l8 := l .mm8 [lS 48, lS 56] (by simp)
  have l9 := l .mm9 [lS 80, lS 88] (by simp)
  have l10 := l .mm10 [lS 176, lS 184] (by simp)
  simp only [lS, tabS, List.map_cons, List.map_nil, ev_loadE, ev_lit, a0, a1, a2, a3, a4, a5] at l7 l8 l9 l10
  refine cont st1 H1 (W1.ke rfl (rs := []) (by simp) (by intro r; exact er r) |>.mono (fun _ h ↦ h) (by simp [toKp]) (fun _ h ↦ h) fun q h ↦ heap0 rfl h) (W1.reg (v := .reg .rax) (by simp [toKp]) (er _))
    (W1.reg (v := kp2) (by simp [toKp]) k2) ⟨w (o := 1648) (v := kp0) (by simp [toKp]) k0, ?_⟩ (w (o := 8) (v := .reg .r14) (by simp [toKp]) (er _)) (W1.reg (v := .lit 0) (by simp [toKp]) rfl) (W1.reg (v := .lit 0) (by simp [toKp]) rfl)
    (W1.reg (v := .lit 0) (by simp [toKp]) rfl) ((W1.reg (v := .reg .r15) (by simp [toKp, same]) (er _)).trans r15) (l .mm0 [.lit 0, .lit 0] (by simp)) (fun j hj ↦ ?_) ⟨l8, l9, l10, l7⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, lf_add]
    exact w (o := 1656) (v := kp1) (by simp [toKp]) k1
  · refine (l .mm1 [.lit 1] (by simp) j hj).trans ?_
    match j with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

end

/-! ## The columns -/

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {i j : Nat} {s st st' : MachineState} {q : BitVec 64} {z : F192}

/-- **A place after code that writes nothing**, and what it keeps. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.AtL.quiet (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc i st) (hm : st'.data.dmem = st.data.dmem) (hr : reg st'.data .rsp = reg st.data .rsp) (hb : reg st'.data .rbp = reg st.data .rbp)
    (hdf : st'.data.df = st.data.df) (hpc : st'.pc = Host.addrOf (k + j)) {rs : List Reg64} (hrs : ∀ r ∈ rs, reg st'.data r = reg st.data r) :
    AtL k c lines bl sp' pf' pv σc j st' ∧ Ke c rs [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st' := by
  have R : LRun c lines bl sp' pf' pv σc st'.data := H.run.write he (by rw [hm]; exact fun _ h ↦ h) (Wk := fun _ ↦ False) (fun _ _ ↦ by rw [hm]) fun _ h ↦ h.elim
  have L := (R.lst he (r := 16) (hr.trans H.rsp) (hdf.trans H.df)).sub (X' := KeepBut c σc st.data.dmem (fun _ ↦ False) fun _ ↦ False) fun q hq ↦ by rw [hm]; exact hq.1
  exact ⟨⟨⟨hr.trans H.rsp, hb.trans H.rbp, hdf.trans H.df, by rw [hm]; exact H.saved, R⟩, hpc⟩, hrs,
    ⟨L.fr, L.off, L.rsp, L.df, hb, L.stk, L.rt, fun q hq ↦ ⟨by rw [hm], (L.keep q hq).2⟩, L.low, fun _ _ _ ↦ by rw [hm], .of_sameOutside (R := fun _ ↦ False) (fun _ _ ↦ by rw [hm]) fun _ h ↦ False.elim h⟩⟩

/-- A word that a walk wrote in the region `r`. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Went.hw {env : Env} {T : To} (W : Went k c lines bl sp' pf' pv σc env T st st') {r o sz : Nat} {b : BitVec 64} {v : Sym} {x : BitVec 64} (h : (r, o, v) ∈ T.words) (hb : env.regions[r]? = some (b, sz))
    (hx : v.eval env = x) : WordAt st'.data.dmem (b + BitVec.ofNat 64 o) 8 x.toNat := by
  have := W.words _ h
  rw [Env.base_eq hb, hx] at this
  exact this

/-- **At `j` with the power `e`**, the first `i` columns made. -/
structure PwAt [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (q : BitVec 64) (z : F192) (s : MachineState) (j e i : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc j st
  ke : Ke c [.rbx, .r13] [(0, 16)] (fun _ ↦ False) (InRange q 9216) σc σc s st
  rbx : reg st.data .rbx = q
  rax : reg st.data .rax = BitVec.ofNat 64 i
  rcx : reg st.data .rcx = BitVec.ofNat 64 (48 * i)
  rdx : reg st.data .rdx = (pw z e).c2
  r15 : reg st.data .r15 = 1#64
  v0 : XmmAt st.data .mm0 0 0
  v1 : XmmAt st.data .mm1 (pw z e).c0 (pw z e).c1
  fx : M1.Fixed st.data z
  arr : Arr 8 st.data.dmem q (6 * i) (colF (initColumns z))

omit [Host] in
theorem unit_bit : ∀ i < 192, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply .trunc .W32 (BitVec.ofNat 64 i)) = 1#64 <<< (i % 64) := by decide +kernel

/-- The regions and the variables of a column. -/
abbrev pwE [Kraken.Labels] (c : LCall) (d : MachineData) (q : BitVec 64) (x z : F192) (i : Nat) : Env := VEnv d c.dc [(q + BitVec.ofNat 64 (48 * i), 48)] [] (vals [x.c0, x.c1, 0, z.c0, z.c1, z.c2])

/-- The words of a new column. -/
theorem pw_words (hi : i < 192) (W : Went k c lines bl sp' pf' pv σc (pwE c st.data q (pw z i) z i) (toPwA (i / 64)) st st') (rax : reg st.data .rax = BitVec.ofNat 64 i) (rdx : reg st.data .rdx = (pw z i).c2) :
    ∀ n < 6, WordAt st'.data.dmem (q + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 (8 * n)) 8 (cw (initColumns z i) n).toNat := by
  rw [init_col z hi]
  intro n hn
  match n, hn with
  | 0, _ => exact W.hw (r := 1) (v := .var 0) (x := (pw z i).c0) (by simp [toPwA]) rfl rfl
  | 1, _ => exact W.hw (r := 1) (v := .var 1) (x := (pw z i).c1) (by simp [toPwA]) rfl rfl
  | 2, _ => exact W.hw (r := 1) (v := .reg .rdx) (x := (pw z i).c2) (by simp [toPwA]) rfl rdx
  | n + 3, h3 =>
    rw [cw_hi (by omega)]
    refine W.hw (v := if n = i / 64 then pwB else .lit 0) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), by rw [show 24 + 8 * n = 8 * (n + 3) by omega]⟩)))) rfl ?_
    show _ = unitL i n
    unfold unitL
    by_cases e : n = i / 64
    · rw [ite_eq_left e, ← e, Function.update_self, pwB, ev_bin, ev_un, ev_reg, env_reg, rax, ev_lit]
      exact unit_bit i hi
    · rw [ite_eq_right e, Function.update_of_ne e]
      rfl

/-- **Column `i` is written.** -/
theorem pw_write (hp : Placed Rows.layerCode k) (he : LEntry c) (hq : (q, 9216) ∈ bl) (hi : i < 192) (P : PwAt k c lines bl sp' pf' pv σc q z s 1475 i i st) :
    Eventually (step1 Host.exe) (PwAt k c lines bl sp' pf' pv σc q z s 1488 i (i + 1)) st := by
  have hS : Sub (q, 9216) q 9216 := Sub.refl _
  have a1 : cAd.eval (pwE c st.data q (pw z i) z i) = q + BitVec.ofNat 64 (48 * i) := by
    unfold cAd
    rw [ev_bin, ev_reg, ev_reg, env_reg, env_reg, P.rbx, P.rcx, ProverX64V3Clmul.Trace.add_apply]
  refine P.at_.goW hp he [(q + BitVec.ofNat 64 (48 * i), 48)] (vals [(pw z i).c0, (pw z i).c1, 0, z.c0, z.c1, z.c2]) (okpw (t := i / 64) (by omega)) ⟨rfl, trivial⟩ rfl ⟨hS.reg he P.at_.run hq (by decide) (by omega), trivial⟩ (ap_one _ _)
    ⟨P.r15, trivial⟩ trivial ⟨a1.trans (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm, ?_, trivial⟩ ⟨P.v0, P.v1, P.fx.t, P.fx.v0, ?_, ?_, trivial⟩ trivial trivial ⟨fun p hp ↦ .inr ⟨_, hq, inRange_sub (heap1 rfl rfl hp) (by show _ ≤ 9216; omega)⟩, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_bin, a1, ev_bin, ev_bin, ev_reg, env_reg, P.rax, ev_lit, ev_lit, ProverX64V3Clmul.Trace.shr_apply (by omega) 6 (by decide), ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, show i / 2 ^ 6 * 8 = 8 * (i / 64) by omega]
    exact congrArg _ (BitVec.ofInt_natCast 64 (8 * (i / 64))).symm
  · simp only [List.map_cons, List.map_nil, ev_xV, ev_var, env_var, vals, List.getD_cons_zero, List.getD_cons_succ]
    exact P.fx.v1
  · simp only [List.map_cons, List.map_nil, ev_xV, env_var, vals, List.getD_cons_zero, List.getD_cons_succ]
    exact P.fx.v2
  have l := fun (r : RegMm) (ls : List Sym) h ↦ W1.lanes (T := toPwA (i / 64)) (rg := []) rfl (r := r) (ls := ls) h
  have l9 := l .mm9 [.var 5, xV 3 4] (by simp [pwV])
  have l10 := l .mm10 [xV 3 5, xV 4 5] (by simp [pwV])
  simp only [List.map_cons, List.map_nil, ev_xV, ev_var, env_var, vals, List.getD_cons_zero, List.getD_cons_succ] at l9 l10
  refine .done _ ⟨H1, P.ke.tt (W1.kd (rs := [.rbx, .r13]) rfl (by simp [toPwA, same]) (fun _ h ↦ h) fun p hp ↦ inRange_sub (heap1 rfl rfl hp) (by omega)), W1.sam P.rbx (by simp [toPwA, same]),
    W1.reg (v := .bin .add .W64 (.reg .rax) (.lit 1)) (by simp [toPwA]) (by ev [P.rax]), W1.reg (v := .bin .add .W64 (.lit 48) (.reg .rcx)) (by simp [toPwA]) (by ev [P.rcx]; congr 1; omega), W1.sam P.rdx (by simp [toPwA, same]),
    W1.reg (v := .lit 1) (by simp [toPwA]) rfl, l .mm0 [.lit 0, .lit 0] (by simp [pwV]), l .mm1 [.var 0, .var 1] (by simp [pwV]), ⟨l .mm8 [.var 3, .var 4] (by simp [pwV]), l9, l10, l .mm7 tabS (by simp [pwV])⟩, ?_⟩
  refine Arr.cols P.arr fun b hb ↦ ?_
  by_cases e : b = i
  · rw [e]; exact .inr (pw_words hi W1 P.rax P.rdx)
  · exact .inl ⟨by omega, rfl, fun j hj ↦ W1.off he P.at_.run hq hS rfl (o := 48 * i) (m := 48) rfl (by omega) (by omega) (by omega)⟩

/-- **The next power.** -/
theorem pw_mul (hp : Placed Rows.layerCode k) (he : LEntry c) (hi : i < 192) (P : PwAt k c lines bl sp' pf' pv σc q z s 1488 i (i + 1) st) :
    Eventually (step1 Host.exe) (fun st' ↦ PwAt k c lines bl sp' pf' pv σc q z s (if i + 1 = 192 then 1530 else 1475) (i + 1) (i + 1) st') st := by
  refine PM.run hp M1_ok (v := fun _ ↦ 0) P.at_.pc (x := pw z i) ⟨?_, ?_⟩ P.fx ?_ fun st2 o env ho her hco hpc ⟨hx1, hx2⟩ hf hkv hm hdf hr ↦ ?_
  · intro p hp
    rw [List.mem_singleton.mp hp]
    exact P.rdx
  · intro p hp
    rw [List.mem_singleton.mp hp]
    exact P.v1
  · intro p hp
    have : p = (.mm0, 0) := by simpa [M1] using hp
    rw [this]
    exact P.v0
  have hc : ∀ b, (SBool.not (.cmp .eq .W64 (.reg .rcx) (.lit 9216))).eval env = b → b = !decide (i + 1 = 192) := fun b h ↦ by
    rw [← h, ev_not, ev_cmp, ev_reg, (her .rcx (by simp [M1])).trans P.rcx, ev_lit, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    congr 1
    exact decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have hj : o.2 = if i + 1 = 192 then 1530 else 1475 := by
    simp only [M1, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> have := hc _ (hco _ (List.mem_singleton_self _)) <;> simp at this <;> simp [this]
  rw [hj] at hpc
  obtain ⟨q1, q2⟩ := P.at_.quiet he hm (hr .rsp (by simp [M1])) (hr .rbp (by simp [M1])) hdf hpc (rs := [.rbx, .r13]) fun r h ↦ hr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> simp [M1])
  exact .done _ ⟨q1, P.ke.tt (q2.mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h.elim), (hr .rbx (by simp [M1])).trans P.rbx, (hr .rax (by simp [M1])).trans P.rax, (hr .rcx (by simp [M1])).trans P.rcx, hx1 (.rdx, 2) (by simp [M1]),
    (hr .r15 (by simp [M1])).trans P.r15, hkv (.mm0, 0) (by simp [M1]), hx2 (.mm1, 0, 1) (by simp [M1]), hf, by rw [hm]; exact P.arr⟩

/-- **The columns before the elimination.** -/
theorem powers_run (hp : Placed Rows.layerCode k) (he : LEntry c) (hq : (q, 9216) ∈ bl) : ∀ m i, m + 1 + i = 192 → ∀ st, PwAt k c lines bl sp' pf' pv σc q z s 1475 i i st →
    Eventually (step1 Host.exe) (PwAt k c lines bl sp' pf' pv σc q z s 1530 192 192) st := by
  intro m
  induction m with
  | zero =>
    intro i hi st P
    obtain rfl : i = 191 := by omega
    exact (pw_write hp he hq (by decide) P).bind fun _ P ↦ pw_mul hp he (by decide) P
  | succ m ih =>
    intro i hi st P
    refine (pw_write hp he hq (by omega) P).bind fun _ P ↦ (pw_mul hp he (by omega) P).bind fun st' P ↦ ?_
    rw [ite_eq_right (by omega)] at P
    exact ih (i + 1) (by omega) st' P

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.kappa_run
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.powers_run
