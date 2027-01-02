module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldWalks
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.DivModel
import ProverAsm.Heavy

/-!
# `prove_layer` makes the field of the powers of `s` (x86-64)

- `sq_run`: from the tables of `to_poly` (`1661`) to `s^192` in three registers (`1716`);
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192 mul)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverX64V3Clmul.KeccakGkr.Rows (lf)

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {i n : Nat} {z : F192}

/-! ## The power -/

/-- In the loop for `s^192` at `j`: `s^e` in the registers, `n` in the counter. -/
structure SqAt (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (z : F192) (s : MachineState) (j e n : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc j st
  ke : Ke c [] [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st
  rbx : reg st.data .rbx = (pw z e).c0
  rcx : reg st.data .rcx = (pw z e).c1
  rax : reg st.data .rax = (pw z e).c2
  rdx : reg st.data .rdx = BitVec.ofNat 64 n
  v0 : XmmAt st.data .mm0 (pw z e).c0 (pw z e).c1
  fx : M3.Fixed st.data z

theorem sq_step (hp : Placed Rows.layerCode k) (he : LEntry c) (hn : n < 192) (P : SqAt k c lines bl sp' pf' pv σc z s 1671 i (n + 1) st) :
    Eventually (step1 Host.exe) (SqAt k c lines bl sp' pf' pv σc z s (if n = 0 then 1716 else 1671) (i + 1) n) st := by
  refine PM.run hp M3_ok (v := fun _ ↦ 0) P.at_.pc (x := pw z i) ⟨?_, ?_⟩ P.fx (fun p hp ↦ by simp [M3] at hp) fun st1 o env ho her hco hpc ⟨hx1, hx2⟩ hf _ hm hdf hr ↦ ?_
  · intro p hp
    simp only [M3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact P.rbx
    · exact P.rcx
    · exact P.rax
  · intro p hp
    rw [List.mem_singleton.mp hp]
    exact P.v0
  have ho' : o.2 = 1714 := by rw [List.mem_singleton.mp ho]
  rw [ho'] at hpc
  obtain ⟨H1, K1⟩ := P.at_.quiet he hm (hr .rsp (by simp [M3])) (hr .rbp (by simp [M3])) hdf hpc (rs := []) fun r h ↦ absurd h List.not_mem_nil
  have hsq := walkOk.ex (List.all_eq_true.mp oksqD n (List.mem_range.mpr hn))
  have x0 : XmmAt st1.data .mm0 (pw z (i + 1)).c0 (pw z (i + 1)).c1 := hx2 (.mm0, 0, 1) (by simp [M3])
  refine H1.goW hp he [] (vals [(pw z (i + 1)).c0, (pw z (i + 1)).c1, 0, z.c0, z.c1, z.c2]) (known := [(.rdx, .lit (n + 1))]) hsq trivial (by simp only [List.all_cons, List.all_nil, Bool.and_true, To.body, toSqD, decide_true]) trivial (fun _ _ _ _ h ↦ by cases h)
    ⟨(hr .rdx (by simp [M3])).trans P.rdx, trivial⟩ trivial trivial ⟨x0, hf.t, hf.v0, ?_, ?_, trivial⟩ trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st2 H2 W2 ↦ ?_, trivial⟩
  · simp only [List.map_cons, List.map_nil, ev_xV, ev_var, env_var, vals, List.getD_cons_zero, List.getD_cons_succ]
    exact hf.v1
  · simp only [List.map_cons, List.map_nil, ev_xV, env_var, vals, List.getD_cons_zero, List.getD_cons_succ]
    exact hf.v2
  have l := fun (r : RegMm) (ls : List Sym) h ↦ W2.lanes (T := toSqD n) (rg := []) rfl (r := r) (ls := ls) h
  have l8 := l .mm8 [.var 5, xV 3 4] (by simp [sqV])
  have l9 := l .mm9 [xV 3 5, xV 4 5] (by simp [sqV])
  simp only [List.map_cons, List.map_nil, ev_xV, ev_var, env_var, vals, List.getD_cons_zero, List.getD_cons_succ] at l8 l9
  exact .done _ ⟨H2, (P.ke.tt (K1.mono (fun _ h ↦ h) (by simp) (fun _ h ↦ h) fun _ h ↦ h)).tt (W2.kf (rs := []) (by simp)), W2.sam (hx1 (.rbx, 0) (by simp [M3])) (by simp [toSqD, same]), W2.sam (hx1 (.rcx, 1) (by simp [M3])) (by simp [toSqD, same]),
    W2.sam (hx1 (.rax, 2) (by simp [M3])) (by simp [toSqD, same]), W2.reg (v := .lit n) (by simp [toSqD]) rfl, l .mm0 [.var 0, .var 1] (by simp [sqV]), ⟨l .mm7 [.var 3, .var 4] (by simp [sqV]), l8, l9, l .mm6 tabS (by simp [sqV])⟩⟩

theorem sq_loop (hp : Placed Rows.layerCode k) (he : LEntry c) : ∀ n < 192, ∀ i st, SqAt k c lines bl sp' pf' pv σc z s 1671 i (n + 1) st → Eventually (step1 Host.exe) (SqAt k c lines bl sp' pf' pv σc z s 1716 (i + (n + 1)) 0) st := by
  intro n
  induction n with
  | zero => exact fun h i st P ↦ sq_step hp he h P
  | succ n ih =>
    intro h i st P
    refine (sq_step hp he h P).bind fun st' P ↦ ?_
    rw [ite_eq_right (by omega)] at P
    have := ih (by omega) (i + 1) st' P
    rwa [show i + 1 + (n + 1) = i + (n + 1 + 1) by omega] at this

/-- **The power `s^192`.** -/
theorem sq_run (hp : Placed Rows.layerCode k) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc 1661 st) {x : E} (hk : KarAt st.data.dmem (lf c.m0 32) (lf c.m0 64) (lf c.m0 160) x) :
    Eventually (step1 Host.exe) (SqAt k c lines bl sp' pf' pv σc (toF x) st 1716 192 0) st := by
  obtain ⟨t1, t2, t3, t4⟩ := H.run.tab he
  obtain ⟨o1, o2⟩ := one_reg he H.run
  refine H.goW hp he [(addrOf ".LCPI228_3", 16), (addrOf ".LCPI228_33", 4)] (fun _ ↦ 0) oksq ⟨rfl, rfl, trivial⟩ rfl ⟨t1, o1, trivial⟩ (ap_ro (by simp; omega)) trivial ⟨?_, ?_, o2, trivial⟩ ⟨?_, ?_, trivial⟩ trivial
    ⟨frAl_ok he, al_ok (r := 0) rfl t4, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.1]
    exact t2
  · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.2]
    exact t3
  · exact (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm
  · exact (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm
  have ld : ∀ {o : Nat} {y : BitVec 64}, WordAt st.data.dmem (lf c.m0 o) 8 y.toNat → (lS (o + 16)).eval (VEnv st.data c.dc [(addrOf ".LCPI228_3", 16), (addrOf ".LCPI228_33", 4)] [1, 2] fun _ ↦ 0) = y := fun {o y} h ↦
    load_ap (b := c.l) (sz := 74480) rfl (by rw [← lf_eq]; exact h)
  have ld8 : ∀ {o : Nat} {y : BitVec 64}, WordAt st.data.dmem (lf c.m0 o + 8#64) 8 y.toNat → WordAt st.data.dmem (lf c.m0 (o + 8)) 8 y.toNat := fun h ↦ by rw [← lf_add]; exact h
  have l := fun (r : RegMm) (ls : List Sym) h ↦ W1.lanes (T := toSq) (rg := []) rfl (r := r) (ls := ls) h
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hk
  have l6 := l .mm6 tabS (by simp)
  have l7 := l .mm7 [lS 48, lS 56] (by simp)
  have l8 := l .mm8 [lS 80, lS 88] (by simp)
  have l9 := l .mm9 [lS 176, lS 184] (by simp)
  simp only [List.map_cons, List.map_nil] at l7 l8 l9
  rw [ld s0, ld (ld8 s1)] at l7
  rw [ld s2, ld (ld8 s3)] at l8
  rw [ld s4, ld (ld8 s5)] at l9
  have v0 : XmmAt st1.data .mm0 1#64 0#64 := fun j hj ↦ by
    refine (l .mm0 [.lit 1] (by simp) j hj).trans ?_
    match j with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  exact sq_loop hp he 191 (by decide) 0 st1 ⟨H1, W1.kf (rs := []) (by simp), W1.reg (v := .lit 1) (by simp [toSq]) rfl, W1.reg (v := .lit 0) (by simp [toSq]) rfl, W1.reg (v := .lit 0) (by simp [toSq]) rfl, W1.reg (v := .lit 192) (by simp [toSq]) rfl,
    v0, ⟨l7, l8, l9, l6⟩⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.sq_run
