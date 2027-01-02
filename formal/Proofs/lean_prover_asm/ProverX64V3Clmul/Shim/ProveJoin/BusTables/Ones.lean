module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Adding
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Walks
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The sum of two forms' coefficients: the elements one by one
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit

set_option linter.unusedSectionVars false
set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}
  {c : Car} {b : Bool} {a : BitVec 64} {x y : Nat → Nat → BitVec 64} {n m : Nat} {d0 : DataMem} {za zb : Nat}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

omit H in
theorem limb_add (p : BitVec 64) (e u : Nat) : limbAt p e 0 + BitVec.ofNat 64 (24 * u) = limbAt p (e + u) 0 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * e + 8 * 0 + 24 * u = 24 * (e + u) + 8 * 0 by omega]

omit H in
theorem limb_lt {p e : Nat} (h : p + 24 * n ≤ 2 ^ 64) (he : e ≤ n) : 24 * e + 8 * 0 < 2 ^ 64 := by omega

omit H in
theorem limb_eq {p : BitVec 64} {e e' : Nat} (h : p.toNat + 24 * n ≤ 2 ^ 64) (he : e ≤ n) (he' : e' ≤ n) : limbAt p e 0 = limbAt p e' 0 ↔ e = e' := by
  constructor
  · intro hx
    have h2 := congrArg BitVec.toNat (BitVec.add_right_inj p |>.mp hx)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limb_lt h he), Nat.mod_eq_of_lt (limb_lt h he')] at h2
    omega
  · intro h
    rw [h]

omit H in
/-- The value of a pointer. -/
theorem ptr_eval (E : Env) (r o : Nat) {p : BitVec 64} (h : E.base r = p) : (Sym.ptr r (o : Int)).eval E = p + BitVec.ofNat 64 o := by
  show E.base r + BitVec.ofInt 64 (o : Int) = _
  rw [h, BitVec.ofInt_natCast]

omit H in
theorem isE_iff {E : Env} {u v : Sym} {t : Bool} (h : (isE u v).eval E = t) : t = true ↔ u.eval E = v.eval E := bv_eq64 h

omit H in
theorem notE_iff {E : Env} {u v : Sym} {t : Bool} (h : (SBool.not (isE u v)).eval E = t) : t = false ↔ u.eval E = v.eval E := by
  have h' : (!(isE u v).eval E) = t := h
  have := isE_iff (E := E) (u := u) (v := v) rfl
  rw [← this, ← h', Bool.not_eq_false']

/-- One element, the `m`-th. -/
theorem one (hpl : Placed peCode k) (B : Bufs own a c.buf za zb n)
    (cont : ∀ st', st'.pc = Host.addrOf (k + at2 b 5069 5210) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → Adding S m0 c b a x y n d0 n st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (hm : m + 1 ≤ n) (hpc : st.pc = Host.addrOf (k + at2 b 5057 5198)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (A : Adding S m0 c b a x y n d0 m st.data) (hs : Reaches s0 st)
    (r1 : reg st.data .rax = limbAt a n 0) (r2 : reg st.data .rcx = limbAt c.buf n 0) (r3 : reg st.data .rdx = limbAt c.buf (m + 1) 0) (r4 : reg st.data .rsi = limbAt a m 0)
    (next : m + 1 + 1 ≤ n → ∀ st', st'.pc = Host.addrOf (k + at2 b 5057 5198) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → Adding S m0 c b a x y n d0 (m + 1) st'.data → Reaches s0 st' →
      reg st'.data .rax = limbAt a n 0 → reg st'.data .rcx = limbAt c.buf n 0 → reg st'.data .rdx = limbAt c.buf (m + 1 + 1) 0 → reg st'.data .rsi = limbAt a (m + 1) 0 → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hseen, hap, hin⟩ := windows H h B (u := 1) (by omega) hm
  obtain ⟨-, wa, -, -, -, -⟩ := own_live h B.fst
  obtain ⟨-, wb, -, -, -, -⟩ := own_live h B.snd
  have ha := B.ha
  have hb := B.hb
  replace wa : a.toNat + za ≤ 2 ^ 64 := wa
  replace wb : c.buf.toNat + zb ≤ 2 ^ 64 := wb
  have ea : limbAt a (m + 1) 0 = limbAt a n 0 ↔ m + 1 = n := limb_eq (n := n) (by omega) hm le_rfl
  have eb : limbAt c.buf (m + 1) 0 = limbAt c.buf n 0 ↔ m + 1 = n := limb_eq (n := n) (by omega) hm le_rfl
  refine go H hpl h (okOne b) (c.ghosts 0 (limbAt a n 0) 0 0 0 0 (limbAt c.buf n 0) 0 0 (limbAt a m 0) (limbAt c.buf m 0)) 24 (by cases b <;> decide) rfl hpc hseen
    (List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact hap, List.pairwise_singleton _ _⟩)
    (.inr ⟨_, rfl, le_rfl, fun q hq ↦ ⟨_, B.fst, (hin q hq).1⟩⟩) hs
    (A.car.regs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨r1, r2, r3.trans ((limb_add c.buf m 1).symm.trans (ptr_eval (p := limbAt c.buf m 0) _ 2 24 (by rfl)).symm), r4.trans ((BitVec.add_zero _).symm.trans (ptr_eval (p := limbAt a m 0) _ 1 0 (by rfl)).symm), trivial⟩) trivial rfl trivial trivial
    (A.car.vec ⟨rfl, rfl⟩) ⟨trivial, trivial, trivial, trivial⟩ (by cases b <;> decide) ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  · have ok := Car.In.of ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (l := []) (by rw [List.append_nil]; exact G.regs) G.vregs
    have A1 := A.leaf H h B (u := 1) (by omega) hm G rfl rfl rfl ok.1 rfl rfl
    have e : m + 1 = n := ea.mp ((limb_add a m 1).symm.trans ((ptr_eval (p := limbAt a m 0) _ 1 24 (by rfl)).symm.trans ((isE_iff G.conds.1).mp rfl)))
    exact cont st1 G.pc hk (e ▸ A1) G.reach
  · have ok := Car.In.of ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ G.regs G.vregs
    have A1 := A.leaf H h B (u := 1) (by omega) hm G rfl rfl rfl ok.1 rfl rfl
    have e : m + 1 ≠ n := fun e ↦ absurd ((isE_iff G.conds.2.1).mpr ((ptr_eval (p := limbAt a m 0) _ 1 24 (by rfl)).trans ((limb_add a m 1).trans (ea.mpr e)))) (by decide)
    obtain ⟨g1, g2, g3, g4, -⟩ := ok.2
    exact next (by omega) st1 G.pc hk A1 G.reach g1 g2 (g3.trans ((ptr_eval (p := limbAt c.buf m 0) _ 2 48 (by rfl)).trans (limb_add _ m 2))) (g4.trans ((ptr_eval (p := limbAt a m 0) _ 1 24 (by rfl)).trans (limb_add _ m 1)))
  · have ok := Car.In.of ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (l := []) (by rw [List.append_nil]; exact G.regs) G.vregs
    have A1 := A.leaf H h B (u := 1) (by omega) hm G rfl rfl rfl ok.1 rfl rfl
    have e : m + 1 = n := eb.mp ((limb_add c.buf m 1).symm.trans ((ptr_eval (p := limbAt c.buf m 0) _ 2 24 (by rfl)).symm.trans ((notE_iff G.conds.1).mp rfl)))
    exact cont st1 G.pc hk (e ▸ A1) G.reach

/-- **The elements one by one**, from the `m`-th to the last. -/
theorem ones (hpl : Placed peCode k) (B : Bufs own a c.buf za zb n)
    (cont : ∀ st', st'.pc = Host.addrOf (k + at2 b 5069 5210) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → Adding S m0 c b a x y n d0 n st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (f m : Nat), n = m + f → m + 1 ≤ n → ∀ st : MachineState, st.pc = Host.addrOf (k + at2 b 5057 5198) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data → Adding S m0 c b a x y n d0 m st.data → Reaches s0 st →
      reg st.data .rax = limbAt a n 0 → reg st.data .rcx = limbAt c.buf n 0 → reg st.data .rdx = limbAt c.buf (m + 1) 0 → reg st.data .rsi = limbAt a m 0 → Eventually (step1 Host.exe) R st
  | 0, m, hn, hm, _, _, _, _, _, _, _, _, _ => by omega
  | f + 1, m, hn, hm, _, hpc, h, A, hs, r1, r2, r3, r4 => one H hpl B cont hm hpc h A hs r1 r2 r3 r4 fun hm' st' ↦ ones hpl B cont f (m + 1) (by omega) hm' st'

#guard_axioms ones

end

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
