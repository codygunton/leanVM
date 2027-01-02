module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.SumFoldWalks
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Sent
import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Value
import ProverX64V3Clmul.Mle.C1.Square
import ProverAsm.Heavy

/-!
# The fold of the ternary sums at a skip round's challenge (x86-64)

- `FuV`, `Went.xors`, `square_regs`: `c` and `c ^ 2 + c` in vector registers;
- `FuAt`, `fu_step`, `fu_loop`: the loop at `3307`, one sum of the next ones in each turn.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192 mul square square64 evenBits)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverAsm.Bus.X64
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Round (It)

set_option Elab.async false

@[expose] public section

/-- The two factors `g`, `h` of the fold as the code holds them, and the reduction's table. -/
structure FuV (d : MachineData) (g h : F192) : Prop where
  v0 : XmmAt d .mm0 g.c0 g.c1
  v1 : XmmAt d .mm1 g.c2 (g.c0 ^^^ g.c1)
  v2 : XmmAt d .mm2 (g.c0 ^^^ g.c2) (g.c1 ^^^ g.c2)
  v3 : XmmAt d .mm3 h.c0 h.c1
  v4 : XmmAt d .mm4 h.c2 (h.c0 ^^^ h.c1)
  v5 : XmmAt d .mm5 (h.c0 ^^^ h.c2) (h.c1 ^^^ h.c2)
  t : XmmAt d .mm15 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0) (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1)

/-- **The loop at `3307` after `b` turns**, at directive `j`: `M` next sums at `y`, the sums `g 0`, ..., `g (b - 1)` made, from those at `z`. -/
structure FuAt [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (y z : BitVec 64) (M : Nat) (ch : E) (g : Nat → E) (s0 : MachineState) (j b : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines ((y, 24 * M) :: bl) sp' pf' pv σc j st
  ke : Ke c [.rbx, .r13] [(0, 16)] (fun _ ↦ False) (InRange y (24 * M)) σc σc s0 st
  rcx : reg st.data .rcx = z + BitVec.ofNat 64 (72 * b + 64)
  r15 : reg st.data .r15 = y + BitVec.ofNat 64 (24 * b + 16)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (M - b)
  v : FuV st.data (toF ch) (toF (ch * ch + ch))
  out : ElemsAt st.data.dmem y b g

end

public section

section
variable [Kraken.Labels] {m d : MachineData} {c : DispCtx} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}

theorem fuV_all {x0 x1 : E} {l : List E} (B : FuV d (toF x0) (toF x1)) : AllOf (fun p ↦ Lanes (d.zmms.get512 p.1) (p.2.map (·.eval (VEnv m c rs ro (elV (x0 :: x1 :: l)) ret)))) fuV := by
  refine ⟨B.v0, ?_, ?_, B.v3, ?_, ?_, B.t, trivial⟩ <;> simp only [List.map_cons, List.map_nil, ev_xV]
  · exact B.v1
  · exact B.v2
  · exact B.v4
  · exact B.v5

theorem fuV_of {x0 x1 : E} {l : List E} (H : ∀ p ∈ fuV, Lanes (d.zmms.get512 p.1) (p.2.map (·.eval (VEnv m c rs ro (elV (x0 :: x1 :: l)) ret)))) : FuV d (toF x0) (toF x1) := by
  have a1 := H (.mm1, [.var 102, xV 100 101]) (by simp [fuV])
  have a2 := H (.mm2, [xV 100 102, xV 101 102]) (by simp [fuV])
  have a4 := H (.mm4, [.var 105, xV 103 104]) (by simp [fuV])
  have a5 := H (.mm5, [xV 103 105, xV 104 105]) (by simp [fuV])
  simp only [List.map_cons, List.map_nil, ev_xV] at a1 a2 a4 a5
  exact ⟨H (.mm0, [.var 100, .var 101]) (by simp [fuV]), a1, a2, H (.mm3, [.var 103, .var 104]) (by simp [fuV]), a4, a5, H (.mm15, tabS) (by simp [fuV])⟩

omit [Kraken.Labels] in
/-- The limbs of the square and the element. -/
theorem sq_add_limbs (x : E) : (toF (x * x + x)).c0 = (toF x).c0 ^^^ square64 (toF x).c0 ∧ (toF (x * x + x)).c1 = (toF x).c1 ^^^ square64 (toF x).c2 ∧
    (toF (x * x + x)).c2 = (toF x).c2 ^^^ (square64 (toF x).c1 ^^^ square64 (toF x).c2) := by
  have h : toF (x * x) = square (toF x) := by
    have : (square (toF x)).toE = x * x := by rw [ProverAsm.FieldE.toE_square, ProverAsm.Model.KeccakGkr.Callees.toE_toF]
    rw [← this, Rows.toF_toE]
  rw [toF_add, h]
  exact ⟨BitVec.xor_comm _ _, BitVec.xor_comm _ _, (BitVec.xor_comm _ _).trans (congrArg _ (Mle.C1.sq_c2 _ _ _))⟩

/-- The words of a sum of squares. -/
theorem sqP_eval (b e : Sym) (env : Env) : LeafFill.xe env (sqP b e) = square64 (b.eval env) ^^^ square64 (e.eval env) := by
  rw [← Mle.C1.sqAsm_xor]
  have hm : BitVec.ofNat 64 6148914691236517205 = evenBits := rfl
  have s32 : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  have s60 : shiftCount .W64 (BitVec.ofNat 64 60) = 60 := rfl
  have s61 : shiftCount .W64 (BitVec.ofNat 64 61) = 61 := rfl
  have s4 : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := rfl
  simp only [LeafFill.xe, sqP, xS, LeafFill.maskN, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Sym.eval, BinOp.apply, low_W64, ext_W64, s32, s60, s61, s4, hm, Pool.GPowers.sqAsm, Pool.GPowers.sqV, Mle.C1.ushr]
  rw [BitVec.xor_zero, show BitVec.ofNat 64 8 = 8#64 from rfl]
  ac_rfl

/-- **`c` and `c ^ 2 + c`** in the registers. -/
theorem fuV_xors {env : Env} {x : E} (h0 : env.vars 100 = (toF x).c0) (h1 : env.vars 101 = (toF x).c1) (h2 : env.vars 102 = (toF x).c2)
    (H : ∀ p ∈ [(RegMm.mm0, [Sym.var 100], [Sym.var 101]), (.mm1, [.var 102], [.var 100, .var 101]), (.mm2, [.var 100, .var 102], [.var 101, .var 102]), (.mm3, q0L, q1L), (.mm4, q2L, q0L ++ q1L), (.mm5, q0L ++ q2L, q1L ++ q2L),
      (.mm15, [.lit ProverAsm.Field.Lanes.tab0], [.lit ProverAsm.Field.Lanes.tab1])], XmmAt d p.1 (LeafFill.xe env p.2.1) (LeafFill.xe env p.2.2)) : FuV d (toF x) (toF (x * x + x)) := by
  obtain ⟨e0, e1, e2⟩ := sq_add_limbs x
  have one : ∀ s : Sym, LeafFill.xe env [s] = s.eval env := fun s ↦ BitVec.xor_zero
  have two : ∀ s t : Sym, LeafFill.xe env [s, t] = s.eval env ^^^ t.eval env := fun s t ↦ congrArg _ BitVec.xor_zero
  have v0 : (Sym.var 100).eval env = (toF x).c0 := h0
  have v1 : (Sym.var 101).eval env = (toF x).c1 := h1
  have v2 : (Sym.var 102).eval env = (toF x).c2 := h2
  have q0 : LeafFill.xe env q0L = (toF (x * x + x)).c0 := by rw [q0L, two, LeafFill.sqS_eval, v0, e0]
  have q1 : LeafFill.xe env q1L = (toF (x * x + x)).c1 := by rw [q1L, two, LeafFill.sqS_eval, v1, v2, e1]
  have q2 : LeafFill.xe env q2L = (toF (x * x + x)).c2 := by
    rw [q2L, show Sym.var 102 :: sqP (.var 101) (.var 102) = [Sym.var 102] ++ sqP (.var 101) (.var 102) from rfl, LeafFill.xe_append, one, sqP_eval, v1, v2, e2]
  have a0 := H (.mm0, [.var 100], [.var 101]) (by simp)
  have a1 := H (.mm1, [.var 102], [.var 100, .var 101]) (by simp)
  have a2 := H (.mm2, [.var 100, .var 102], [.var 101, .var 102]) (by simp)
  have a3 := H (.mm3, q0L, q1L) (by simp)
  have a4 := H (.mm4, q2L, q0L ++ q1L) (by simp)
  have a5 := H (.mm5, q0L ++ q2L, q1L ++ q2L) (by simp)
  have a6 := H (.mm15, [.lit ProverAsm.Field.Lanes.tab0], [.lit ProverAsm.Field.Lanes.tab1]) (by simp)
  simp only [one, two, LeafFill.xe_append, q0, q1, q2, v0, v1, v2, ev_lit] at a0 a1 a2 a3 a4 a5 a6
  exact ⟨a0, a1, a2, a3, a4, a5, a6⟩

end

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s0 st st' : MachineState}

/-- **The sums of words of a checked leaf.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Went.xors {env : Env} {T : To} (W : Went k c lines bl sp' pf' pv σc env T st st') {vs : List (RegMm × List Sym × List Sym)} (hT : T.more = xors vs) :
    ∀ p ∈ vs, XmmAt st'.data p.1 (LeafFill.xe env p.2.1) (LeafFill.xe env p.2.2) := fun p hp ↦ by
  obtain ⟨S, hm, h⟩ := W.raw
  rw [hT] at h
  have h := List.all_eq_true.mp h p hp
  split at h
  · rename_i a b hv
    rw [Bool.and_eq_true, List.isPerm_iff, List.isPerm_iff] at h
    have := vecOk_xmm (hm.vregs _ _ hv)
    rwa [← LeafFill.xl_eval a, ← LeafFill.xl_eval b, LeafFill.xe_perm h.1, LeafFill.xe_perm h.2, LeafFill.xe_flat, LeafFill.xe_flat] at this
  · cases h

/-- **A turn of the fold.** -/
theorem fu_step (hp : Placed Rows.layerCode k) (he : LEntry c) {M b n : Nat} (hM : M ≤ 27) (hb : b < M) (hn : M - b = n + 1) {y z : BitVec 64} (hz : (z, 72 * M) ∈ bl) {ch : E} {f g : Nat → E}
    (R : LRun c lines ((y, 24 * M) :: bl) sp' pf' pv σc s0.data) (E1 : ElemsAt s0.data.dmem z (3 * M) f) (hg : g b = f (3 * b) + ch * (f (3 * b) + f (3 * b + 1)) + (ch * ch + ch) * f (3 * b + 2))
    (P : FuAt k c lines bl sp' pf' pv σc y z M ch g s0 3307 b st) : Eventually (step1 Host.exe) (FuAt k c lines bl sp' pf' pv σc y z M ch g s0 (if n = 0 then 3405 else 3307) (b + 1)) st := by
  have hm : (z, 72 * M) ∈ (y, 24 * M) :: bl := List.mem_cons_of_mem _ hz
  have hy : (y, 24 * M) ∈ (y, 24 * M) :: bl := List.mem_cons_self ..
  have Bl : BlSame bl s0.data.dmem st.data.dmem := P.ke.blk he R (fun _ h ↦ List.mem_cons_of_mem _ h) fun b hb t ht ↦ ⟨id, R.head_off he hb ht⟩
  have E1 := els_keep Bl hz (fun j hj ↦ inRange_of_lt z (by show j < 72 * M; omega)) E1
  have Sz : Sub (z, 72 * M) z (72 * M) := Sub.refl _
  have Sy : Sub (y, 24 * M) y (24 * M) := Sub.refl _
  have hne : (y, 24 * M) ≠ (z, 72 * M) := fun e ↦ by have := congrArg Prod.snd e; simp only at this; omega
  let l : List E := [ch, ch * ch + ch, f (3 * b), f (3 * b + 1), f (3 * b + 2)]
  refine P.at_.goW hp he [(z + BitVec.ofNat 64 (72 * b), 72), (y + BitVec.ofNat 64 (24 * b), 24)] (elV l) (known := [(.rcx, .ptr 1 64), (.r15, .ptr 2 16), (.rdx, .lit (n + 1))]) (walkOk.ex (List.all_eq_true.mp okfu n (List.mem_range.mpr (by omega)))) ⟨rfl, rfl, trivial⟩
    (by simp only [List.all_cons, List.all_nil, Bool.and_true, To.body, toFu, decide_true]) ⟨Sz.reg he P.at_.run hm (by decide) (by omega), Sy.reg he P.at_.run hy (by decide) (by omega), trivial⟩
    (ap_two (Sy.apart he P.at_.run hy hm hne Sz (show 0 < 24 by decide) (show 0 < 72 by decide) (by omega) (by omega))) ⟨?_, ?_, P.rdx.trans (by rw [hn]; rfl), trivial⟩ (allOf_of fun x hx ↦ ?_) trivial (fuV_all P.v) trivial trivial
    ⟨fun q hq ↦ .inr ⟨_, hy, inRange_sub (heap1 rfl rfl hq) (by show _ ≤ 24 * M; omega)⟩, trivial⟩ ⟨fun s5 H5 W5 ↦ .done _ ?_, trivial⟩
  · exact P.rcx.trans ((Prove.add_add_ofNat _ _ _).symm.trans (ev_ptrR rfl 64).symm)
  · exact P.r15.trans ((Prove.add_add_ofNat _ _ _).symm.trans (ev_ptrR rfl 16).symm)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj := List.mem_range.mp hj
    have h := elem_limb (E1 (3 * b + j / 3) (by omega)) (Nat.mod_lt j (show 0 < 3 by decide))
    rw [Prove.add_add_ofNat, show 24 * (3 * b + j / 3) + 8 * (j % 3) = 72 * b + 8 * j by omega, ← Prove.add_add_ofNat] at h
    show WordAt _ (z + BitVec.ofNat 64 (72 * b) + _) 8 (elV l (106 + j)).toNat
    rw [show 106 + j = 100 + (3 * (2 + j / 3) + j % 3) by omega, elV_at l (Nat.mod_lt j (by decide))]
    have e : l.getD (2 + j / 3) 0 = f (3 * b + j / 3) := by
      have : j / 3 < 3 := by omega
      generalize j / 3 = t at this
      interval_cases t <;> rfl
    rw [e]
    exact h
  have hv : Round.valE (fun n ↦ toF (l.getD n 0)) [.s [2], .m [0] [2, 3], .m [1] [4]] = toF (g b) := by
    rw [hg, show f (3 * b) + ch * (f (3 * b) + f (3 * b + 1)) + (ch * ch + ch) * f (3 * b + 2) = f (3 * b) + (ch * (f (3 * b) + f (3 * b + 1)) + ((ch * ch + ch) * f (3 * b + 2) + 0)) by ring]
    have a1 := toF_step ch (f (3 * b) + f (3 * b + 1)) ((ch * ch + ch) * f (3 * b + 2) + 0)
    have a2 := toF_step (ch * ch + ch) (f (3 * b + 2)) 0
    rw [show toF (f (3 * b) + _) = (toF (f (3 * b))).add _ from toF_add _ _, a1, a2]
    show (sumE _ [2]).add ((mul (sumE _ [0]) (sumE _ [2, 3])).add ((mul (sumE _ [1]) (sumE _ [4])).add _)) = _
    rw [sumE_one, sumE_one, sumE_one, sumE_one, sumE_two]
    rfl
  have wd : ∀ t < 3, WordAt s5.data.dmem (y + BitVec.ofNat 64 (24 * b) + BitVec.ofNat 64 (8 * t)) 8 (limb (toF (g b)) t).toNat := fun t ht ↦
    W5.hw (T := toFu n) (r := 2) (v := fuW t) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩) rfl
      ((Round.isLimb_sound (atV_ok (l := l) rfl 5) ht (List.all_eq_true.mp fuW_ok t (List.mem_range.mpr ht))).trans (by rw [hv]))
  refine ⟨H5, P.ke.tt (W5.kd (rs := [.rbx, .r13]) rfl (by simp [toFu, same]) (by simp [toFu]) fun q hq ↦ inRange_sub (heap1 rfl rfl hq) (by omega)), ?_, ?_, W5.reg (v := .lit n) (by simp [toFu]) (by show BitVec.ofNat 64 n = _; congr 1; omega),
    fuV_of fun p hp ↦ W5.lanes (T := toFu n) (rg := []) rfl hp, fun j hj ↦ ?_⟩
  · refine (W5.reg (v := .ptr 1 136) (by simp [toFu]) (ev_ptrR rfl 136)).trans ?_
    rw [Prove.add_add_ofNat]
    congr 2
  · refine (W5.reg (v := .ptr 2 40) (by simp [toFu]) (ev_ptrR rfl 40)).trans ?_
    rw [Prove.add_add_ofNat]
    congr 2
  · by_cases e : j = b
    · subst e
      have h0 := wd 0 (by decide)
      rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
      exact elem_words.mpr ⟨h0, wd 1 (by decide), wd 2 (by decide)⟩
    · refine elemSame (X := fun a ↦ s5.data.dmem.get? a = st.data.dmem.get? a) (fun _ h ↦ h) (P.out j (by omega)) fun t ht ↦ ?_
      rw [Prove.add_add_ofNat]
      exact W5.off he P.at_.run hy Sy rfl (o := 24 * b) (m := 24) rfl (by omega) (by omega) (by omega)

/-- **The fold.** -/
theorem fu_loop (hp : Placed Rows.layerCode k) (he : LEntry c) {M : Nat} (hM : M ≤ 27) {y z : BitVec 64} (hz : (z, 72 * M) ∈ bl) {ch : E} {f g : Nat → E} (R : LRun c lines ((y, 24 * M) :: bl) sp' pf' pv σc s0.data)
    (E1 : ElemsAt s0.data.dmem z (3 * M) f) (hg : ∀ b < M, g b = f (3 * b) + ch * (f (3 * b) + f (3 * b + 1)) + (ch * ch + ch) * f (3 * b + 2)) :
    ∀ n b, M - b = n + 1 → ∀ st, FuAt k c lines bl sp' pf' pv σc y z M ch g s0 3307 b st → Eventually (step1 Host.exe) (FuAt k c lines bl sp' pf' pv σc y z M ch g s0 3405 M) st := by
  intro n
  induction n with
  | zero =>
    intro b hb st P
    have := fu_step hp he hM (by omega) hb hz R E1 (hg b (by omega)) P
    rwa [ite_eq_left rfl, show b + 1 = M by omega] at this
  | succ n ih =>
    intro b hb st P
    refine (fu_step hp he hM (by omega) hb hz R E1 (hg b (by omega)) P).bind fun st' P ↦ ?_
    rw [ite_eq_right (by omega)] at P
    exact ih (b + 1) (by omega) st' P

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.fuV_xors
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.fu_loop
