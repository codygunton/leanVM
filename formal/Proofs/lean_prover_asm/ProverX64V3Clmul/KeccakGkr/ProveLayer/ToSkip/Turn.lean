module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.TurnWalks
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.RoundEq
import ProverAsm.Heavy

/-!
# A skip round's three sums (x86-64)

- `Went.lims`: the limbs that `lims` checks;
- `TuAt`, `tu_step`: the loop at `2997` after `b` turns;
- `sums_run`: from the loop's head (`2983`) to its end (`3163`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192 mul)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverAsm.Model.KeccakGkr.Layer (ternary)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Round (It)

set_option Elab.async false

@[expose] public section

/-- The elements `l` as a walk's variables from `100` on. -/
def elV (l : List E) (j : Nat) : BitVec 64 := limbN (fun n ↦ toF (l.getD n 0)) (j - 100)

/-- **The loop at `2997` after `b` turns**, at directive `j`: the sums `T t b`, the table of `eq` at `u`, `N` elements, the ternary sums at `z`. -/
structure TuAt [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (u z : BitVec 64) (N : Nat) (T : Nat → Nat → E) (s0 : MachineState) (j b : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc j st
  ke : Ke c [.r15] [(0, 16), (48, 56)] (fun _ ↦ False) (fun _ ↦ False) σc σc s0 st
  rbx : reg st.data .rbx = z
  rdx : reg st.data .rdx = u + BitVec.ofNat 64 (24 * b)
  rcx : reg st.data .rcx = u + BitVec.ofNat 64 (24 * N)
  rsi : reg st.data .rsi = BitVec.ofNat 64 b
  rax : reg st.data .rax = limb (toF (T 0 b)) 2
  v1 : XmmAt st.data .mm1 (limb (toF (T 0 b)) 0) (limb (toF (T 0 b)) 1)
  v2 : XmmAt st.data .mm2 (limb (toF (T 1 b)) 0) (limb (toF (T 1 b)) 1)
  v3 : XmmAt st.data .mm3 (limb (toF (T 2 b)) 2) (limb (toF (T 1 b)) 2)
  v0 : XmmAt st.data .mm0 (limb (toF (T 2 b)) 0) (limb (toF (T 2 b)) 1)

end

public section

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- Limb `j` of an element. -/
theorem elem_limb {d : DataMem} {p : BitVec 64} {x : E} (h : ElemAt d p x) {j : Nat} (hj : j < 3) : WordAt d (p + BitVec.ofNat 64 (8 * j)) 8 (limb (toF x) j).toNat := by
  obtain ⟨h0, h1, h2⟩ := elem_words.mp h
  interval_cases j
  · rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; exact h0
  · exact h1
  · exact h2

omit [Kraken.Labels] in
theorem elV_at (l : List E) {n j : Nat} (hj : j < 3) : elV l (100 + (3 * n + j)) = limb (toF (l.getD n 0)) j := by
  unfold elV limbN
  rw [Nat.add_sub_cancel_left, show (3 * n + j) / 3 = n by omega, show (3 * n + j) % 3 = j by omega]

theorem atV_ok {env : Env} {l : List E} (hv : env.vars = elV l) (n : Nat) : ∀ p ∈ atV n, p.1.eval env = xorN (limbN fun n ↦ toF (l.getD n 0)) p.2 := fun p hp ↦ by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
  show env.vars (100 + j) = _ ^^^ 0#64
  rw [hv, BitVec.xor_zero]
  unfold elV
  rw [Nat.add_sub_cancel_left]

/-- A pointer into a region. -/
theorem ev_ptrR {env : Env} {r n : Nat} {b : BitVec 64} (h : env.regions[r]? = some (b, n)) (o : Nat) : (Sym.ptr r (.ofNat o)).eval env = b + BitVec.ofNat 64 o := by
  show env.base r + BitVec.ofInt 64 (o : Int) = _
  rw [Env.base_eq h, BitVec.ofInt_natCast]

omit [Kraken.Labels] in
/-- A product and an element. -/
theorem valE_ms {l : List E} (a b z : Nat) : Round.valE (fun n ↦ toF (l.getD n 0)) [.m [a] [b], .s [z]] = toF (l.getD a 0 * l.getD b 0 + l.getD z 0) := by
  show (mul (sumE _ [a]) (sumE _ [b])).add ((sumE _ [z]).add _) = _
  rw [sumE_one, sumE_one, sumE_one, toF_step]
  exact congrArg _ (add_zeroE _)

end

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s0 st st' : MachineState}

/-- **The limbs of a checked leaf.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Went.lims {env : Env} {T : To} (W : Went k c lines bl sp' pf' pv σc env T st st') {at_ : List (Sym × List Nat)} {vs : List (RegMm × (List It × Nat) × List It × Nat)}
    {rs : List (Reg64 × List It × Nat)} (hT : T.more = lims at_ vs rs) {el : Nat → F192} (ha : ∀ p ∈ at_, p.1.eval env = xorN (limbN el) p.2) :
    (∀ p ∈ vs, XmmAt st'.data p.1 (limb (Round.valE el p.2.1.1) p.2.1.2) (limb (Round.valE el p.2.2.1) p.2.2.2)) ∧ ∀ p ∈ rs, reg st'.data p.1 = limb (Round.valE el p.2.1) p.2.2 := by
  obtain ⟨S, hm, h⟩ := W.raw
  rw [hT] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have h := List.all_eq_true.mp h1 p hp
    split at h
    · rename_i a b hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := vecOk_xmm (hm.vregs _ _ hv)
      rwa [Round.isLimb_sound ha h.1.1.1 h.1.2, Round.isLimb_sound ha h.1.1.2 h.2] at this
    · cases h
  · have h := List.all_eq_true.mp h2 p hp
    split at h
    · rename_i a hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact (hm.regs _ _ hv).trans (Round.isLimb_sound ha h.1 h.2)
    · cases h

omit [Host] in
theorem ternary_room : ∀ i < 4, ∀ b < 2 ^ (3 - i), 3 * ternary b + 3 ≤ 3 ^ (4 - i) := by decide +kernel

/-- **A turn.** -/
theorem tu_step (hp : Placed Rows.layerCode k) (he : LEntry c) {i b : Nat} (hi : i < 4) (hb : b < 2 ^ (3 - i)) {u z : BitVec 64} (hu : (u, 24 * 2 ^ (3 - i)) ∈ bl) (hz : (z, 24 * 3 ^ (4 - i)) ∈ bl) {T : Nat → Nat → E} {e f : Nat → E}
    (R : LRun c lines bl sp' pf' pv σc s0.data) (E0 : ElemsAt s0.data.dmem u (2 ^ (3 - i)) e) (E1 : ElemsAt s0.data.dmem z (3 ^ (4 - i)) f) (w : WordAt s0.data.dmem (c.l + BitVec.ofNat 64 328) 8 (3 ^ (4 - i)))
    (hT : ∀ t < 3, T t (b + 1) = e b * f (3 * ternary b + t) + T t b) (P : TuAt k c lines bl sp' pf' pv σc u z (2 ^ (3 - i)) T s0 2997 b st) :
    Eventually (step1 Host.exe) (TuAt k c lines bl sp' pf' pv σc u z (2 ^ (3 - i)) T s0 (if b + 1 = 2 ^ (3 - i) then 3163 else 2997) (b + 1)) st := by
  have Bl : BlSame bl s0.data.dmem st.data.dmem := P.ke.blk he R (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have E0 := els_keep Bl hu (fun j hj ↦ inRange_of_lt u hj) E0
  have E1 := els_keep Bl hz (fun j hj ↦ inRange_of_lt z hj) E1
  have hr := ternary_room i hi b hb
  have w : WordAt st.data.dmem (c.l + BitVec.ofNat 64 328) 8 (3 ^ (4 - i)) := w.of_agree fun t ht ↦ by
    rw [Prove.add_add_ofNat]
    exact P.ke.lst.frame _ (by omega) fun ab hab hin ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl <;> dsimp only at hin <;> omega
  obtain ⟨t1, t2, t3, t4⟩ := P.at_.run.tab he
  let l : List E := [e b, f (3 * ternary b), f (3 * ternary b + 1), f (3 * ternary b + 2), T 0 b, T 1 b, T 2 b]
  have hw := walkOk.ex (List.all_eq_true.mp (List.all_eq_true.mp oktt i (List.mem_range.mpr hi)) b (List.mem_range.mpr hb))
  refine P.at_.goW hp he [(u, 24 * 2 ^ (3 - i)), (z, 24 * 3 ^ (4 - i)), (addrOf ".LCPI228_3", 16)] (elV l) (known := [(.rsi, .lit b), (.rdx, .ptr 1 (24 * b)), (.rcx, .ptr 1 (24 * 2 ^ (3 - i))), (.rbx, .ptr 2 0), (.rax, .var 114)]) hw
    ⟨rfl, rfl, rfl, trivial⟩ (by simp only [List.all_cons, List.all_nil, Bool.and_true, To.body, toTt, decide_true]) ⟨P.at_.run.block_reg he hu, P.at_.run.block_reg he hz, t1, trivial⟩ (ap_ro (by simp; omega))
    ⟨P.rsi, P.rdx.trans (ev_ptrR rfl _).symm, P.rcx.trans (ev_ptrR rfl _).symm, P.rbx.trans ((BitVec.add_zero _).symm.trans (ev_ptrR rfl 0).symm), P.rax, trivial⟩ (allOf_of fun x hx ↦ ?_)
    ⟨(ProverX64V3Clmul.Trace.add_ofInt_zero _).symm, trivial⟩ ⟨P.v0, P.v1, P.v2, P.v3, trivial⟩ ⟨al_ok (r := 2) rfl t4, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun s5 H5 W5 ↦ .done _ ?_, trivial⟩
  · have hm : x = ⟨0, 328, 8, .lit (3 ^ (4 - i))⟩ ∨ x = ⟨3, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩ ∨ x = ⟨3, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩ ∨ (∃ j < 3, x = ⟨1, 24 * b + 8 * j, 8, .var (100 + j)⟩) ∨
        ∃ j < 9, x = ⟨2, 72 * ternary b + 8 * j, 8, .var (103 + j)⟩ := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hx
      rcases hx with ((h | h | h) | ⟨j, h, rfl⟩) | ⟨j, h, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl ⟨j, h, rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨j, h, rfl⟩)))
    rcases hm with rfl | rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · show WordAt _ _ 8 (BitVec.ofNat 64 _).toNat
      have : 3 ^ (4 - i) ≤ 3 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact w
    · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.1]
      exact t2
    · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.2]
      exact t3
    · have h := elem_limb (E0 b hb) hj
      rw [Prove.add_add_ofNat] at h
      show WordAt _ (u + _) 8 (elV l (100 + j)).toNat
      rw [show 100 + j = 100 + (3 * 0 + j) by omega, elV_at l hj]
      exact h
    · have h := elem_limb (E1 (3 * ternary b + j / 3) (by omega)) (Nat.mod_lt j (show 0 < 3 by decide))
      rw [Prove.add_add_ofNat, show 24 * (3 * ternary b + j / 3) + 8 * (j % 3) = 72 * ternary b + 8 * j by omega] at h
      show WordAt _ (z + _) 8 (elV l (103 + j)).toNat
      rw [show 103 + j = 100 + (3 * (1 + j / 3) + j % 3) by omega, elV_at l (Nat.mod_lt j (by decide))]
      have e : l.getD (1 + j / 3) 0 = f (3 * ternary b + j / 3) := by
        have : j / 3 < 3 := by omega
        generalize j / 3 = t at this
        interval_cases t <;> rfl
      rw [e]
      exact h
  obtain ⟨V, Rr⟩ := W5.lims (T := toTt i b) rfl (atV_ok (l := l) rfl 7)
  have h0 : Round.valE (fun n ↦ toF (l.getD n 0)) t0I = toF (T 0 (b + 1)) := (valE_ms 0 1 4).trans (congrArg toF (hT 0 (by decide)).symm)
  have h1 : Round.valE (fun n ↦ toF (l.getD n 0)) t1I = toF (T 1 (b + 1)) := (valE_ms 0 2 5).trans (congrArg toF (hT 1 (by decide)).symm)
  have h2 : Round.valE (fun n ↦ toF (l.getD n 0)) t2I = toF (T 2 (b + 1)) := (valE_ms 0 3 6).trans (congrArg toF (hT 2 (by decide)).symm)
  have v1 := V (.mm1, (t0I, 0), t0I, 1) (by simp)
  have v2 := V (.mm2, (t1I, 0), t1I, 1) (by simp)
  have v3 := V (.mm3, (t2I, 2), t1I, 2) (by simp)
  have v0 := V (.mm0, (t2I, 0), t2I, 1) (by simp)
  have ra := Rr (.rax, t0I, 2) (by simp)
  simp only [h0, h1, h2] at v1 v2 v3 v0 ra
  exact ⟨H5, P.ke.tt (W5.kd (rs := [.r15]) rfl (by simp [toTt, same]) (by simp [toTt]) fun _ h ↦ heap0 rfl h), (W5.reg (v := .ptr 2 0) (by simp [toTt]) (ev_ptrR rfl 0)).trans (BitVec.add_zero _),
    W5.reg (v := .ptr 1 (24 * (b + 1))) (by simp [toTt]) (ev_ptrR rfl (24 * (b + 1))), W5.reg (v := .ptr 1 (24 * 2 ^ (3 - i))) (by simp [toTt]) (ev_ptrR rfl (24 * 2 ^ (3 - i))), W5.reg (v := .lit (b + 1)) (by simp [toTt]) rfl, ra, v1, v2, v3, v0⟩

/-- **The three sums of round `i`.** -/
theorem sums_run (hp : Placed Rows.layerCode k) (he : LEntry c) {i : Nat} (hi : i < 4) {u z : BitVec 64} (hu : (u, 24 * 2 ^ (3 - i)) ∈ bl) (hz : (z, 24 * 3 ^ (4 - i)) ∈ bl) {T : Nat → Nat → E} {e f : Nat → E}
    (H : AtL k c lines bl sp' pf' pv σc 2983 s0) (rbx : reg s0.data .rbx = z) (E0 : ElemsAt s0.data.dmem u (2 ^ (3 - i)) e) (E1 : ElemsAt s0.data.dmem z (3 ^ (4 - i)) f) (w : WordAt s0.data.dmem (c.l + BitVec.ofNat 64 328) 8 (3 ^ (4 - i)))
    (w1 : WordAt s0.data.dmem (c.l + BitVec.ofNat 64 5336) 8 u.toNat) (w2 : WordAt s0.data.dmem (c.l + BitVec.ofNat 64 5344) 8 (2 ^ (3 - i))) (hT0 : ∀ t < 3, T t 0 = 0) (hT : ∀ b < 2 ^ (3 - i), ∀ t < 3, T t (b + 1) = e b * f (3 * ternary b + t) + T t b) :
    Eventually (step1 Host.exe) (TuAt k c lines bl sp' pf' pv σc u z (2 ^ (3 - i)) T s0 3163 (2 ^ (3 - i))) s0 := by
  have hN : 2 ^ (3 - i) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  have hN0 : 0 < 2 ^ (3 - i) := Nat.two_pow_pos _
  refine H.goW hp he [] (fun _ ↦ 0) (known := []) (walkOk.ex (List.all_eq_true.mp okth i (List.mem_range.mpr hi))) trivial (by simp only [List.all_cons, List.all_nil, Bool.and_true, To.body, toTh, decide_true]) trivial (fun _ _ _ _ h ↦ by cases h) trivial ⟨?_, trivial⟩ trivial trivial trivial trivial
    ⟨ours0 rfl, trivial⟩ ⟨fun s1 H1 W1 ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (BitVec.ofNat 64 _).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact w2
  have lu : (lS 5336).eval (VEnv s0.data c.dc [] [] (fun _ ↦ 0)) = u := load_ap (b := c.l) (sz := 74480) rfl w1
  have l := fun (r : RegMm) h ↦ W1.lanes (T := toTh i) (rg := []) rfl (r := r) (ls := [.lit 0, .lit 0]) h
  have P0 : TuAt k c lines bl sp' pf' pv σc u z (2 ^ (3 - i)) T s0 2997 0 s1 := by
    have z0 : toF (0 : E) = ⟨0, 0, 0⟩ := rfl
    refine ⟨H1, W1.kd (rs := [.r15]) rfl (by simp [toTh, same]) (by simp [toTh]) fun _ h ↦ heap0 rfl h, W1.sam rbx (by simp [toTh, same]), (W1.reg (v := lS 5336) (by simp [toTh]) lu).trans (BitVec.add_zero _).symm,
      W1.reg (v := .bin .add .W64 (lS 5336) (.lit (24 * 2 ^ (3 - i)))) (by simp [toTh]) (by rw [ev_bin, lu, ev_lit, ProverX64V3Clmul.Trace.add_apply]), W1.reg (v := .lit 0) (by simp [toTh]) rfl, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [hT0 0 (by decide), hT0 1 (by decide), hT0 2 (by decide), z0]
    · exact W1.reg (v := .lit 0) (by simp [toTh]) rfl
    · exact l .mm1 (by simp)
    · exact l .mm2 (by simp)
    · exact l .mm3 (by simp)
    · exact l .mm0 (by simp)
  have loop : ∀ m b, m + 1 + b = 2 ^ (3 - i) → ∀ st, TuAt k c lines bl sp' pf' pv σc u z (2 ^ (3 - i)) T s0 2997 b st → Eventually (step1 Host.exe) (TuAt k c lines bl sp' pf' pv σc u z (2 ^ (3 - i)) T s0 3163 (2 ^ (3 - i))) st := by
    intro m
    induction m with
    | zero =>
      intro b hb st P
      have := tu_step hp he hi (by omega) hu hz H.run E0 E1 w (hT b (by omega)) P
      rwa [ite_eq_left (by omega), show b + 1 = 2 ^ (3 - i) by omega] at this
    | succ m ih =>
      intro b hb st P
      refine (tu_step hp he hi (by omega) hu hz H.run E0 E1 w (hT b (by omega)) P).bind fun st' P ↦ ?_
      rw [ite_eq_right (by omega)] at P
      exact ih (b + 1) (by omega) st' P
  exact loop (2 ^ (3 - i) - 1) 0 (by omega) s1 P0

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.sums_run
