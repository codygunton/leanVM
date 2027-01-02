module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.TableWalks
import ProverAsm.Heavy

/-!
# `prove_layer`: the tables of `PowerBasis::new` (x86-64)

- `AtCall.memset`: a fill;
- `entries_run`: from `1618` to `1642`: a table's entries in the frame;
- `tables_run`: from `1605` to the call of `free` before `1661`: the 24 tables in their block.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Protocol.Compile

set_option Elab.async false

public section

section
variable [Host] {k S : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {j : Nat} {s st : MachineState} {q Q : BitVec 64} {cols : Nat → Column}

/-- **A call of `memset`** of `n` bytes at `p`, in the frame's ranges `dr` or in the call's own bytes. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.AtCall.memset {R : MachineState → Prop} (L : Lib c S) (he : LEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc "memset" j st) {p : BitVec 64} {n : Nat} (hdi : reg st.data .rdi = p)
    (hn : (reg st.data .rdx).toNat = n) (hpos : 0 < n) (hnw : NoWrap p n) {dr : List (Nat × Nat)} (hd : ∀ q, InRange p n q → Dst c bl dr q) (hlow : (0, 16) ∈ dr)
    (cont : ∀ st', AtL k c lines bl sp' pf' pv σc j st' → Kp c σc dr (fun _ ↦ False) (InRange p n) σc st st' → BytesAt st'.data.dmem p (List.replicate n (UInt8.ofNat (reg st.data .rsi).toNat)) → Reaches s st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hoff : ∀ q, InRange p n q → ¬scratchRet c.m0 c.N q ∨ InRange c.l 74480 q := fun q hq ↦ by
    rcases hd q hq with ⟨_, _, j, hj, _, _, _, rfl⟩ | hq
    · exact .inr (inRange_of_lt _ hj)
    · exact .inl (ours_stk he H.run hq)
  refine withReach (P := fun st' ↦ AtL k c lines bl sp' pf' pv σc j st' ∧ Kp c σc dr (fun _ ↦ False) (InRange p n) σc st st' ∧ BytesAt st'.data.dmem p (List.replicate n (UInt8.ofNat (reg st.data .rsi).toNat)))
    (fun R hR ↦ H.run.memset L.memset L.fits he H.rsp H.df H.pc hdi hn hpos hnw hd hlow fun st' h1 h2 h3 h4 h5 ↦ hR st' ⟨⟨⟨h4.rsp, (h2 .rbp rfl).trans H.rbp, h4.df, ?_, h3⟩, h1.trans H.ret⟩, ⟨h2, h4⟩, h5⟩)
    fun st' ⟨h1, h2, h3⟩ hre ↦ cont st' h1 h2 h3 (h0.trans hre)
  exact saved_keep' he H.run H.saved h4 fun q hq ↦ hq.elim False.elim (hoff q)

/-- An array of a block that a stretch does not write. -/
theorem Arr.kb {w n : Nat} {f : Nat → Nat} {b : Region} {rs : List Reg64} {dr : List (Nat × Nat)} {D : BitVec 64 → Prop} (h : Arr w s.data.dmem b.1 n f) (he : LEntry c) (R : LRun c lines bl sp' pf' pv σc s.data) (hb : b ∈ bl) (hn : w * n ≤ b.2)
    (K : Ke c rs dr (fun _ ↦ False) D σc σc s st) (hD : ∀ q, InRange b.1 b.2 q → ¬D q) : Arr w st.data.dmem b.1 n f := h.agree fun j hj ↦
  (K.blk he R (bl' := [b]) (fun _ h ↦ List.mem_singleton.mp h ▸ hb) fun _ h q hq ↦ ⟨id, hD q (List.mem_singleton.mp h ▸ hq)⟩) _ (List.mem_singleton_self _) _ (inRange_of_lt _ (by omega))

omit [Host] in
/-- A part of the frame does not wrap. -/
theorem fr_nw [Kraken.Labels] (he : LEntry c) {o n : Nat} (h : o + n ≤ 74480) : NoWrap (c.l + BitVec.ofNat 64 o) n := by
  have hl := he.l_ok
  have := (rspOf c.m0).isLt
  unfold NoWrap
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.le_of_lt (BitVec.isLt _)
  · rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega

/-! ## The entries of a table -/

omit [Host] in
theorem ctz_lt : ∀ b < 256, 0 < b → ctz b < 8 := fun b h1 h2 ↦ (byte_bits b h1 h2).1

omit [Host] in
theorem tcS_ap [Kraken.Labels] {env : Env} {i : Nat} (rax : env.regs .rax = BitVec.ofNat 64 (8 * i)) (z : Nat) : (tcS z).eval env = BitVec.ofNat 64 (8 * i + z) := by
  unfold tcS
  by_cases h : z = 0
  · rw [ite_eq_left h, ev_reg, rax, h, Nat.add_zero]
  · rw [ite_eq_right h, aS, ev_bin, ev_reg, rax, ev_lit, ProverX64V3Clmul.Trace.add_ofNat_apply]

/-- **Entry `b` of table `i`.** -/
theorem entry_run (hp : Placed Rows.layerCode k) (he : LEntry c) (hq : (q, 9216) ∈ bl) {i b : Nat} (hi : i < 24) (hb0 : 0 < b) (hb : b < 256) (H : AtL k c lines bl sp' pf' pv σc 1618 st) (hA : Arr 8 st.data.dmem q 1152 (colF cols))
    (rbx : reg st.data .rbx = q) (rax : reg st.data .rax = BitVec.ofNat 64 (8 * i)) (r12 : reg st.data .r12 = 9223372036854775808#64) (rcx : reg st.data .rcx = BitVec.ofNat 64 b) (rdx : reg st.data .rdx = c.l + BitVec.ofNat 64 (11472 + 24 * b))
    (hT : Arr 8 st.data.dmem (c.l + BitVec.ofNat 64 11472) (3 * b) (tbF cols i)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc (if b = 255 then 1642 else 1618) st' ∧ Ke c teR [(0, 16), (11472, 17616)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st' ∧ reg st'.data .r12 = 9223372036854775808#64 ∧
      reg st'.data .rcx = BitVec.ofNat 64 (b + 1) ∧ reg st'.data .rdx = c.l + BitVec.ofNat 64 (11472 + 24 * (b + 1)) ∧ Arr 8 st'.data.dmem (c.l + BitVec.ofNat 64 11472) (3 * (b + 1)) (tbF cols i)) st := by
  have hz := ctz_lt b hb hb0
  have he1 : b &&& (b - 1) < b := (byte_bits b hb hb0).2.1
  have hS : Sub (q, 9216) q 9216 := Sub.refl _
  have hw := walkOk.ex (List.all_eq_true.mp okte (b - 1) (List.mem_range.mpr (by omega)))
  rw [show b - 1 + 1 = b by omega] at hw
  have tc : (tcS (ctz b)).eval (VEnv st.data c.dc [(q + BitVec.ofNat 64 (48 * (8 * i + ctz b)), 48)] [1] fun _ ↦ 0) = BitVec.ofNat 64 (8 * i + ctz b) := tcS_ap rax _
  refine H.goW hp he [(q + BitVec.ofNat 64 (48 * (8 * i + ctz b)), 48)] (fun _ ↦ 0) (known := [(.rcx, .lit b), (.rdx, .ptr 0 (.ofNat (11472 + 24 * b))), (.r12, .lit 9223372036854775808)]) hw ⟨rfl, trivial⟩
    (by simp only [List.all_cons, List.all_nil, Bool.and_true, To.body, toTe, decide_true]) ⟨hS.reg he H.run hq (by decide) (by omega), trivial⟩ (ap_one _ _) ⟨rcx, ?_, r12, trivial⟩ trivial ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩
    ⟨fun st1 H1 W1 ↦ .done _ ⟨H1, W1.kc (rs := teR) rfl (by simp [toTe, same, teR]) (by simp) ?_ fun _ h ↦ absurd h (heap0 rfl), ?_, W1.reg (v := .lit (b + 1)) (by simp [toTe]) rfl, ?_, ?_⟩, trivial⟩
  · exact rdx.trans (congrArg (c.l + ·) (BitVec.ofInt_natCast 64 _).symm)
  · dsimp only
    unfold teA aS
    rw [ev_bin, ev_reg, env_reg, rbx, ev_bin, ev_bin, ev_bin, tc, ev_lit, ev_lit, sh4_ap _ (by omega), ProverX64V3Clmul.Trace.add_apply]
    exact (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm
  · dsimp only
    rw [ev_and, ev_not, ev_not, ev_cmp, ev_cmp, tc, ev_lit, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide), ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    simp
    omega
  · intro ab hab
    obtain rfl := List.mem_singleton.mp hab
    exact ⟨(11472, 17616), by simp, by show 11472 ≤ _; omega, by show _ ≤ 17616; omega⟩
  · exact W1.reg (v := .lit 9223372036854775808) (by simp [toTe]) rfl
  · exact W1.reg (v := .ptr 0 (.ofNat (11472 + 24 * (b + 1)))) (by simp [toTe]) (congrArg (c.l + ·) (BitVec.ofInt_natCast 64 _))
  · intro n hn
    by_cases h : n < 3 * b
    · refine (hT n h).of_agree fun t ht ↦ ?_
      rw [Prove.add_add_ofNat, Prove.add_add_ofNat]
      refine W1.lst.frame _ (by omega) fun ab hab hin ↦ ?_
      rcases List.mem_cons.mp hab with rfl | hab
      · dsimp only at hin; omega
      · obtain rfl := List.mem_singleton.mp hab
        dsimp only at hin; omega
    · obtain ⟨t, rfl⟩ : ∃ t, n = 3 * b + t := ⟨n - 3 * b, by omega⟩
      have ht : t < 3 := by omega
      have l0 : (Sym.load 0 (11472 + 24 * (b &&& (b - 1)) + 8 * t) 8).eval (VEnv st.data c.dc [(q + BitVec.ofNat 64 (48 * (8 * i + ctz b)), 48)] [1] fun _ ↦ 0) = table cols i (b &&& (b - 1)) t := by
        rw [ev_loadE]
        refine load_ap (b := c.l) (sz := 74480) rfl ?_
        have := hT (3 * (b &&& (b - 1)) + t) (by omega)
        unfold tbF at this
        rw [Prove.add_add_ofNat, show (3 * (b &&& (b - 1)) + t) / 3 = b &&& (b - 1) by omega, show (3 * (b &&& (b - 1)) + t) % 3 = t by omega, show 11472 + 8 * (3 * (b &&& (b - 1)) + t) = 11472 + 24 * (b &&& (b - 1)) + 8 * t by omega] at this
        exact this
      have l1 : (Sym.load 1 (24 + 8 * t) 8).eval (VEnv st.data c.dc [(q + BitVec.ofNat 64 (48 * (8 * i + ctz b)), 48)] [1] fun _ ↦ 0) = (cols (8 * i + ctz b)).2 t := by
        have := col_load (env := VEnv st.data c.dc [(q + BitVec.ofNat 64 (48 * (8 * i + ctz b)), 48)] [1] fun _ ↦ 0) (i := 1) (j := t + 3) hA rfl (by omega) (by omega)
        rwa [cw_hi ht, show 8 * (t + 3) = 24 + 8 * t by omega] at this
      have := W1.fw (o := 11472 + 24 * b + 8 * t) (v := .bin .xor .W64 (.load 0 (11472 + 24 * (b &&& (b - 1)) + 8 * t) 8) (.load 1 (24 + 8 * t) 8)) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩) (x := table cols i b t)
        (by rw [ev_bin, xor_ap, l0, l1, (table_rec cols i).2 b hb hb0]; rfl)
      unfold tbF
      rw [Prove.add_add_ofNat, show (3 * b + t) / 3 = b by omega, show (3 * b + t) % 3 = t by omega, show 11472 + 8 * (3 * b + t) = 11472 + 24 * b + 8 * t by omega]
      exact this

/-- **The entries of table `i`.** -/
theorem entries_run (hp : Placed Rows.layerCode k) (he : LEntry c) (Hs : LRun c lines bl sp' pf' pv σc s.data) (hq : (q, 9216) ∈ bl) {i : Nat} (hi : i < 24) (hA : Arr 8 s.data.dmem q 1152 (colF cols)) (rbx : reg s.data .rbx = q)
    (rax : reg s.data .rax = BitVec.ofNat 64 (8 * i)) : ∀ m b, m + 1 + b = 256 → 0 < b → ∀ st, AtL k c lines bl sp' pf' pv σc 1618 st → Ke c teR [(0, 16), (11472, 17616)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st →
      reg st.data .r12 = 9223372036854775808#64 → reg st.data .rcx = BitVec.ofNat 64 b → reg st.data .rdx = c.l + BitVec.ofNat 64 (11472 + 24 * b) → Arr 8 st.data.dmem (c.l + BitVec.ofNat 64 11472) (3 * b) (tbF cols i) →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 1642 st' ∧ Ke c teR [(0, 16), (11472, 17616)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st' ∧ Arr 8 st'.data.dmem (c.l + BitVec.ofNat 64 11472) 768 (tbF cols i)) st := by
  intro m
  induction m with
  | zero | succ m ih => ?_
  all_goals
    intro b hb hb0 st H K r12 rcx rdx hT
    have step := entry_run hp he hq hi hb0 (by omega) H (Arr.kb (b := (q, 9216)) hA he Hs hq (Nat.le_refl 9216) K fun _ _ ↦ id) ((K.regs .rbx (by simp [teR])).trans rbx) ((K.regs .rax (by simp [teR])).trans rax) r12 rcx rdx hT
  · obtain rfl : b = 255 := by omega
    exact step.mono fun st' ⟨h1, h2, _, _, _, h6⟩ ↦ ⟨h1, K.tt h2, h6⟩
  · refine step.bind fun st' ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ?_
    rw [ite_eq_right (by omega)] at h1
    exact ih (b + 1) (by omega) (by omega) st' h1 (K.tt h2) h3 h4 h5 h6

/-! ## The loop over the tables -/

omit [Host] in
/-- A range of the frame may be written. -/
theorem fr_dst {o n : Nat} {dr : List (Nat × Nat)} (h16 : 16 ≤ o) (ho : o + n ≤ 74480) (hd : (o, o + n) ∈ dr) : ∀ a, InRange (c.l + BitVec.ofNat 64 o) n a → Dst c bl dr a := fun a ha ↦ by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange ha
  exact .inl ⟨_, hd, o + i, by omega, by omega, by show o ≤ _; omega, by show _ < o + n; omega, by rw [Prove.add_add_ofNat]⟩

omit [Host] in
theorem fr_map [Kraken.Labels] (he : LEntry c) {d : MachineData} (R : LRun c lines bl sp' pf' pv σc d) {o n : Nat} (ho : o + n ≤ 74480) : Mapped d.dmem (c.l + BitVec.ofNat 64 o) n := fun i hi ↦ by
  rw [Prove.add_add_ofNat]
  exact R.stackMapped he (he.stk_ret (he.frameOk.1.frame_stack (show o + i < 74480 by omega)))

omit [Host] in
/-- Words that are zero. -/
theorem zero_arr {d : DataMem} {p : BitVec 64} {n : Nat} (h : BytesAt d p (List.replicate (8 * n) 0)) : Arr 8 d p n fun _ ↦ 0 := fun i hi ↦ by
  refine wordAt_of_digits (Nat.two_pow_pos 64) fun t ht ↦ ?_
  rw [Prove.add_add_ofNat]
  refine (h (8 * i + t) (by rw [List.length_replicate]; omega)).trans ?_
  rw [List.getElem_replicate, Nat.zero_div]
  rfl

/-- The frame's ranges that the loop writes. -/
@[expose] def tbDR : List (Nat × Nat) := [(0, 16), (11472, 17616), (49872, 56016)]

/-- **The first `i` tables are made.** -/
structure TbAt [Host] (c : LCall) (σc : RtState) (Q : BitVec 64) (cols : Nat → Column) (s : MachineState) (i : Nat) (st : MachineState) : Prop where
  ke : Ke c [.rbx] tbDR (fun _ ↦ False) (InRange Q 147456) σc σc s st
  r12 : reg st.data .r12 = 9223372036854775808#64
  arr : Arr 8 st.data.dmem Q (768 * i) fun n ↦ tbF cols (n / 768) (n % 768)

theorem wd {rs : List Reg64} {D : BitVec 64 → Prop} {dr : List (Nat × Nat)} {a b : MachineState} (K : Ke c rs dr (fun _ ↦ False) (fun _ ↦ False) σc σc a b) (hr : .rbx ∈ rs) (hd : ∀ ab ∈ dr, ab ∈ tbDR) : Ke c [.rbx] tbDR (fun _ ↦ False) D σc σc a b :=
  K.mono (fun _ h ↦ List.mem_singleton.mp h ▸ hr) hd (fun _ h ↦ h) fun _ h ↦ h.elim

omit [Host] in
theorem tbd_ap : ∀ i < 24, BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 11) = BitVec.ofNat 64 (6144 * i) := by decide +kernel

/-- **Table `i` in the frame.** -/
theorem table_make (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (hq : (q, 9216) ∈ bl) {i : Nat} (hi : i < 24) (H : AtL k c lines bl sp' pf' pv σc j st)
    (hj : j = 1605 ∧ i = 0 ∨ j = 1608 ∧ reg st.data .rdi = c.l + BitVec.ofNat 64 11472 ∧ reg st.data .r15 = BitVec.ofNat 64 i) (r12 : reg st.data .r12 = 9223372036854775808#64) (hA : Arr 8 st.data.dmem q 1152 (colF cols)) (rbx : reg st.data .rbx = q) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 1642 st' ∧ Ke c [.rbx] tbDR (fun _ ↦ False) (fun _ ↦ False) σc σc st st' ∧ reg st'.data .r13 = c.l + BitVec.ofNat 64 11472 ∧ reg st'.data .r14 = BitVec.ofNat 64 (i + 1) ∧
      reg st'.data .r15 = BitVec.ofNat 64 i ∧ Arr 8 st'.data.dmem (c.l + BitVec.ofNat 64 11472) 768 (tbF cols i)) st := by
  have g := H.got he (f := "memset") (by decide)
  have enter : ∀ {R : MachineState → Prop}, (∀ st1, AtCall k c lines bl sp' pf' pv σc "memset" 1614 st1 →
      Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc [(gotAddr "memset", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 1614)).toBitVec) (toTbA i (.lit i)) st st1 → Eventually (step1 Host.exe) R st1) → Eventually (step1 Host.exe) R st := by
    intro R cont
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩
    · exact H.go hp he [(gotAddr "memset", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 1614)).toBitVec (known := []) (walkOk.ex oktbA0) ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "memset" (r := 1) (by decide) rfl, trivial⟩ trivial
        ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ cont st1 (W1.call he H (ours0 rfl) (l := "memset") (j := 1614) rfl rfl) W1, trivial⟩
    · exact H.go hp he [(gotAddr "memset", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 1614)).toBitVec (known := [(.rdi, .ptr 0 11472), (.r15, .lit i)]) (walkOk.ex (List.all_eq_true.mp oktbA i (List.mem_range.mpr hi))) ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp))
        ⟨h1, h2, trivial⟩ ⟨g.2, trivial⟩ trivial ⟨got_al "memset" (r := 1) (by decide) rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ cont st1 (W1.call he H (ours0 rfl) (l := "memset") (j := 1614) rfl rfl) W1, trivial⟩
  refine enter fun st1 H1 W1 ↦ ?_
  refine H1.memset L he W1.reach (p := c.l + BitVec.ofNat 64 11472) (n := 6144) (W1.reg (v := .ptr 0 11472) (by simp [toTbA]) rfl) (by rw [W1.reg (r := .rdx) (v := .lit 6144) (by simp [toTbA]) rfl]; rfl) (by decide) (fr_nw he (by decide)) (dr := [(0, 16), (11472, 17616)])
    (fr_dst (by decide) (by decide) (by simp)) (List.mem_cons_self ..) fun st2 H2 K2 B2 _ ↦ ?_
  rw [W1.reg (r := .rsi) (v := .lit 0) (by simp [toTbA]) rfl] at B2
  have Z2 : Arr 8 st2.data.dmem (c.l + BitVec.ofNat 64 11472) 768 fun _ ↦ 0 := zero_arr B2
  have K12 := W1.andThen rfl (rs := [.rbx, .r12]) (by simp [toTbA, same]) ((K2.ke [.rbx, .r12]).dropFr he (by decide))
  refine H2.goW hp he [] (fun _ ↦ 0) oktbB trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st3 H3 W3 ↦ ?_, trivial⟩
  have r15₂ : reg st2.data .r15 = BitVec.ofNat 64 i := (K2.regs .r15 rfl).trans (W1.reg (v := .lit i) (by simp [toTbA]) rfl)
  have K3 := W3.kf (rs := [.rbx, .r12, .r13, .r14, .r15]) (by simp [toTbB, same])
  have e3 := fun (x : Reg64) (h : x ∈ [Reg64.rbx, .r12, .r13, .r14, .r15]) ↦ K3.regs x h
  have hA3 : Arr 8 st3.data.dmem q 1152 (colF cols) := Arr.ke (Arr.ke hA he H.run hq K12) he H2.run hq K3
  have rbx₃ : reg st3.data .rbx = q := (e3 .rbx (by simp)).trans ((K12.regs .rbx (by simp)).trans rbx)
  have Z3 : Arr 8 st3.data.dmem (c.l + BitVec.ofNat 64 11472) (3 * 1) (tbF cols i) := fun n hn ↦ by
    have := Z2.fr W3.lst (by decide) (fun ab hab ↦ by obtain rfl := List.mem_singleton.mp hab; exact .inl (by decide)) n (by omega)
    unfold tbF
    rw [show n / 3 = 0 by omega, (table_rec cols i).1]
    exact this
  refine (entries_run hp he (s := st3) H3.run hq hi hA3 rbx₃ (W3.reg (v := .bin .mul .W64 (.reg .r15) (.lit 8)) (by simp [toTbB]) (by ev [r15₂]; rw [Nat.mul_comm])) 254 1 (by decide) (by decide) st3 H3
    (Ke.start he H3 _ (by simp)) ((e3 .r12 (by simp)).trans ((K12.regs .r12 (by simp)).trans r12)) (W3.reg (v := .lit 1) (by simp [toTbB]) rfl) (W3.reg (v := .ptr 0 11496) (by simp [toTbB]) rfl)
    Z3).mono fun st4 ⟨H4, K4, T4⟩ ↦ ?_
  refine ⟨H4, ((wd K12 (by simp) (by simp [toTbA, tbDR])).tt (wd K3 (by simp) (by simp [tbDR]))).tt (wd K4 (by simp [teR]) (by simp [tbDR])), (K4.regs .r13 (by simp [teR])).trans ((e3 .r13 (by simp)).trans ((K2.regs .r13 rfl).trans (W1.reg (v := .ptr 0 11472) (by simp [toTbA]) rfl))),
    (K4.regs .r14 (by simp [teR])).trans ((e3 .r14 (by simp)).trans ((K2.regs .r14 rfl).trans (W1.reg (v := .lit (i + 1)) (by simp [toTbA]) rfl))), (K4.regs .r15 (by simp [teR])).trans ((e3 .r15 (by simp)).trans r15₂), T4⟩

/-- Words of the tables' block across a stretch that writes no block. -/
theorem tb_keep {n : Nat} {f : Nat → Nat} {rs : List Reg64} {dr : List (Nat × Nat)} (h : Arr 8 s.data.dmem Q n f) (hn : n ≤ 18432) (he : LEntry c) (R : LRun c lines bl sp' pf' pv σc s.data) (hQ : (Q, 147456) ∈ bl)
    (K : Ke c rs dr (fun _ ↦ False) (fun _ ↦ False) σc σc s st) : Arr 8 st.data.dmem Q n f :=
  Arr.kb (b := (Q, 147456)) h he R hQ (by show 8 * n ≤ 147456; omega) K fun _ _ ↦ id

/-- **Table `i` goes to its place.** -/
theorem table_put (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (hQ : (Q, 147456) ∈ bl) {i : Nat} (hi : i < 24) (H : AtL k c lines bl sp' pf' pv σc 1642 st) (r13 : reg st.data .r13 = c.l + BitVec.ofNat 64 11472)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 (i + 1)) (r15 : reg st.data .r15 = BitVec.ofNat 64 i) (hT : Arr 8 st.data.dmem (c.l + BitVec.ofNat 64 11472) 768 (tbF cols i)) (hw : FWs c st.data.dmem [(112, Q)])
    (hO : Arr 8 st.data.dmem Q (768 * i) fun n ↦ tbF cols (n / 768) (n % 768)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc (if i = 23 then 1659 else 1608) st' ∧ TbAt c σc Q cols st (i + 1) st' ∧ reg st'.data .rdi = c.l + BitVec.ofNat 64 11472 ∧ reg st'.data .r15 = BitVec.ofNat 64 (i + 1)) st := by
  have hl := he.l_ok
  have hrl := (rspOf c.m0).isLt
  have hQr := H.run.block_reg he hQ
  have hQn : Q.toNat + 147456 ≤ 2 ^ 64 := hQr.2.2.1
  have g := H.got he (f := "memcpy") (by decide)
  -- the table goes to the frame's second place
  refine H.go hp he [(gotAddr "memcpy", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 1648)).toBitVec (known := []) oktbC ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "memcpy" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H (ours0 rfl) (l := "memcpy") (j := 1648) rfl rfl
  have hT1 : Arr 8 st1.data.dmem (c.l + BitVec.ofNat 64 11472) 768 (tbF cols i) := hT.fr W1.lst (by decide) fun ab hab ↦ by obtain rfl := List.mem_singleton.mp hab; exact .inl (by decide)
  have m1 := fr_map he H1.run (o := 11472) (n := 6144) (by decide)
  refine H1.memcpy L he W1.reach (p := c.l + BitVec.ofNat 64 49872) (a := c.l + BitVec.ofNat 64 11472) (n := 6144) (W1.reg (v := .ptr 0 49872) (by simp [toTbC]) rfl) (W1.reg (v := .reg .r13) (by simp [toTbC]) r13)
    (by rw [W1.reg (r := .rdx) (v := .lit 6144) (by simp [toTbC]) rfl]; rfl) (by decide) (fr_nw he (by decide)) m1 (fr_nw he (by decide)) (by unfold Apart; rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)]; omega)
    (dr := [(0, 16), (49872, 56016)]) (fr_dst (by decide) (by decide) (by simp)) (List.mem_cons_self ..) fun st2 H2 K2 B2 R2 ↦ ?_
  have hT2 : Arr 8 st2.data.dmem (c.l + BitVec.ofNat 64 49872) 768 (tbF cols i) := hT1.move fun t ht ↦ copy_get B2 m1 (by omega)
  have K12 := W1.andThen rfl (rs := [.rbx, .r13, .r14]) (by simp [toTbC, same]) ((K2.ke [.rbx, .r13, .r14]).dropFr he (by decide))
  -- and from there to its place in the block
  have hw2 := (K12.fw hw).get 0 rfl
  refine H2.go hp he [] [] (vals [Q]) (Host.addrOf (k + 1654)).toBitVec (known := [(.r15, .label "memcpy")]) (lb := []) (al := []) oktbD trivial trivial (fun _ _ _ _ h ↦ by cases h) ⟨(K2.regs .r15 rfl).trans (W1.reg (v := .label "memcpy") (by simp [toTbC]) rfl), trivial⟩
    ⟨hw2, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st3 W3 _ ↦ ?_, trivial⟩
  have H3 := W3.call he H2 (ours0 rfl) (l := "memcpy") (j := 1654) rfl rfl
  have hT3 : Arr 8 st3.data.dmem (c.l + BitVec.ofNat 64 49872) 768 (tbF cols i) := hT2.fr W3.lst (by decide) fun ab hab ↦ by obtain rfl := List.mem_singleton.mp hab; exact .inl (by decide)
  have m3 := fr_map he H3.run (o := 49872) (n := 6144) (by decide)
  have r12₂ : reg st2.data .r12 = BitVec.ofNat 64 i := (K2.regs .r12 rfl).trans (W1.reg (v := .reg .r15) (by simp [toTbC]) r15)
  have hnQ : NoWrap (Q + BitVec.ofNat 64 (6144 * i)) 6144 := by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have hin : ∀ a, InRange (Q + BitVec.ofNat 64 (6144 * i)) 6144 a → InRange Q 147456 a := fun a ha ↦ inRange_sub ha (by omega)
  refine H3.memcpy L he (R2.trans W3.reach) (p := Q + BitVec.ofNat 64 (6144 * i)) (a := c.l + BitVec.ofNat 64 49872) (n := 6144) (W3.reg (v := aS (.var 0) (.bin .shl .W64 (aS (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))) (.lit 11))) (by simp [toTbD]) ?_)
    (W3.reg (v := .ptr 0 49872) (by simp [toTbD]) rfl) (by rw [W3.reg (r := .rdx) (v := .lit 6144) (by simp [toTbD]) rfl]; rfl) (by decide) hnQ m3 (fr_nw he (by decide))
    (Or.symm (apart_of_off hnQ (fr_nw he (by decide)) (by decide) (by decide) fun a h1 h2 ↦ hQr.2.2.2 a (hin a h1) (inRange_sub h2 (by decide)))) (dr := [(0, 16)]) (fun a ha ↦ .inr (.inr ⟨_, hQ, hin a ha⟩)) (List.mem_cons_self ..) fun st4 H4 K4 B4 _ ↦ ?_
  · unfold aS
    rw [ev_bin, ev_bin, ev_bin, ev_bin, ev_reg, env_reg, r12₂, ev_var, env_var, ev_lit, ev_lit, tbd_ap i hi]
    exact ProverX64V3Clmul.Trace.add_apply _ _
  have K34 := W3.andThen rfl (rs := [.rbx, .r13, .r14]) (by simp [toTbD, same]) (K4.ke [.rbx, .r13, .r14])
  have n4 : Arr 8 st4.data.dmem (Q + BitVec.ofNat 64 (6144 * i)) 768 (tbF cols i) := hT3.move fun t ht ↦ copy_get B4 m3 (by omega)
  have o3 : Arr 8 st3.data.dmem Q (768 * i) fun n ↦ tbF cols (n / 768) (n % 768) := by
    have o2 := tb_keep hO (by omega) he H.run hQ K12
    exact o2.agree fun t ht ↦ (W3.blocks he H2.run (bl' := [(Q, 147456)]) (fun _ h ↦ List.mem_singleton.mp h ▸ hQ) fun _ _ _ _ ↦ heap0 rfl) _ (List.mem_singleton_self _) _ (inRange_of_lt _ (by show t < 147456; omega))
  have t4 : Arr 8 st4.data.dmem Q (768 * (i + 1)) fun n ↦ tbF cols (n / 768) (n % 768) := fun n hn ↦ by
    by_cases h : n < 768 * i
    · refine (o3 n h).of_agree fun t ht ↦ ?_
      rw [Prove.add_add_ofNat]
      exact H3.run.block_keep he hQ K4.lst (inRange_of_lt _ (by show _ < 147456; omega)) id (not_part (by omega) (by omega) (by omega))
    · have := n4 (n - 768 * i) (by omega)
      rw [Prove.add_add_ofNat, show 6144 * i + 8 * (n - 768 * i) = 8 * n by omega] at this
      beta_reduce
      rw [show n / 768 = i by omega, show n % 768 = n - 768 * i by omega]
      exact this
  have K : Ke c [.rbx] tbDR (fun _ ↦ False) (InRange Q 147456) σc σc st st4 :=
    (wd K12 (by simp) (by simp [toTbC, tbDR])).tt (K34.mono (by simp) (by simp [toTbD, tbDR]) (fun _ h ↦ h) hin)
  -- the next table
  have e : ∀ r ∈ [Reg64.rbx, .r13, .r14], reg st4.data r = reg st.data r := fun r h ↦ (K34.regs r h).trans (K12.regs r h)
  refine H4.goW hp he [] (fun _ ↦ 0) (known := [(.r13, .ptr 0 11472), (.r14, .lit (i + 1))]) (walkOk.ex (List.all_eq_true.mp oktbE i (List.mem_range.mpr hi))) trivial (by simp only [List.all_cons, List.all_nil, Bool.and_true, To.body, toTbE, decide_true]) trivial (fun _ _ _ _ h ↦ by cases h)
    ⟨(e .r13 (by simp)).trans r13, (e .r14 (by simp)).trans r14, trivial⟩ trivial trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st5 H5 W5 ↦ .done _ ⟨H5, ?_, W5.reg (v := .ptr 0 11472) (by simp [toTbE]) rfl, W5.reg (v := .lit (i + 1)) (by simp [toTbE]) rfl⟩, trivial⟩
  have K5 := W5.kf (rs := [.rbx]) (by simp [toTbE, same])
  have t5 := tb_keep t4 (by omega) he H4.run hQ K5
  have r5 : reg st5.data .r12 = 9223372036854775808#64 := W5.reg (v := .lit 9223372036854775808) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))) rfl
  exact ⟨K.tt (wd K5 (by simp) (by simp [tbDR])), r5, t5⟩

/-- **The tables**, from the loop's entry to its end. -/
theorem tables_run (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (Hs : AtL k c lines bl sp' pf' pv σc 1605 s) (hq : (q, 9216) ∈ bl) (hQ : (Q, 147456) ∈ bl) (r12 : reg s.data .r12 = 9223372036854775808#64) (rbx : reg s.data .rbx = q)
    (hA : Arr 8 s.data.dmem q 1152 (colF cols)) (hw : FWs c s.data.dmem [(112, Q)]) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 1659 st' ∧ TbAt c σc Q cols s 24 st') s := by
  have off : ∀ a, InRange q 9216 a → ¬InRange Q 147456 a := fun a ha ↦ Hs.run.blk_off he hQ hq (fun e ↦ by cases e) ha
  have step : ∀ i < 24, ∀ j st, AtL k c lines bl sp' pf' pv σc j st → (j = 1605 ∧ i = 0 ∨ j = 1608 ∧ reg st.data .rdi = c.l + BitVec.ofNat 64 11472 ∧ reg st.data .r15 = BitVec.ofNat 64 i) → TbAt c σc Q cols s i st →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc (if i = 23 then 1659 else 1608) st' ∧ TbAt c σc Q cols s (i + 1) st' ∧ reg st'.data .rdi = c.l + BitVec.ofNat 64 11472 ∧ reg st'.data .r15 = BitVec.ofNat 64 (i + 1)) st := by
    intro i hi j st H hj P
    have hA1 := Arr.kb (b := (q, 9216)) hA he Hs.run hq (Nat.le_refl 9216) P.ke off
    refine (table_make hp L he hq hi H hj P.r12 hA1 ((P.ke.regs .rbx (by simp)).trans rbx)).bind fun st1 ⟨H1, K1, a13, a14, a15, T1⟩ ↦ ?_
    have K1' := P.ke.tt (wd (D := InRange Q 147456) K1 (by simp) fun _ h ↦ h)
    have O1 := tb_keep P.arr (by omega) he H.run hQ K1
    exact (table_put hp L he hQ hi H1 a13 a14 a15 T1 (K1'.fw hw) O1).mono fun st2 ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, ⟨K1'.tt h2.ke, h2.r12, h2.arr⟩, h3, h4⟩
  have P0 : TbAt c σc Q cols s 0 s := ⟨Ke.start he Hs _ (by simp [tbDR]), r12, fun _ h ↦ absurd h (by omega)⟩
  have loop : ∀ m i, m + 1 + i = 24 → ∀ st, AtL k c lines bl sp' pf' pv σc 1608 st → reg st.data .rdi = c.l + BitVec.ofNat 64 11472 → reg st.data .r15 = BitVec.ofNat 64 i → TbAt c σc Q cols s i st →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 1659 st' ∧ TbAt c σc Q cols s 24 st') st := by
    intro m
    induction m with
    | zero =>
      intro i hi st H h1 h2 P
      obtain rfl : i = 23 := by omega
      exact (step 23 (by decide) 1608 st H (.inr ⟨rfl, h1, h2⟩) P).mono fun _ h ↦ ⟨h.1, h.2.1⟩
    | succ m ih =>
      intro i hi st H h1 h2 P
      refine (step i (by omega) 1608 st H (.inr ⟨rfl, h1, h2⟩) P).bind fun st' ⟨g1, g2, g3, g4⟩ ↦ ?_
      rw [ite_eq_right (by omega)] at g1
      exact ih (i + 1) (by omega) st' g1 g3 g4 g2
  exact (step 0 (by decide) 1605 s Hs (.inl ⟨rfl, rfl⟩) P0).bind fun st' ⟨g1, g2, g3, g4⟩ ↦ loop 22 1 (by decide) st' g1 g3 g4 g2


end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.tables_run
