module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PackRun

/-!
# `prove_layer`: the packs' coefficients in their block (x86-64)

`packs_reduced`: from `At883` to `At959`: the first `47` of each pack's `48` sums, reduced, are in a new block, and the total, the groups and the tasks' weights are freed; or the allocation was refused.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.FieldE (F192Unreduced)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The frame's words while the packs are reduced. -/
abbrev Wpk [Kraken.Labels] (c : LCall) (P : Nat) (rounds wt ob sb q pp : BitVec 64) : List (Nat × BitVec 64) := (616, pp) :: Wsm c P rounds wt ob sb q

/-- **`n` packs are in the block `pp`**, since the memory `d0`. -/
structure PpAt [Host] (k : Nat) (c : LCall) (P : Nat) (rounds wt ob sb q tot pp : BitVec 64) (V : ℕ → F192Unreduced) (lines : Nat → BitVec 64 × Nat) (d0 : DataMem) (i n : Nat) (σ : RtState) (st : MachineState) : Prop where
  at_ : AtL k c lines ((pp, 36096) :: (tot, 73728) :: blG c P rounds wt ob sb) c.sp c.pf c.h.proof σ i st
  words : FWs c st.data.dmem (Wpk c P rounds wt ob sb q pp)
  kept : BlSame ((tot, 73728) :: blG c P rounds wt ob sb) d0 st.data.dmem
  r12 : reg st.data .r12 = tot + BitVec.ofNat 64 (2304 * n)
  r14 : reg st.data .r14 = BitVec.ofNat 64 n
  r15 : reg st.data .r15 = tot
  rows : ∀ q < n, EsF st.data.dmem (pp + BitVec.ofNat 64 (1128 * q)) 47 (redE V q)

end

public section

section
variable [Host] {k S : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {f : Nat → E} {j o : Nat}

omit [Host] in
/-- Copied elements. -/
theorem EsF.copy {d d0 : DataMem} {a b : BitVec 64} (hf : EsF d0 b 47 f) (h : BytesAt d a (NativeRustcX64.bytesOf d0 b 1128)) (hs : Mapped d0 b 1128) : EsF d a 47 f := fun i hi ↦ eAt_move (hf i hi) fun t ht ↦ by
  rw [Prove.add_add_ofNat _ (24 * i) t, Prove.add_add_ofNat _ (24 * i) t, copy_get h hs (by omega)]

/-- **A copy of `47` elements from the frame.** -/
theorem AtCall.copyRow {R : MachineState → Prop} (L : Lib c S) (he : LEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc "memcpy" j st) {p : BitVec 64} (ho : o + 1128 ≤ 74480) (ho' : 16 ≤ o) (hdi : reg st.data .rdi = p)
    (hsi : reg st.data .rsi = c.l + BitVec.ofNat 64 o) (hdx : reg st.data .rdx = 1128#64) (hnw : NoWrap p 1128) (hap : ∀ q, InRange p 1128 q → ¬InRange (c.l + BitVec.ofNat 64 o) 1128 q) {dr : List (Nat × Nat)} (hd : ∀ q, InRange p 1128 q → Dst c bl dr q) (hlow : (0, 16) ∈ dr)
    (hf : EsF st.data.dmem (c.l + BitVec.ofNat 64 o) 47 f)
    (cont : ∀ st', AtL k c lines bl sp' pf' pv σc j st' → Kp c σc dr (fun _ ↦ False) (InRange p 1128) σc st st' → EsF st'.data.dmem p 47 f → Reaches s st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hn : c.l.toNat + 74536 ≤ 2 ^ 64 := by have := he.l_ok; have := (rspOf c.m0).isLt; omega
  have L1 := H.run.lst he (r := 8) H.rsp H.df
  have hmp : Mapped st.data.dmem (c.l + BitVec.ofNat 64 o) 1128 := fun i hi ↦ by
    rw [Prove.add_add_ofNat]
    exact (L1.stk _ (he.frameOk.1.frame_stk (inRange_of_lt _ (by show o + i < 74480; omega)))).1
  have n2 : NoWrap (c.l + BitVec.ofNat 64 o) 1128 := by unfold NoWrap; rw [Sym.toNat_add_ofNat c.l o (by omega)]; omega
  exact H.memcpy L he h0 hdi hsi (by rw [hdx]; rfl) (by decide) hnw hmp n2 (Or.symm (apart_of_off hnw n2 (by decide) (by decide) hap)) hd hlow fun st' H' K' hB hre ↦ cont st' H' K' (hf.copy hB hmp) hre

variable {P : Nat} {rounds wt ob sb q tot pp : BitVec 64} {V : ℕ → F192Unreduced} {d0 : DataMem} {σ : RtState}

/-- **One pack.** -/
theorem pp_step (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (A0 : Arr 8 d0 tot 9216 (uW V)) {n : Nat} (hn : n < 32) (Q : PpAt k c P rounds wt ob sb q tot pp V lines d0 893 n σ st) :
    Eventually (step1 Host.exe) (fun st' ↦ PpAt k c P rounds wt ob sb q tot pp V lines d0 (if n + 1 = 32 then 942 else 893) (n + 1) σ st') st := by
  obtain ⟨H, fw, B, r12, r14, r15, X⟩ := Q
  have hbp : (pp, 36096) ∈ (pp, 36096) :: (tot, 73728) :: blG c P rounds wt ob sb := List.mem_cons_self ..
  have hbt : (tot, 73728) ∈ (pp, 36096) :: (tot, 73728) :: blG c P rounds wt ob sb := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hln : c.l.toNat + 74536 ≤ 2 ^ 64 := by have := he.l_ok; have := (rspOf c.m0).isLt; omega
  refine (pk_row hp he H hbt (A0.same B (List.mem_cons_self ..) (by decide)) hn r12).bind fun st1 ⟨H1, K1, E1⟩ ↦ ?_
  have B1 := K1.blk he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have f1 := K1.fw fw
  have r1 := fun r h ↦ K1.regs r h
  -- to the copy in the frame
  have g := H1.got he (f := "memcpy") (by decide)
  refine H1.go hp he [(gotAddr "memcpy", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 933)).toBitVec (known := []) okpcF ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "memcpy" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st2 W2 _ ↦ ?_, trivial⟩
  have H2 := W2.call he H1 (ours0 rfl) (l := "memcpy") (j := 933) rfl rfl
  have B2 := W2.blocks he H1.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have E2 : EsF st2.data.dmem (c.l + BitVec.ofNat 64 11472) 47 (redE V n) := E1.agree fun t ht ↦ by
    rw [Prove.add_add_ofNat]
    exact W2.lst.frame (11472 + t) (by omega) fun ab h hq ↦ by obtain rfl := List.mem_singleton.mp h; dsimp only at hq; omega
  have nf : NoWrap (c.l + BitVec.ofNat 64 49872) 1128 := by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  refine H2.copyRow L he W2.reach (o := 11472) (by decide) (by decide) (p := c.l + BitVec.ofNat 64 49872) (W2.reg (v := .ptr 0 49872) (by simp [toPcF]) rfl) (W2.reg (v := .ptr 0 11472) (by simp [toPcF]) rfl) (W2.reg (v := .lit 1128) (by simp [toPcF]) rfl) nf (fun x h1 h2 ↦ ?_)
    (dr := [(0, 16), (49872, 51000)]) (fun x hx ↦ ?_) (List.mem_cons_self ..) E2 fun st3 H3 K3 E3 _ ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h1
    obtain ⟨i', hi', e⟩ := eq_add_of_inRange h2
    rw [Prove.add_add_ofNat, Prove.add_add_ofNat] at e
    have := congrArg BitVec.toNat e
    rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at this
    omega
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hx
    exact .inl ⟨(49872, 51000), by simp, 49872 + i, by omega, by omega, by show 49872 ≤ _; omega, by show _ < 51000; omega, by rw [Prove.add_add_ofNat]⟩
  have B3 := ((K3.ke []).dropFr he (o := 49872) (n := 1128) (by decide)).blk he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have f3 := K3.fw (W2.fwKeep f1)
  have r14₃ : reg st3.data .r14 = BitVec.ofNat 64 n := (K3.regs .r14 rfl).trans (W2.sam ((r1 .r14 (by simp [pcR])).trans r14) (by simp [toPcF, ProveLayer.same, pcR]))
  -- the copy into the block
  refine H3.go hp he [] [] (vals [pp]) (Host.addrOf (k + 938)).toBitVec (known := [(.rbx, .label "memcpy")]) okpcG trivial trivial (ap_ro (by simp)) ⟨(K3.regs .rbx rfl).trans (W2.reg (v := .label "memcpy") (by simp [toPcF]) rfl), trivial⟩ ⟨f3.get 0 rfl, trivial⟩ trivial trivial trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st4 W4 _ ↦ ?_, trivial⟩
  have H4 := W4.call he H3 (ours0 rfl) (l := "memcpy") (j := 938) rfl rfl
  have B4 := W4.blocks he H3.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have E4 : EsF st4.data.dmem (c.l + BitVec.ofNat 64 49872) 47 (redE V n) := E3.agree fun t ht ↦ by
    rw [Prove.add_add_ofNat]
    exact W4.lst.frame (49872 + t) (by omega) fun ab h hq ↦ by obtain rfl := List.mem_singleton.mp h; dsimp only at hq; omega
  have hsp : Sub (pp, 36096) (pp + BitVec.ofNat 64 (1128 * n)) 1128 := ⟨_, rfl, by show _ ≤ 36096; omega⟩
  have Rp := (H4.run.block_reg he hbp).sub (o := 1128 * n) (k := 1128) (by decide) (by show _ ≤ 36096; omega)
  have inP : ∀ x, InRange (pp + BitVec.ofNat 64 (1128 * n)) 1128 x → InRange pp 36096 x := fun x hx ↦ inRange_sub hx (by omega)
  refine H4.copyRow L he W4.reach (o := 49872) (by decide) (by decide) (p := pp + BitVec.ofNat 64 (1128 * n)) (W4.reg (v := .bin .add .W64 (.var 0) (.bin .mul .W64 (.reg .r14) (.lit 1128))) (by simp [toPcG]) ?_) (W4.reg (v := .ptr 0 49872) (by simp [toPcG]) rfl)
    (W4.reg (v := .lit 1128) (by simp [toPcG]) rfl) Rp.2.2.1 (fun x h1 h2 ↦ Rp.2.2.2 x h1 (inRange_sub h2 (by decide))) (dr := [(0, 16)]) (fun x hx ↦ .inr (.inr ⟨_, hbp, inP x hx⟩)) (List.mem_cons_self ..) E4 fun st5 H5 K5 E5 _ ↦ ?_
  · ev [r14₃]
    rw [ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm]
  have B5 := K5.bl he H4.run (bl' := (tot, 73728) :: blG c P rounds wt ob sb) (fun _ h ↦ List.mem_cons_of_mem _ h) fun b hb x hx ↦ ⟨id, fun h ↦ H4.run.head_off he hb hx (inP x h)⟩
  have f5 := K5.fw (W4.fwKeep f3)
  have r13₅ : reg st5.data .r13 = BitVec.ofNat 64 (n + 1) := (K5.regs .r13 rfl).trans (W4.sam ((K3.regs .r13 rfl).trans (W2.reg (v := .bin .add .W64 (.reg .r14) (.lit 1)) (by simp [toPcF]) (by ev [r1 .r14 (by simp [pcR]), r14]))) (by simp [toPcG, ProveLayer.same]))
  have r12₅ : reg st5.data .r12 = tot + BitVec.ofNat 64 (2304 * n) := (K5.regs .r12 rfl).trans (W4.sam ((K3.regs .r12 rfl).trans (W2.sam ((r1 .r12 (by simp [pcR])).trans r12) (by simp [toPcF, ProveLayer.same, pcR]))) (by simp [toPcG, ProveLayer.same]))
  have r15₅ : reg st5.data .r15 = tot := (K5.regs .r15 rfl).trans (W4.sam ((K3.regs .r15 rfl).trans (W2.sam ((r1 .r15 (by simp [pcR])).trans r15) (by simp [toPcF, ProveLayer.same, pcR]))) (by simp [toPcG, ProveLayer.same]))
  have B04 := ((B1.trans B2).trans B3).trans B4
  have hwp : pp.toNat + 36096 ≤ 2 ^ 64 := (H4.run.block_reg he hbp).2.2.1
  have X5 : ∀ q < n + 1, EsF st5.data.dmem (pp + BitVec.ofNat 64 (1128 * q)) 47 (redE V q) := fun q' hq' ↦ by
    rcases Nat.lt_or_ge q' n with h | h
    · refine (X q' h).agree fun t ht ↦ ?_
      have hx : InRange pp 36096 (pp + BitVec.ofNat 64 (1128 * q' + t)) := inRange_of_lt _ (by omega)
      rw [Prove.add_add_ofNat]
      exact (H4.run.block_keep he hbp K5.lst hx id (not_part (.inl (by omega)) (by omega) (by omega))).trans (B04 _ hbp _ hx)
    · obtain rfl : q' = n := by omega
      exact E5
  have fin : ∀ i b st6, AtL k c lines ((pp, 36096) :: (tot, 73728) :: blG c P rounds wt ob sb) c.sp c.pf c.h.proof σ i st6 → Went k c lines ((pp, 36096) :: (tot, 73728) :: blG c P rounds wt ob sb) c.sp c.pf c.h.proof σ (VEnv st5.data c.dc [] [] fun _ ↦ 0) (toPcH i b) st5 st6 →
      PpAt k c P rounds wt ob sb q tot pp V lines d0 i (n + 1) σ st6 ∧ b = !decide (n + 1 = 32) := fun i b st6 H6 W6 ↦ by
    have B6 := W6.blocks he H5.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
    refine ⟨⟨H6, W6.fwKeep f5, (B.trans (B04.sub fun _ h ↦ List.mem_cons_of_mem _ h)).trans (B5.trans (B6.sub fun _ h ↦ List.mem_cons_of_mem _ h)), W6.reg (v := .bin .add .W64 (.lit 2304) (.reg .r12)) (by simp [toPcH]) ?_, W6.reg (v := .reg .r13) (by simp [toPcH]) r13₅,
      W6.sam r15₅ (by simp [toPcH, ProveLayer.same]), fun q' hq' ↦ (X5 q' hq').agree fun t ht ↦ ?_⟩, ?_⟩
    · rw [ev_bin, ev_lit, ev_reg, env_reg, r12₅, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, Prove.add_add_ofNat]
      congr 2
    · rw [Prove.add_add_ofNat]
      exact B6 _ hbp _ (inRange_of_lt _ (by show _ < 36096; omega))
    · have := W6.conds _ (List.mem_singleton_self _)
      dsimp only at this
      rw [← this, ev_not, ev_cmp, ev_reg, env_reg, r13₅, ev_lit, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
  refine H5.goW hp he [] (fun _ ↦ 0) okpcH trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun st6 H6 W6 ↦ ?_, fun st6 H6 W6 ↦ ?_, trivial⟩
  · obtain ⟨h1, h2⟩ := fin _ _ _ H6 W6
    rw [ite_eq_right (by simpa using h2)]
    exact .done _ h1
  · obtain ⟨h1, h2⟩ := fin _ _ _ H6 W6
    rw [ite_eq_left (by simpa using h2)]
    exact .done _ h1

/-- **All packs.** -/
theorem pp_loop (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (A0 : Arr 8 d0 tot 9216 (uW V)) : ∀ m n, m + 1 + n = 32 → ∀ st, PpAt k c P rounds wt ob sb q tot pp V lines d0 893 n σ st →
    Eventually (step1 Host.exe) (PpAt k c P rounds wt ob sb q tot pp V lines d0 942 32 σ) st
  | 0, n, hn, st, Q => by
    obtain rfl : n = 31 := by omega
    exact pp_step hp L he A0 (by decide) Q
  | m + 1, n, hn, st, Q => (pp_step hp L he A0 (by omega) Q).bind fun st' h ↦ by
    rw [ite_eq_right (by omega)] at h
    exact pp_loop hp L he A0 m (n + 1) (by omega) st' h

omit [Host] in
/-- A pack's row in a block that stays. -/
theorem EsF.row {d d' : DataMem} {n : Nat} (X : EsF d (pp + BitVec.ofNat 64 (1128 * n)) 47 f) (h : BlSame bl d d') (hb : (pp, 36096) ∈ bl) (hn : n < 32) : EsF d' (pp + BitVec.ofNat 64 (1128 * n)) 47 f := X.agree fun t ht ↦ by
  rw [Prove.add_add_ofNat]
  exact h _ hb _ (inRange_of_lt _ (by show _ < 36096; omega))

/-- **One `Vec` is freed**: its capacity at the frame's offset `o`, its block `b` at `p`. -/
theorem free_vec (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) {i n o p : Nat} {rs : List (Reg64 × Sym)} {cuts : List Nat} (hw : ∃ lv, run Rows.layerCode jumpTargets cuts i (pcI o p) = some lv ∧ lv.all (fun lf ↦ deadLf pcNo lf || [toPcJ n rs].any (·.ok lf)) = true)
    {l1 l2 : List Region} {b : Region} (H : AtL k c lines (l1 ++ b :: l2) sp' pf' pv σc i st) {x0 : BitVec 64} (h0 : x0 ≠ 0) (f : FWs c st.data.dmem [(o, x0), (p, b.1), (608, c.ps)]) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', AtL k c lines (l1 ++ l2) sp' pf' pv σ' n st' ∧ Ke c [] [(0, 16)] (InRange b.1 b.2) (fun _ ↦ False) σc σ' st st' ∧ BlSame (l1 ++ l2) st.data.dmem st'.data.dmem ∧
      ((.r15, .reg .r15) ∈ rs → reg st'.data .r15 = reg st.data .r15) ∧ ((.r15, .var 2) ∈ rs → reg st'.data .r15 = c.ps)) st := by
  have g := H.got he (f := "free") (by decide)
  refine H.go hp he [(gotAddr "free", 8)] [1] (vals [x0, b.1, c.ps]) (Host.addrOf (k + n)).toBitVec (known := []) hw ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, f.get 0 rfl, f.get 1 rfl, f.get 2 rfl, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩
    ⟨?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_cmp, ev_var, env_var, ev_lit]
    intro h
    exact h0 (by simpa [CmpOp.apply, low, vals] using h)
  have H1 := W1.call he H (ours0 rfl) (l := "free") (j := n) rfl rfl
  have B1 := W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  refine H1.freeMid L he W1.reach (W1.reg (v := .var 1) (by simp [toPcJ]) rfl) fun st2 σ2 H2 K2 B2 ↦ .done _ ⟨σ2, H2, (W1.andThen rfl (fun _ h ↦ absurd h List.not_mem_nil) (K2.ke [])).cover (by simp) fun ab h ↦ ⟨(0, 16), by simp, by
    obtain rfl : ab = (0, 16) := by simpa [toPcJ] using h
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩, (B1.sub fun x h ↦ ?_).trans B2, fun h ↦ (K2.regs .r15 rfl).trans (W1.sam rfl (List.mem_append_left _ h)), fun h ↦ (K2.regs .r15 rfl).trans (W1.reg (List.mem_append_left _ h) rfl)⟩
  exact (List.mem_append.mp h).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- From `942`: the total, the groups and the weights are freed. -/
theorem pp_end (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (hk : BitVec.ofNat 64 (c.tk P) ≠ 0) {d : Nat} (Q : PpAt k c P rounds wt ob sb q tot pp V lines d0 942 32 σ st) (hr : RoundsAt d d0 rounds) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', At959 k c P d rounds pp (redE V) lines σ' st') st := by
  obtain ⟨H, fw, B, -, -, r15, X⟩ := Q
  have g := H.got he (f := "free") (by decide)
  refine H.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 944)).toBitVec (known := []) okpcI ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H (ours0 rfl) (l := "free") (j := 944) rfl rfl
  have B1 := W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have f1 := W1.fwKeep fw
  refine H1.freeMid (l1 := [(pp, 36096)]) (b := (tot, 73728)) L he W1.reach ((W1.reg (v := .reg .r15) (by simp [toPcI]) rfl).trans r15) fun st2 σ2 H2 K2 B2 ↦ ?_
  have f2 := K2.fw f1
  refine (free_vec hp L he okpcJ (l1 := [(pp, 36096), (sb, 12336)]) (b := (ob, 76800)) (l2 := [(wt, 24 * c.tk P), (rounds, 16)]) H2 (x0 := 24#64) (by decide) (f2.pick [3, 4, 11] (by rfl))).bind fun st3 ⟨σ3, H3, K3, B3, _, _⟩ ↦ ?_
  have f3 := K3.fw f2
  refine (free_vec hp L he okpcK (l1 := [(pp, 36096)]) (b := (sb, 12336)) (l2 := [(wt, 24 * c.tk P), (rounds, 16)]) H3 (x0 := 24#64) (by decide) (f3.pick [5, 6, 11] (by rfl))).bind fun st4 ⟨σ4, H4, K4, B4, _, a4⟩ ↦ ?_
  have f4 := K4.fw f3
  refine (free_vec hp L he okpcL (l1 := [(pp, 36096)]) (b := (wt, 24 * c.tk P)) (l2 := [(rounds, 16)]) H4 hk (f4.pick [7, 8, 11] (by rfl))).mono fun st5 ⟨σ5, H5, K5, B5, a5, _⟩ ↦ ⟨σ5, H5, ?_, (a5 (by simp [ProveLayer.same])).trans (a4 (by simp)), ?_, ?_⟩
  · exact (K5.fw f4).pick [9, 10, 11, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] (by rfl)
  · exact ((((((hr.same B (by simp)).same B1 (by simp)).same B2 (by simp)).same B3 (by simp)).same B4 (by simp)).same B5 (by simp))
  · intro q hq
    exact ((((((X q hq).row B1 (by simp) hq).row B2 (by simp) hq).row B3 (by simp) hq).row B4 (by simp) hq).row B5 (by simp) hq)

/-- **The packs' coefficients**, `883` to `959`. -/
theorem packs_reduced (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (hk : BitVec.ofNat 64 (c.tk P) ≠ 0) {d : Nat} (Q : At883 k c P d rounds wt ob sb q tot V lines σc st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ pp σ', At959 k c P d rounds pp (redE V) lines σ' st') st := by
  have H := Q.at_
  have g := H.got he (f := "malloc") (by decide)
  refine H.go hp he [(gotAddr "malloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 887)).toBitVec (known := []) okpcA ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "malloc" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H (ours0 rfl) (l := "malloc") (j := 887) rfl rfl
  have B1 := W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  refine H1.malloc L hp he W1.reach (i := 886) (n := 36096) (by rw [W1.reg (r := .rdi) (v := .lit 36096) (by simp [toPcA]) rfl]; rfl) (by decide) call886 (by decide) okrf887 fun st2 σ2 H2 hne K2 _ B2 _ ↦ ?_
  generalize hpp : reg st2.data .rax = pp at H2 hne
  have r15 : reg st2.data .r15 = tot := (K2.regs .r15 rfl).trans (W1.sam Q.r15 (by simp [toPcA, ProveLayer.same]))
  refine H2.goW hp he [] (fun _ ↦ 0) okpcB trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st3 H3 W3 ↦ ?_, trivial⟩
  · dsimp only
    simp only [ev_cmp, ev_bin, ev_reg, env_reg, ev_lit, and_self_ap, hpp]
    intro h
    exact hne (by simpa [CmpOp.apply, low] using h)
  have B3 := W3.blocks he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have f3 := (W3.fws [(616, .reg .rax, pp)] (by simp [toPcB]) ⟨hpp, trivial⟩).append (W3.fwKeep (K2.fw (W1.fwKeep Q.words)))
  have B03 := (B1.trans B2).trans (B3.sub fun _ h ↦ List.mem_cons_of_mem _ h)
  refine ((pp_loop hp L he Q.total 31 0 rfl st3 ⟨H3, f3, B03, (W3.reg (v := .reg .r15) (by simp [toPcB]) r15).trans (BitVec.add_zero _).symm, W3.reg (v := .lit 0) (by simp [toPcB]) rfl, W3.sam r15 (by simp [toPcB, ProveLayer.same]),
    fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩).bind fun st4 Q4 ↦ pp_end hp L he hk Q4 Q.rounds).mono fun st' ⟨σ', h⟩ ↦ .inl ⟨pp, σ', h⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.packs_reduced
