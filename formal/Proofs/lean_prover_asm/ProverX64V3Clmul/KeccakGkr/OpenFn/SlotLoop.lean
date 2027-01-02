module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotWalks
public import ProverX64V3Clmul.KeccakGkr.OpenFn.FoldCall
import ProverAsm.Heavy

/-!
# `open`: the two values of a round over the slot (x86-64)

- `slot_loop`: from `2748` to `2910`: the unreduced sums over the pairs of slots are in the registers `slR`;
- `slot_red`: to `2971`: their reductions are in the frame, the value at zero at the kit's offset `272`, the value at infinity at `320`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (jumpTargets)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The frame's ranges that the sums write, and those that the round writes up to their reduction. -/
abbrev slDr : List (Nat × Nat) := [(0, 16), (32, 40), (80, 88)]
abbrev slDs : List (Nat × Nat) := [(0, 16), (24, 40), (64, 72), (80, 88), (272, 344), (368, 376), (480, 488), (560, 568), (624, 632)]

/-- **The two tables** `a` at `sl`, `b` at `wt`, of `64 n` entries, in blocks of `C` and `C'` entries of the run. -/
structure SlTabs (bl : List Region) (sl wt : BitVec 64 × Nat) (a b : Array E) (n : Nat) (d : DataMem) : Prop where
  ms : (sl.1, 24 * sl.2) ∈ bl
  mw : (wt.1, 24 * wt.2) ∈ bl
  cs : 64 * n ≤ sl.2
  cw : 64 * n ≤ wt.2
  hs : EsF d sl.1 (64 * n) fun i ↦ a.getD i 0
  hw : EsF d wt.1 (64 * n) fun i ↦ b.getD i 0

/-- The registers of the sums have the words of sums whose values are `v`. -/
def SlAcc (m : MachineData) (v : E × E) : Prop := ∃ S : Sums, (∀ q < 12, reg m (slR.getD q .rax) = accW S q) ∧ slVal S = v

/-- **At directive `j`**, the pairs of slots below `i` and `z` entries of the next summed, since the state `s`. -/
structure SlIn [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (sl wt : BitVec 64) (a b : Array E) (n : Nat) (s : MachineState) (i z j : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc j st
  ke : Ke c [] slDr (fun _ ↦ False) (fun _ ↦ False) σc σc s st
  r13 : reg st.data .r13 = wt + BitVec.ofNat 64 (1552 + 3072 * i)
  r14 : reg st.data .r14 = sl + BitVec.ofNat 64 (1552 + 3072 * i)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (24 * z) - 1536#64
  ws : FWs c st.data.dmem [(32, BitVec.ofNat 64 i), (64, BitVec.ofNat 64 n)]
  acc : SlAcc st.data (slPart a b i z)

end

public section

theorem SlTabs.same {bl : List Region} {sl wt : BitVec 64 × Nat} {a b : Array E} {n : Nat} {d d' : DataMem} (h : SlTabs bl sl wt a b n d) (B : BlSame bl d d') : SlTabs bl sl wt a b n d' :=
  ⟨h.ms, h.mw, h.cs, h.cw, h.hs.same B h.ms (Nat.mul_le_mul_left _ h.cs), h.hw.same B h.mw (Nat.mul_le_mul_left _ h.cw)⟩

/-! ## The offset of an entry, from `-1536` on -/

theorem sl_bv1 (p u v w : BitVec 64) : p + (u + w) + (v - w) = p + (u + v) := by
  rw [BitVec.sub_eq_add_neg, show p + (u + w) + (v + -w) = p + (u + v) + (w + -w) by ac_rfl, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
theorem sl_bv2 (v w x : BitVec 64) : x + (v - w) = v + x - w := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl
theorem sl_al {x y p : BitVec 64} {i z : Nat} (h : x = p + BitVec.ofNat 64 (1552 + 3072 * i)) (h' : y = BitVec.ofNat 64 (24 * z) - 1536#64) : x + y = p + BitVec.ofNat 64 (24 * (128 * i + z)) + BitVec.ofNat 64 16 := by
  rw [h, h', Prove.add_add_ofNat p (24 * (128 * i + z)) 16, show 1552 + 3072 * i = 3072 * i + 16 + 1536 by omega, BitVec.ofNat_add (3072 * i + 16) 1536, show 24 * (128 * i + z) + 16 = 3072 * i + 16 + 24 * z by omega, BitVec.ofNat_add (3072 * i + 16) (24 * z)]
  exact sl_bv1 _ _ _ _
theorem sl_nx (z : Nat) : BitVec.ofNat 64 24 + (BitVec.ofNat 64 (24 * z) - 1536#64) = BitVec.ofNat 64 (24 * (z + 1)) - 1536#64 := by
  rw [show 24 * (z + 1) = 24 * z + 24 by omega, BitVec.ofNat_add (24 * z) 24]
  exact sl_bv2 _ _ _
theorem sl_end {z : Nat} (hz : z < 64) : (BitVec.ofNat 64 (24 * (z + 1)) - 1536#64 = 0#64) ↔ z = 63 := by
  have hz' : (BitVec.ofNat 64 (24 * (z + 1))).toNat = 24 * (z + 1) := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h
    have h := congrArg (· + 1536#64) h
    rw [BitVec.sub_add_cancel, BitVec.zero_add] at h
    rw [h] at hz'
    have : (1536#64).toNat = 1536 := rfl
    omega
  · intro h
    subst h
    rfl

section
variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {sl wt : BitVec 64 × Nat} {a b : Array E} {n : Nat}

omit [Host] in
/-- A pointer into the frame. -/
theorem ev_vptr [Kraken.Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64} (o : Nat) : (Sym.ptr 0 (.ofNat o)).eval (VEnv m c.dc rs ro vs ret) = c.l + BitVec.ofNat 64 o := by
  show c.l + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast]

omit [Host] in
/-- The three words of an element. -/
theorem e3o_ok [Kraken.Labels] {d m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {p : BitVec 64} {y : E} {r o n : Nat} (hr : (VEnv m c.dc rs ro vs).base r + BitVec.ofNat 64 o = p) (h : EAt d.dmem p y)
    (h0 : vs n = (lE y).c0) (h1 : vs (n + 1) = (lE y).c1) (h2 : vs (n + 2) = (lE y).c2) :
    AllOf (fun w : Write ↦ WordAt d.dmem ((VEnv m c.dc rs ro vs).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (VEnv m c.dc rs ro vs)).toNat) (e3o r o n) := by
  obtain ⟨a0, a1, a2⟩ := h.at3
  rw [← hr, Prove.add_add_ofNat] at a0 a1 a2
  refine ⟨?_, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [ev_var, env_var]
  · rw [h0]; exact a0
  · rw [h1]; exact a1
  · rw [h2]; exact a2

omit [Host] in
theorem allOf_app {α : Type} {P : α → Prop} : ∀ {l l' : List α}, AllOf P l → AllOf P l' → AllOf P (l ++ l')
  | [], _, _, h => h
  | _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, allOf_app h2 h⟩

/-- **One pair of entries.** -/
theorem slot_entry (hp : Placed openCode k) (he : OEntry c) (Hs : ORun c lines bl sp' pf' pv σc s.data) (T : SlTabs bl sl wt a b (2 * n) s.data.dmem) {i z : Nat} (hi : i < n) (hz : z < 64)
    (Q : SlIn k c lines bl sp' pf' pv σc sl.1 wt.1 a b n s i z 2782 st) : Eventually (step1 Host.exe) (SlIn k c lines bl sp' pf' pv σc sl.1 wt.1 a b n s i (z + 1) (if z = 63 then 2890 else 2782)) st := by
  obtain ⟨H, K, r13, r14, r15, ws, S, hS, hv⟩ := Q
  have T1 := T.same (K.blk he Hs (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩)
  have cs := T.cs
  have cw := T.cw
  have E0 := T1.hs (128 * i + z) (by omega)
  have E1 := T1.hw (128 * i + z) (by omega)
  have E2 := T1.hs (128 * i + 64 + z) (by omega)
  have E3 := T1.hw (128 * i + 64 + z) (by omega)
  dsimp only at E0 E1 E2 E3
  obtain ⟨el, hel⟩ : ∃ el, el = slEl S (lE (a.getD (128 * i + z) 0)) (lE (b.getD (128 * i + z) 0)) (lE (a.getD (128 * i + 64 + z) 0)) (lE (b.getD (128 * i + 64 + z) 0)) := ⟨_, rfl⟩
  have g : ∀ {m}, m < 72 → slNv (fun _ ↦ 0) (limbN el) (100 + m) = limbN el m := fun {m} hm ↦ by unfold slNv; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have gl : ∀ {m}, m < 72 → slNv (fun _ ↦ 0) (limbN el) (100 + m) = limbN (slEl S (lE (a.getD (128 * i + z) 0)) (lE (b.getD (128 * i + z) 0)) (lE (a.getD (128 * i + 64 + z) 0)) (lE (b.getD (128 * i + 64 + z) 0))) m := fun {m} hm ↦ (g hm).trans (by rw [hel])
  have ga : ∀ {q}, q < 12 → slNv (fun _ ↦ 0) (limbN el) (160 + q) = accW S q := fun {q} hq ↦ by
    rw [show 160 + q = 100 + (60 + q) by omega]
    exact (g (m := 60 + q) (by omega)).trans (hel ▸ slEl_acc S _ _ _ _ hq)
  have R1 : Reg1 c.dc st.data (sl.1 + BitVec.ofNat 64 (24 * (128 * i + z)), 1560) := (H.run.block_reg he T.ms).sub (by decide) (by show _ ≤ 24 * sl.2; omega)
  have R2 : Reg1 c.dc st.data (wt.1 + BitVec.ofNat 64 (24 * (128 * i + z)), 1560) := (H.run.block_reg he T.mw).sub (by decide) (by show _ ≤ 24 * wt.2; omega)
  have hreg : ∀ q < 12, reg st.data (slR.getD q .rax) = slNv (fun _ ↦ 0) (limbN el) (160 + q) := fun q hq ↦ (hS q hq).trans (ga hq).symm
  refine H.goW hp he [(sl.1 + BitVec.ofNat 64 (24 * (128 * i + z)), 1560), (wt.1 + BitVec.ofNat 64 (24 * (128 * i + z)), 1560)] (slNv (fun _ ↦ 0) (limbN el)) okslC ⟨rfl, rfl, trivial⟩ rfl ⟨R1, R2, trivial⟩ (ap_ro (by simp; omega))
    ⟨hreg 0 (by decide), hreg 1 (by decide), hreg 2 (by decide), hreg 3 (by decide), hreg 4 (by decide), hreg 5 (by decide), hreg 6 (by decide), hreg 7 (by decide), hreg 8 (by decide), hreg 9 (by decide), hreg 10 (by decide), hreg 11 (by decide), trivial⟩
    (allOf_app (allOf_app (allOf_app (e3o_ok (BitVec.add_zero _) E0 (gl (m := 0) (by decide)) (gl (m := 1) (by decide)) (gl (m := 2) (by decide)))
      (e3o_ok (r := 1) (by show sl.1 + _ + _ = _; rw [Prove.add_add_ofNat]; congr 2; omega) E2 (gl (m := 6) (by decide)) (gl (m := 7) (by decide)) (gl (m := 8) (by decide))))
      (e3o_ok (r := 2) (BitVec.add_zero _) E1 (gl (m := 3) (by decide)) (gl (m := 4) (by decide)) (gl (m := 5) (by decide))))
      (e3o_ok (r := 2) (by show wt.1 + _ + _ = _; rw [Prove.add_add_ofNat]; congr 2; omega) E3 (gl (m := 9) (by decide)) (gl (m := 10) (by decide)) (gl (m := 11) (by decide))))
    ⟨(ProverX64V3Clmul.Trace.add_apply _ _).trans (sl_al r14 r15), (ProverX64V3Clmul.Trace.add_apply _ _).trans (sl_al r13 r15), trivial⟩ trivial trivial trivial ⟨ours0 rfl, ours0 rfl, trivial⟩ ?_
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * z) - 1536#64) = BitVec.ofNat 64 (24 * (z + 1)) - 1536#64 := (ProverX64V3Clmul.Trace.add_apply _ _).trans (sl_nx z)
  have key : ∀ j' t st2, AtL k c lines bl sp' pf' pv σc j' st2 → Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc [(sl.1 + BitVec.ofNat 64 (24 * (128 * i + z)), 1560), (wt.1 + BitVec.ofNat 64 (24 * (128 * i + z)), 1560)] [1, 2] (slNv (fun _ ↦ 0) (limbN el))) (toSlC j' t) st st2 →
      SlIn k c lines bl sp' pf' pv σc sl.1 wt.1 a b n s i (z + 1) j' st2 ∧ t = !decide (z = 63) := fun j' t st2 H2 W ↦ by
    refine ⟨⟨H2, K.tt (W.kc rfl (fun _ h ↦ absurd h List.not_mem_nil) (by simp) (fun ab h ↦ ?_) fun _ h ↦ absurd h (heap0 rfl)), W.sam r13 (by simp [toSlC, OpenFn.same]), W.sam r14 (by simp [toSlC, OpenFn.same]), W.reg (v := sl24) (by simp [toSlC]) ?_, W.fwKeep ws,
      slStep S (lE (a.getD (128 * i + z) 0)) (lE (b.getD (128 * i + z) 0)) (lE (a.getD (128 * i + 64 + z) 0)) (lE (b.getD (128 * i + 64 + z) 0)), fun q hq ↦ ?_, ?_⟩, ?_⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨(80, 88), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · unfold sl24
      rw [ev_bin, ev_lit, ev_reg, env_reg, r15, e1]
    · obtain ⟨S', hm, h⟩ := W.raw
      have h := List.all_eq_true.mp (show slOk S' = true from h) q (List.mem_range.mpr hq)
      split at h
      · next v hv' =>
        refine (hm.regs _ _ hv').trans ?_
        rw [hasT_sound rfl h, hel, den_slT S _ _ _ _ hq]
      · cases h
    · rw [slVal_step, hv, slPart_succ]
      rfl
    · have := W.conds _ (List.mem_singleton_self _)
      dsimp only at this
      rw [← this, ev_not, ev_cmp]
      unfold sl24
      rw [ev_bin, ev_lit, ev_reg, env_reg, r15, e1, ev_lit]
      congr 1
      simp only [CmpOp.apply, low_W64]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      exact sl_end hz
  refine ⟨fun st2 H2 W ↦ ?_, fun st2 H2 W ↦ ?_, trivial⟩
  · obtain ⟨k1, k2⟩ := key _ _ _ H2 W
    have : z ≠ 63 := by simpa using k2
    rw [ite_eq_right this]
    exact .done _ k1
  · obtain ⟨k1, k2⟩ := key _ _ _ H2 W
    have : z = 63 := by simpa using k2
    rw [ite_eq_left this]
    exact .done _ k1

/-- **The entries of a pair of slots**, from the `z`-th on. -/
theorem slot_entries (hp : Placed openCode k) (he : OEntry c) (Hs : ORun c lines bl sp' pf' pv σc s.data) (T : SlTabs bl sl wt a b (2 * n) s.data.dmem) {i : Nat} (hi : i < n) :
    ∀ (m z : Nat), m + 1 + z = 64 → ∀ st, SlIn k c lines bl sp' pf' pv σc sl.1 wt.1 a b n s i z 2782 st → Eventually (step1 Host.exe) (SlIn k c lines bl sp' pf' pv σc sl.1 wt.1 a b n s i 64 2890) st := by
  intro m
  induction m with
  | zero =>
    intro z hz st Q
    obtain rfl : z = 63 := by omega
    exact slot_entry hp he Hs T hi (by decide) Q
  | succ m ih =>
    intro z hz st Q
    refine (slot_entry hp he Hs T hi (by omega) Q).bind fun st' Q' ↦ ?_
    rw [ite_eq_right (by omega)] at Q'
    exact ih (z + 1) (by omega) st' Q'

/-- **The pairs of slots**, from the `i`-th on. `hn`: the words' count is no wrap. -/
theorem slot_pairs (hp : Placed openCode k) (he : OEntry c) (Hs : ORun c lines bl sp' pf' pv σc s.data) (T : SlTabs bl sl wt a b (2 * n) s.data.dmem) (hn : n < 2 ^ 32) :
    ∀ (m i : Nat), m + 1 + i = n → ∀ st, AtL k c lines bl sp' pf' pv σc 2778 st → Ke c [] slDr (fun _ ↦ False) (fun _ ↦ False) σc σc s st → reg st.data .r13 = wt.1 + BitVec.ofNat 64 (1552 + 3072 * i) → reg st.data .r14 = sl.1 + BitVec.ofNat 64 (1552 + 3072 * i) →
      reg st.data .r15 = BitVec.ofNat 64 i → FWs c st.data.dmem [(64, BitVec.ofNat 64 n)] → SlAcc st.data (slPart a b i 0) →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 2910 st' ∧ Ke c [] slDr (fun _ ↦ False) (fun _ ↦ False) σc σc s st' ∧ SlAcc st'.data (slPart a b n 0)) st := by
  have all : ∀ {P : Reg64 → Prop}, (∀ r ∈ slR, P r) → ∀ q < 12, P (slR.getD q .rax) := fun {P} h q hq ↦ h _ (by interval_cases q <;> simp [slR])
  have cov : ∀ {l : List (Nat × Nat)}, (∀ ab ∈ l, ab = (32, 40)) → ∀ ab ∈ l, ∃ ab' ∈ slDr, ab'.1 ≤ ab.1 ∧ ab.2 ≤ ab'.2 := fun h ab hab ↦ by
    rw [h ab hab]
    exact ⟨(32, 40), by simp, by decide, by decide⟩
  intro m
  induction m with
  | zero | succ m ih => ?_
  all_goals
    intro i hi st H K r13 r14 r15 ws ⟨S, hS, hv⟩
    refine H.go hp he [] [] (fun _ ↦ 0) 0 (known := []) (walkOk.ex okslB) trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial ⟨trivial, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
    have H1 := W1.at he H (ours0 rfl) (j := 2782) (.inl rfl) rfl
    have K1 := K.tt (W1.kc rfl (fun _ h ↦ absurd h List.not_mem_nil) (by simp) (cov fun ab h ↦ List.mem_singleton.mp h) fun _ h ↦ absurd h (heap0 rfl))
    have f1 := (W1.fws [(32, .reg .r15, BitVec.ofNat 64 i)] (by simp [toSlB]) ⟨r15, trivial⟩).append (W1.fwKeep ws)
    have sam : ∀ r ∈ slR, NativeRustcX64.reg st1.data r = NativeRustcX64.reg st.data r := fun r hr ↦ W1.sam rfl (by simp only [toSlB, OpenFn.same]; exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
    have Q1 : SlIn k c lines bl sp' pf' pv σc sl.1 wt.1 a b n s i 0 2782 st1 := ⟨H1, K1, W1.sam r13 (by simp [toSlB, OpenFn.same]), W1.sam r14 (by simp [toSlB, OpenFn.same]), (W1.reg (v := .lit 18446744073709550080) (by simp [toSlB]) rfl).trans rfl, f1,
      S, fun q hq ↦ (all sam q hq).trans (hS q hq), hv⟩
    refine (slot_entries hp he Hs T (by omega) 63 0 rfl st1 Q1).bind fun st2 ⟨H2, K2, q13, q14, _, f2, S2, hS2, hv2⟩ ↦ ?_
    have e : sl1.eval (VEnv st2.data c.dc [] [] (vals [BitVec.ofNat 64 n, BitVec.ofNat 64 i]) 0) = BitVec.ofNat 64 (i + 1) := by
      unfold sl1
      rw [ev_bin, ev_var, ev_lit, env_var]
      exact ProverX64V3Clmul.Trace.add_ofNat_apply _ _
    have key : ∀ j t st3, Went k c lines bl sp' pf' pv σc (VEnv st2.data c.dc [] [] (vals [BitVec.ofNat 64 n, BitVec.ofNat 64 i]) 0) (toSlD j t) st2 st3 →
        Ke c [] slDr (fun _ ↦ False) (fun _ ↦ False) σc σc s st3 ∧ reg st3.data .r13 = wt.1 + BitVec.ofNat 64 (1552 + 3072 * (i + 1)) ∧ reg st3.data .r14 = sl.1 + BitVec.ofNat 64 (1552 + 3072 * (i + 1)) ∧
          reg st3.data .r15 = BitVec.ofNat 64 (i + 1) ∧ FWs c st3.data.dmem [(64, BitVec.ofNat 64 n)] ∧ SlAcc st3.data (slPart a b (i + 1) 0) ∧ t = !decide (i + 1 = n) := fun j t st3 W ↦ by
      have ad : ∀ {r : Reg64} {p : BitVec 64}, reg st2.data r = p + BitVec.ofNat 64 (1552 + 3072 * i) → (Sym.bin .add .W64 (.lit 3072) (.reg r)).eval (VEnv st2.data c.dc [] [] (vals [BitVec.ofNat 64 n, BitVec.ofNat 64 i]) 0) = p + BitVec.ofNat 64 (1552 + 3072 * (i + 1)) := fun {r p} h ↦ by
        rw [ev_bin, ev_lit, ev_reg, env_reg, h, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, Prove.add_add_ofNat, show 1552 + 3072 * i + 3072 = 1552 + 3072 * (i + 1) by omega]
      have sam3 : ∀ r ∈ slR, NativeRustcX64.reg st3.data r = NativeRustcX64.reg st2.data r := fun r hr ↦ W.sam rfl (by simp only [toSlD, OpenFn.same]; exact List.mem_append_left _ (List.mem_map_of_mem hr))
      refine ⟨K2.tt (W.kc rfl (fun _ h ↦ absurd h List.not_mem_nil) (by simp) (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ absurd h (heap0 rfl)), W.reg (v := .bin .add .W64 (.lit 3072) (.reg .r13)) (by simp [toSlD]) (ad q13), W.reg (v := .bin .add .W64 (.lit 3072) (.reg .r14)) (by simp [toSlD]) (ad q14),
        W.reg (v := sl1) (by simp [toSlD]) e, W.fwKeep (f2.pick [1] rfl), ⟨S2, fun q hq ↦ (all sam3 q hq).trans (hS2 q hq), hv2.trans (slPart_row a b i).symm⟩, ?_⟩
      have := W.conds _ (List.mem_singleton_self _)
      dsimp only at this
      rw [← this, ev_not, ev_cmp, e, ev_var, env_var]
      exact congrArg not (ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega))
    refine H2.go hp he [] [] (vals [BitVec.ofNat 64 n, BitVec.ofNat 64 i]) 0 (known := []) (walkOk.ex okslD) trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial ⟨f2.get 1 rfl, f2.get 0 rfl, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ?_
  · refine ⟨fun st3 W _ ↦ ?_, fun st3 W _ ↦ ?_, trivial⟩
    · have := (key _ _ _ W).2.2.2.2.2.2
      simp at this
      omega
    · obtain ⟨k1, -, -, -, -, k6, -⟩ := key _ _ _ W
      obtain rfl : i + 1 = n := by omega
      exact .done _ ⟨W.at he H2 (ours0 rfl) (.inl rfl) rfl, k1, k6⟩
  · refine ⟨fun st3 W _ ↦ ?_, fun st3 W _ ↦ ?_, trivial⟩
    · obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := key _ _ _ W
      exact ih (i + 1) (by omega) st3 (W.at he H2 (ours0 rfl) (.inl rfl) rfl) k1 k2 k3 k4 k5 k6
    · have := (key _ _ _ W).2.2.2.2.2.2
      simp at this
      omega

/-- **The sums of the round `r`**, from `2748`. The words: the capacity of the weights, the number of entries (twice), the tables' addresses. -/
theorem slot_loop (hp : Placed openCode k) (he : OEntry c) (H : AtL k c lines bl sp' pf' pv σc 2748 st) {r : Nat} (hr : r < 6) (T : SlTabs bl sl wt a b (2 ^ (6 - r)) st.data.dmem) (rax : reg st.data .rax = wt.1) (rcx : reg st.data .rcx = BitVec.ofNat 64 wt.2)
    (r12 : reg st.data .r12 = BitVec.ofNat 64 (64 * 2 ^ (6 - r))) (r13 : reg st.data .r13 = BitVec.ofNat 64 (64 * 2 ^ (6 - r))) (r14 : reg st.data .r14 = sl.1) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 2910 st' ∧ Ke c [] slDs (fun _ ↦ False) (fun _ ↦ False) σc σc st st' ∧ SlAcc st'.data (slPart a b (2 ^ (5 - r)) 0) ∧
      FWs c st'.data.dmem [(24, sl.1), (368, wt.1), (480, BitVec.ofNat 64 (64 * 2 ^ (6 - r))), (560, BitVec.ofNat 64 wt.2), (624, BitVec.ofNat 64 (64 * 2 ^ (6 - r)))]) st := by
  have e6 : 2 ^ (6 - r) = 2 * 2 ^ (5 - r) := by rw [show 6 - r = (5 - r) + 1 by omega, pow_succ]; omega
  have h5 : 2 ^ (5 - r) ≤ 32 := Nat.pow_le_pow_right (by decide) (by omega : 5 - r ≤ 5)
  have h1 : 1 ≤ 2 ^ (5 - r) := Nat.one_le_two_pow
  have big : ∀ {l : List (Nat × Nat)}, (l.all fun ab ↦ slDs.any fun ab' ↦ decide (ab'.1 ≤ ab.1) && decide (ab.2 ≤ ab'.2)) = true → ∀ ab ∈ l, ∃ ab' ∈ slDs, ab'.1 ≤ ab.1 ∧ ab.2 ≤ ab'.2 := fun h ab hab ↦ by
    obtain ⟨ab', h1, h2⟩ := List.any_eq_true.mp (List.all_eq_true.mp h ab hab)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨ab', h1, h2⟩
  refine H.go hp he [] [] (fun _ ↦ 0) 0 (known := [(.r12, .lit (64 * 2 ^ (6 - r))), (.r13, .lit (64 * 2 ^ (6 - r)))]) (walkOk.ex (List.all_eq_true.mp okslA r (List.mem_range.mpr hr))) trivial trivial (fun _ _ _ _ h ↦ by cases h) ⟨r12, r13, trivial⟩ trivial trivial trivial trivial ⟨trivial, trivial⟩ ⟨ours0 rfl, trivial⟩
    ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.at he H (ours0 rfl) (j := 2778) (.inl rfl) rfl
  have K1 : Ke c [] slDs (fun _ ↦ False) (fun _ ↦ False) σc σc st st1 := W1.kc rfl (fun _ h ↦ absurd h List.not_mem_nil) (by simp) (big rfl) fun _ h ↦ absurd h (heap0 rfl)
  have f1 := W1.fws [(24, .reg .r14, sl.1), (368, .reg .rax, wt.1), (480, .lit (64 * 2 ^ (6 - r)), BitVec.ofNat 64 (64 * 2 ^ (6 - r))), (560, .reg .rcx, BitVec.ofNat 64 wt.2), (624, .lit (64 * 2 ^ (6 - r)), BitVec.ofNat 64 (64 * 2 ^ (6 - r))), (64, .lit (2 ^ (5 - r)), BitVec.ofNat 64 (2 ^ (5 - r)))]
    (by simp [toSlA]) ⟨r14, rax, rfl, rcx, rfl, rfl, trivial⟩
  have T1 := T.same (K1.blk he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩)
  rw [e6] at T1
  refine (slot_pairs hp he H1.run T1 (by omega) (2 ^ (5 - r) - 1) 0 (by omega) st1 H1 (Ke.start he H1 _ (by simp)) (W1.reg (v := .bin .add .W64 (.reg .rax) (.lit 1552)) (by simp [toSlA]) ?_) (W1.reg (v := .bin .add .W64 (.lit 1552) (.reg .r14)) (by simp [toSlA]) ?_)
    (W1.reg (v := .lit 0) (by simp [toSlA]) rfl) (f1.pick [5] rfl) ⟨(⟨0, 0, 0⟩, ⟨0, 0, 0⟩), fun q hq ↦ ?_, slVal_zero⟩).mono fun st2 ⟨H2, K2, A2⟩ ↦ ⟨H2, K1.tt (K2.cover (by simp) (big rfl)), A2, (K2.fw f1).pick [0, 1, 2, 3, 4] rfl⟩
  · rw [ev_bin, ev_lit, ev_reg, env_reg, rax, ProverX64V3Clmul.Trace.add_apply]
  · rw [ev_bin, ev_lit, ev_reg, env_reg, r14, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm]
  · rw [accW_zero]
    refine W1.reg (v := .lit 0) ?_ rfl
    have : slR.getD q .rax ∈ slR := by interval_cases q <;> simp [slR]
    exact List.mem_append_right _ (List.mem_map_of_mem (f := fun x ↦ (x, Sym.lit 0)) this)

/-! ## The reduction -/

/-- **The two values are reduced**: `2910` to `2971`. -/
theorem slot_red (hp : Placed openCode k) (he : OEntry c) (H : AtL k c lines bl sp' pf' pv σc 2910 st) {v : E × E} (A : SlAcc st.data v) (fp : FWs c st.data.dmem [(376, c.ps)]) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 2971 st' ∧ Ke c [] [(0, 16), (272, 344)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st' ∧ EAt st'.data.dmem (c.l + BitVec.ofNat 64 272) v.1 ∧
      EAt st'.data.dmem (c.l + BitVec.ofNat 64 320) v.2 ∧ reg st'.data .rbx = c.ps ∧ reg st'.data .rdi = c.ps ∧ reg st'.data .rsi = c.l + BitVec.ofNat 64 272) st := by
  obtain ⟨S, hS, rfl⟩ := A
  obtain ⟨t1, t2, t3, t4⟩ := H.run.red_tab he
  have ga : ∀ {q}, q < 12 → slNv (fun _ ↦ c.ps) (accW S) (100 + q) = accW S q := fun {q} hq ↦ by unfold slNv; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have hreg : ∀ q < 12, reg st.data (slR.getD q .rax) = slNv (fun _ ↦ c.ps) (accW S) (100 + q) := fun q hq ↦ (hS q hq).trans (ga hq).symm
  refine H.goW hp he [(addrOf ".LCPI227_0", 16)] (slNv (fun _ ↦ c.ps) (accW S)) okslE ⟨rfl, trivial⟩ rfl ⟨t1, trivial⟩ (ap_ro (by simp))
    ⟨hreg 0 (by decide), hreg 1 (by decide), hreg 2 (by decide), hreg 3 (by decide), hreg 4 (by decide), hreg 5 (by decide), hreg 6 (by decide), hreg 7 (by decide), hreg 8 (by decide), hreg 9 (by decide), hreg 10 (by decide), hreg 11 (by decide), trivial⟩
    ⟨t2, t3, fp.get 0 rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial ⟨frAl_ok he, ?_, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ .done _ ⟨H1, ?_, ?_⟩, trivial⟩
  · show (BinOp.apply .and .W64 (addrOf ".LCPI227_0" + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, t4]
    decide
  · exact W1.kc rfl (fun _ h ↦ absurd h List.not_mem_nil) (by simp) (fun ab h ↦ ⟨ab, by exact List.mem_cons_of_mem _ h, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ absurd h (heap0 rfl)
  have wd : ∀ q < 6, WordAt st1.data.dmem (c.l + BitVec.ofNat 64 (slO.getD q 0)) 8 (limb (if q < 3 then S.1.reduce else S.2.reduce) (q % 3)).toNat := fun q hq ↦ by
    obtain ⟨S', hm, h⟩ := W1.raw
    have h := List.all_eq_true.mp (show slRed S' = true from h) q (List.mem_range.mpr hq)
    split at h
    · next w _ =>
      rw [Bool.and_eq_true] at h
      have e := (hasT_sound (env := VEnv st.data c.dc [(addrOf ".LCPI227_0", 16)] [1] (slNv (fun _ ↦ c.ps) (accW S))) (f := fun _ ↦ c.ps) (b := accW S) rfl h.2).trans ((den_rdT _ _).trans (red_acc S hq))
      rw [← e]
      exact ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write (r := 0) (b := c.l) (sz := 840) rfl (by interval_cases q <;> decide) (wroteAt_get h.1))
    · cases h
  have mk : ∀ {o : Nat} {u : ProverAsm.FieldE.F192}, WordAt st1.data.dmem (c.l + BitVec.ofNat 64 o) 8 (limb u 0).toNat → WordAt st1.data.dmem (c.l + BitVec.ofNat 64 (o + 8)) 8 (limb u 1).toNat → WordAt st1.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 (limb u 2).toNat →
      EAt st1.data.dmem (c.l + BitVec.ofNat 64 o) u.toE := fun {o u} h0 h1 h2 ↦ by
    have e : lE u.toE = u := by cases u; rfl
    refine eAt_of3 ?_ ?_ ?_ <;> rw [Prove.add_add_ofNat, e]
    · exact h0
    · exact h1
    · exact h2
  exact ⟨mk (wd 0 (by decide)) (wd 1 (by decide)) (wd 2 (by decide)), mk (wd 3 (by decide)) (wd 4 (by decide)) (wd 5 (by decide)), W1.reg (v := .var 0) (by simp [toSlE]) rfl, W1.reg (v := .var 0) (by simp [toSlE]) rfl, W1.reg (v := .ptr 0 272) (by simp [toSlE]) (ev_vptr 272)⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slot_loop
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slot_red
