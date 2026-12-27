module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.State
-- The walks' states, whose registers and writes the proofs read.
import all ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Walks
import ProverAsm.Heavy

/-!
# The names' `reserve_rehash`: the next full bucket

`at53` and `at57` find the old table's group with the next full bucket, `at64` the bucket (`Cur`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.StrRehash

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.HashSet.Rehash (Pow add_sub_ofNat Fulls Specials GrpAt msk msk_specials nlo_fulls full_le al16_ok al0 and_eval and_ofNat)
open ProverAsm.Runtime.Topo (eq64)
open ProverAsm.Runtime.Hrk (word_written load_word inRange_at apart_of_off inRange_off)
open ProverX64V3Clmul.Execute.CapFn (add64 sub64 ofNat_self eq_ofNat toNat_lt64)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob
open ProverX64V3Clmul.Execute.ExecuteFoldClosure0
open ProverAsm.Runtime.Topo (rest_cons rest_step)
open ProverX64V3Clmul.Shim.Drop.Hints (nlo mergeXor_lo xorZero andZero)

public section

section
variable [Kraken.Labels] {S : Nat} {N R W : BitVec 64 → Prop} {ctrl nb : BitVec 64} {t u : Tab} {mp mu : String → Option Nat}
  {m0 m m1 : MachineData} {b G n i : Nat}

omit [Kraken.Labels] in
theorem ctrl_at (j : Nat) : oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + j) = ctrl + BitVec.ofNat 64 j := by
  rw [← addr_add, ← ctrl_eq]

omit [Kraken.Labels] in
/-- Bucket `i` of the old table, from the control bytes. -/
theorem old_bucket (hi : i ≤ t.mask) : oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)) = ctrl - BitVec.ofNat 64 (24 * (i + 1)) := by
  conv => rhs; rw [ctrl_eq (ctrl := ctrl) (t := t)]
  rw [add_sub_ofNat (by omega)]
  congr 2
  omega

omit [Kraken.Labels] in
theorem next_len_lt : (next t n).length ≤ t.mask + 1 := by
  refine Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (List.length_filter_le _ _) ?_)
  rw [List.length_range]
  exact Nat.le_refl _

/-- **`Lp` through a walk** that writes nothing off the stack and keeps its registers. -/
theorem Lp.walk (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hn : New S R W ctrl t m0 nb b)
    (h : Lp S N R W ctrl t mp m0 nb b G n u mu m) (hf : Frm S 128 8 (exD t m0 b) pu m0 m1)
    (hs : ∀ q, ¬ scratchRet m0 S q → m1.dmem.get? q = m.dmem.get? q) {env : Env} {S1 : SState} (hm : Match env S1 m1)
    (hv : ∀ r, env.regs r = reg m r) (hk : (keepsAll [.rdi, .rsi, .rax, .r10, .r9, .r11, .r14, .r15] S1) = true) :
    Lp S N R W ctrl t mp m0 nb b G n u mu m1 := by
  have e := kept_regs hm hv hk
  exact {
    mid := h.mid.keep he hn hf hs
    fill := h.fill
    hG := h.hG
    left := h.left
    fix := ⟨(e _ (by simp)).trans h.fix.rdi, (e _ (by simp)).trans h.fix.rsi, (e _ (by simp)).trans h.fix.rax,
      (e _ (by simp)).trans h.fix.r10, (e _ (by simp)).trans h.fix.r9, (e _ (by simp)).trans h.fix.r11⟩
    r14 := (e _ (by simp)).trans h.r14
    r15 := (e _ (by simp)).trans h.r15 }

/-- The buckets before `n'` are not full. -/
theorem Lp.skip {n' : Nat} (h : Lp S N R W ctrl t mp m0 nb b G n u mu m) (hr : next t n = next t n') :
    Lp S N R W ctrl t mp m0 nb b G n' u mu m :=
  { h with
    fill := by rw [← hr]; exact h.fill
    left := by rw [← hr]; exact h.left
    r14 := by rw [← hr]; exact h.r14 }

omit [Kraken.Labels] in
/-- `-3 i`, as the code computes it. -/
theorem neg3 (i : Nat) : -BitVec.ofNat 64 i + -BitVec.ofNat 64 i * BitVec.ofNat 64 2 = -BitVec.ofNat 64 (3 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

end

section
variable [Host] {rt : Runtime} {S j k' : Nat} {tb : BitVec 64} {N R W : BitVec 64 → Prop} {ctrl nb : BitVec 64} {t u : Tab}
  {mp mu : String → Option Nat} {m0 : MachineData} {b G n : Nat} {stop : MachineState → Prop} {st : MachineState}

/-- **A bucket is found.** -/
theorem at64 (hp : NativeRustcX64.Placed code k') (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) (h : Lp S N R W ctrl t mp m0 nb b G n u mu st.data) {c : Nat} (hc : 16 * G + c = n)
    (hx : Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg st.data .rbp)) (h0 : (reg st.data .rbp).toNat % 2 ^ 16 ≠ 0)
    (hpc : st.pc = Host.addrOf (k' + 64))
    (cont : ∀ st1 i, Cur S N R W ctrl t mp m0 nb b G i u mu st1.data → reg st1.data .rcx = -BitVec.ofNat 64 (3 * i) →
      reg st1.data .r15 = BitVec.ofNat 64 t.mask → (next t (i + 1)).length < (next t n).length → st1.pc = Host.addrOf (k' + 70) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) :
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st := by
  refine goRead hp he.fn.stack hS h.mid.base.frm rfl (Rs := []) (fun _ h ↦ nomatch h) rfl w64 hpc (by decide +kernel) trivial trivial
    (fun _ h ↦ nomatch h) trivial trivial (by decide +kernel) (by decide +kernel) fun lf hlf st1 hh hf1 hoff ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  obtain ⟨o, ho, ho16, hof, hco, hlow⟩ := hx.first h0
  have hi : 16 * G + o ≤ t.mask := full_le (bare_shape he.rep.shape) h.hG ho16 hof
  have hrest : next t n = (16 * G + o) :: next t (16 * G + o + 1) :=
    rest_cons (t := bare t) hi hof (by omega) fun x h1 h2 ↦ by
      have := hlow (x - 16 * G) (by omega) (by omega)
      rwa [show 16 * G + (x - 16 * G) = x by omega] at this
  have ebp : reg st1.data .rbp = reg st.data .rbp := hm.regs .rbp _ rfl
  have h1 := h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel)
  have e13 : BinOp.apply .add .W64 (reg st.data .r9) (UnOp.apply .ctz .W32 (reg st.data .rbp)) = BitVec.ofNat 64 (16 * G + o) := by
    rw [add64, h.fix.r9, ← ofNat_self (UnOp.apply .ctz .W32 (reg st.data .rbp)), ho, ← BitVec.ofNat_add]
  refine cont st1 (16 * G + o) ⟨h1.mid, by rw [← hrest]; exact h.fill, h.hG, hi, hof, Nat.le_add_right _ _, h1.fix,
    (hm.regs .r13 _ rfl).trans e13, ?_, ?_⟩ ?_ h1.r15 (by rw [hrest]; exact Nat.lt_succ_self _) hpc1
  · rw [ebp]
    exact ⟨⟨c, hx⟩, h0, by rw [ho]⟩
  · refine h1.r14.trans ?_
    rw [hrest, List.length_cons]
  · refine (hm.regs .rcx _ rfl).trans ?_
    show BinOp.apply .add .W64 (UnOp.apply .neg .W64 (BinOp.apply .add .W64 (reg st.data .r9) (UnOp.apply .ctz .W32 (reg st.data .rbp))))
      (BinOp.apply .mul .W64 (UnOp.apply .neg .W64 (BinOp.apply .add .W64 (reg st.data .r9) (UnOp.apply .ctz .W32 (reg st.data .rbp))))
        (BitVec.ofNat 64 2)) = _
    rw [e13]
    simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
    exact neg3 _

/-- The environment of a walk that reads the old table's group `G`. -/
abbrev envG (k' : Nat) (ctrl : BitVec 64) (t : Tab) (m0 : MachineData) (G : Nat) (st : MachineState) : Env :=
  envR m0 st.data [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * G), 16)] (Host.addrOf (k' + 0)).toBitVec

/-- **A group of the old table**, in a walk's region 1. -/
theorem old_grp (hold : TabAt N st.data.dmem (oldAt ctrl t) (t.mask + 1) t) (hG : 16 * G ≤ t.mask) :
    GrpAt (envG k' ctrl t m0 G st) 1 (fun j ↦ t.ctrl (16 * G + j)) := fun j hj ↦ by
  rw [Env.base_eq (n := 16) rfl, addr_add, Nat.add_assoc]
  exact hold.ctrlB _ (by omega)

/-- **The next groups**, until one has a full bucket. The buckets left start after the group `G`. -/
theorem at57 (hp : NativeRustcX64.Placed code k') (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) : ∀ (f : Nat) {G : Nat} {st : MachineState},
    Lp S N R W ctrl t mp m0 nb b G (16 * (G + 1)) u mu st.data → t.mask < 16 * G + 16 * f → st.pc = Host.addrOf (k' + 57) →
    (∀ st1 G', Lp S N R W ctrl t mp m0 nb b G' (16 * G') u mu st1.data → next t (16 * G') = next t (16 * (G + 1)) →
      Fulls (fun j ↦ t.ctrl (16 * G' + j)) 0 (reg st1.data .rbp) → (reg st1.data .rbp).toNat % 2 ^ 16 ≠ 0 →
      st1.pc = Host.addrOf (k' + 64) → Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) →
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st
  | 0, G, st, h, hf, _, _ => absurd h.hG (by omega)
  | f + 1, G, st, h, hf, hpc, cont => by
    -- The next group has a bucket: a full one is left.
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h.left
    obtain ⟨hx1, hx2, hx3⟩ := next_mem.mp hx
    have h0 := pre_ne he hx1 hx2
    have hG1 : 16 * (G + 1) ≤ t.mask := by omega
    have hw := h.mid.base.oldRng (nb := nb) (b := b) he h0 (o := 24 * (t.mask + 1) + 16 * (G + 1)) (k := 16) (by decide) (by omega)
    have hal : (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * (G + 1))).toNat % 16 = 0 := by
      have := he.tbl.align
      rw [ctrl_at, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine goRead hp he.fn.stack hS h.mid.base.frm rfl
      (Rs := [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * (G + 1)), 16)])
      (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hw) rfl w57 hpc
      (by decide +kernel) trivial trivial (fun _ h ↦ nomatch h) ⟨?_, trivial⟩ ⟨al16_ok (r := 1) rfl hal, trivial⟩
      (by decide +kernel) (by decide +kernel) fun lf hlf st1 hh hf1 hoff ↦ ?_
    · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 (-16)) (Env.base_eq (n := 16) rfl).symm)
      refine h.fix.r11.trans ?_
      rw [ctrl_at, show BitVec.ofInt 64 (-16) = -BitVec.ofNat 64 16 from by decide, ← BitVec.sub_eq_add_neg,
        add_sub_ofNat (by omega), show 16 * (G + 1) - 16 = 16 * G by omega]
    -- The mask of the group's full bytes.
    have hgrp := old_grp (k' := k') (m0 := m0) (h.mid.base.old he h0) hG1
    have lp : ∀ {S1 : SState}, Match (envG k' ctrl t m0 (G + 1) st) S1 st1.data → keepsAll [.rdi, .rsi, .rax, .r10, .r14, .r15] S1 = true →
        S1.reg .r9 = some (.bin .add .W64 (.lit 16) (.reg .r9)) → S1.reg .r11 = some (.bin .add .W64 (.lit 16) (.reg .r11)) →
        Lp S N R W ctrl t mp m0 nb b (G + 1) (16 * (G + 1)) u mu st1.data := fun hm hk e9 e11 ↦ by
      have e := kept_regs hm (fun _ ↦ rfl) hk
      refine ⟨h.mid.keep he hn hf1 hoff, h.fill, hG1, h.left, ⟨(e _ (by simp)).trans h.fix.rdi, (e _ (by simp)).trans h.fix.rsi,
        (e _ (by simp)).trans h.fix.rax, (e _ (by simp)).trans h.fix.r10, ?_, ?_⟩, (e _ (by simp)).trans h.r14,
        (e _ (by simp)).trans h.r15⟩
      · refine (hm.regs _ _ e9).trans (add64.trans ?_)
        show BitVec.ofNat 64 16 + reg st.data .r9 = _
        rw [h.fix.r9, ← BitVec.ofNat_add, show 16 + 16 * G = 16 * (G + 1) by omega]
      · refine (hm.regs _ _ e11).trans (add64.trans ?_)
        show BitVec.ofNat 64 16 + reg st.data .r11 = _
        rw [h.fix.r11, BitVec.add_comm, addr_add, show 16 * G + 16 = 16 * (G + 1) by omega]
    have xbp : ∀ {S1 : SState}, Match (envG k' ctrl t m0 (G + 1) st) S1 st1.data →
        S1.reg .rbp = some (.bin .merge .W16 (msk 1) (.bin .xor .W16 (msk 1) (.lit 18446744073709551615))) →
        (reg st1.data .rbp).toNat % 2 ^ 16 = nlo ((msk 1).eval (envG k' ctrl t m0 (G + 1) st)) := fun hm e ↦ by
      rw [show reg st1.data .rbp = _ from hm.regs _ _ e]
      exact mergeXor_lo _ _
    rcases List.mem_cons.mp hlf with rfl | hlf
    · -- A group with no full bucket.
      obtain ⟨hm, hc, hpc1⟩ := hh
      have hz : nlo ((msk 1).eval (envG k' ctrl t m0 (G + 1) st)) = 0 := of_decide_eq_true ((xorZero _).symm.trans hc.1)
      have hbp := xbp hm (by decide +kernel)
      have hno := (nlo_fulls hgrp hbp).none (hbp.trans hz)
      have hr : next t (16 * (G + 1)) = next t (16 * (G + 1 + 1)) := rest_step (t := bare t) (by omega) fun x h1 h2 ↦ by
        have := hno (x - 16 * (G + 1)) (by omega) (Nat.zero_le _)
        rwa [show 16 * (G + 1) + (x - 16 * (G + 1)) = x by omega] at this
      exact at57 hp he hS hn f (G := G + 1) (st := st1) ((lp hm (by decide +kernel) (by decide +kernel) (by decide +kernel)).skip hr)
        (by omega) hpc1 fun st2 G' h2 h3 ↦ cont st2 G' h2 (h3.trans hr.symm)
    · rw [List.mem_singleton] at hlf
      subst hlf
      obtain ⟨hm, hc, hpc1⟩ := hh
      have hz : nlo ((msk 1).eval (envG k' ctrl t m0 (G + 1) st)) ≠ 0 := of_decide_eq_false ((xorZero _).symm.trans hc.1)
      have hbp := xbp hm (by decide +kernel)
      exact cont st1 (G + 1) (lp hm (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl (nlo_fulls hgrp hbp)
        (by rw [hbp]; exact hz) hpc1

/-- **The loop's head.** -/
theorem at53 (hp : NativeRustcX64.Placed code k') (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) (h : Lp S N R W ctrl t mp m0 nb b G n u mu st.data) {c : Nat} (hc : 16 * G + c = n)
    (hc16 : c ≤ 16) (hx : Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg st.data .rbp)) (hpc : st.pc = Host.addrOf (k' + 53))
    (cont : ∀ st1 G i, Cur S N R W ctrl t mp m0 nb b G i u mu st1.data → reg st1.data .rcx = -BitVec.ofNat 64 (3 * i) →
      reg st1.data .r15 = BitVec.ofNat 64 t.mask → (next t (i + 1)).length < (next t n).length → st1.pc = Host.addrOf (k' + 70) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) :
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st := by
  refine goRead hp he.fn.stack hS h.mid.base.frm rfl (Rs := []) (fun _ h ↦ nomatch h) rfl w53 hpc (by decide +kernel) trivial trivial
    (fun _ h ↦ nomatch h) trivial trivial (by decide +kernel) (by decide +kernel) fun lf hlf st1 hh hf1 hoff ↦ ?_
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc1, hpc1⟩ := hh
    have h1 := h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel)
    have ebp : reg st1.data .rbp = reg st.data .rbp := hm.regs .rbp _ rfl
    have hz : (reg st.data .rbp).toNat % 2 ^ 16 ≠ 0 := of_decide_eq_false ((andZero _).symm.trans (not_true hc1.1))
    exact at64 hp he hS hn h1 hc (by rw [ebp]; exact hx) (by rw [ebp]; exact hz) hpc1 fun st2 i ↦ cont st2 G i
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc1, hpc1⟩ := hh
    have h1 := h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel)
    have hz : (reg st.data .rbp).toNat % 2 ^ 16 = 0 := of_decide_eq_true ((andZero _).symm.trans (not_false hc1.1))
    have hr : next t n = next t (16 * (G + 1)) := by
      refine rest_step (t := bare t) (by omega) fun x h2 h3 ↦ ?_
      have := hx.none hz (x - 16 * G) (by omega) (by omega)
      rwa [show 16 * G + (x - 16 * G) = x by omega] at this
    refine at57 hp he hS hn (t.mask + 1) (h1.skip hr) (by omega) hpc1 fun st2 G' h2 h3 h4 h5 hpc2 ↦ ?_
    refine at64 hp he hS hn h2 (c := 0) (by omega) h4 h5 hpc2 fun st3 i h6 h7 h8 h9 ↦ cont st3 G' i h6 h7 h8 ?_
    rw [hr, ← h3]
    exact h9

end

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
