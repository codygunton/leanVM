module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Scan
public import ProverX64V3Clmul.Execute.CapFn.Spec
-- The walks' states, whose registers and writes the proofs read.
import all ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Walks
import ProverAsm.Heavy

/-!
# The names' `reserve_rehash`: from the entry to the loop

`at0`: the function resizes, for one more entry than the full table has. `At34`: the state at `fallible_with_capacity`'s return, with a new
table. `at34` spills the header's address and the counts, `at45` reads the old table's first group.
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
open ProverX64V3Clmul.Execute.CapFn (CapPre CapPost capFn nbN)
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_add_of_lt scratch_iff)
open ProverX64V3Clmul.Shim.Drop.Hints (nlo not32_lo)
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- The capacity of a table of more than 8 buckets, as the code computes it from the mask. -/
def bigB (M : BitVec 64) : BitVec 64 :=
  BinOp.apply .sub .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 M (BitVec.ofNat 64 1)) (BitVec.ofNat 64 18446744073709551608))
    (BinOp.apply .shr .W64 (BinOp.apply .add .W64 M (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3))

/-- Whether half the capacity holds one more entry than `I`. -/
def halfB (M I : BitVec 64) : Bool :=
  let c := BinOp.apply .shr .W64 (if CmpOp.apply .ult .W64 M (BitVec.ofNat 64 8) = true then M else bigB M) (BitVec.ofNat 64 1)
  CmpOp.apply .ult .W64 (BinOp.apply .add .W64 I (BitVec.ofNat 64 1)) c || CmpOp.apply .eq .W64 (BinOp.apply .add .W64 I (BitVec.ofNat 64 1)) c

/-- The capacity to ask for: one more than the old one, or one more entry. -/
def needB (M I : BitVec 64) : BitVec 64 :=
  let c := if CmpOp.apply .ult .W64 M (BitVec.ofNat 64 8) = true then BinOp.apply .add .W64 M (BitVec.ofNat 64 1)
    else BinOp.apply .add .W64 (bigB M) (BitVec.ofNat 64 1)
  let i := BinOp.apply .add .W64 I (BitVec.ofNat 64 1)
  if (CmpOp.apply .ult .W64 c i || CmpOp.apply .eq .W64 c i) = true then i else c

/-- The frame's words at `fallible_with_capacity`'s return: the old mask, and the new table's header. -/
def ex34 (t : Tab) (nb : BitVec 64) (b : Nat) : List (Nat × BitVec 64) :=
  [(24, BitVec.ofNat 64 t.mask), (48, nb + BitVec.ofNat 64 (24 * b)), (56, BitVec.ofNat 64 (b - 1)), (64, BitVec.ofNat 64 (capOf (b - 1)))]

/-- **The state at `fallible_with_capacity`'s return.** -/
structure At34 [Kraken.Labels] (S : Nat) (N R W : BitVec 64 → Prop) (ctrl : BitVec 64) (t : Tab) (m0 : MachineData) (nb : BitVec 64)
    (b : Nat) (m : MachineData) : Prop where
  mid : Mid S N R W ctrl t m0 nb b (ex34 t nb b) (new b) m
  r12 : reg m .r12 = reg m0 .rdi
  rbp : reg m .rbp = BitVec.ofNat 64 t.items
  r15 : reg m .r15 = BitVec.ofNat 64 t.mask

/-- **The state before the loop**: the new table is empty. -/
structure At45 [Kraken.Labels] (S : Nat) (N R W : BitVec 64 → Prop) (ctrl : BitVec 64) (t : Tab) (m0 : MachineData) (nb : BitVec 64)
    (b : Nat) (m : MachineData) : Prop where
  mid : Mid S N R W ctrl t m0 nb b (exD t m0 b) (new b) m
  rdi : reg m .rdi = ctrl
  rsi : reg m .rsi = nb + BitVec.ofNat 64 (24 * b)
  rax : reg m .rax = BitVec.ofNat 64 (b - 1)
  r15 : reg m .r15 = BitVec.ofNat 64 t.mask

end

public section

/-- The capacities of all tables of up to `2^34` buckets, checked. -/
private theorem cap_table : ∀ e : Fin 35, e.val ≠ 1 →
    halfB (BitVec.ofNat 64 (2 ^ e.val - 1)) (BitVec.ofNat 64 (capOf (2 ^ e.val - 1))) = false ∧
      (needB (BitVec.ofNat 64 (2 ^ e.val - 1)) (BitVec.ofNat 64 (capOf (2 ^ e.val - 1)))).toNat = capOf (2 ^ e.val - 1) + 1 := by
  decide +kernel

section
variable [Kraken.Labels] {S : Nat} {N R W : BitVec 64 → Prop} {ctrl nb : BitVec 64} {t u : Tab} {mp mu : String → Option Nat}
  {m0 m m1 : MachineData} {b : Nat}

/-- **The full table resizes**, for one more entry. -/
theorem need_val (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) :
    halfB (BitVec.ofNat 64 t.mask) (BitVec.ofNat 64 t.items) = false ∧
      (needB (BitVec.ofNat 64 t.mask) (BitVec.ofNat 64 t.items)).toNat = t.items + 1 := by
  obtain ⟨e, he1⟩ := he.rep.pow2
  have hlt := pre_mask_lt he
  have h35 : e < 35 := by
    by_contra hc
    have : 2 ^ 35 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h1 : e ≠ 1 := fun h1 ↦ by
    have := he.rep.small
    rw [h1] at he1
    omega
  have := cap_table ⟨e, h35⟩ h1
  rwa [show 2 ^ e - 1 = t.mask by omega, ← pre_items he] at this

/-- The old table is empty just when it has no block. -/
theorem items_zero (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) : t.items = 0 ↔ t.mask = 0 := by
  have h1 := pre_items he
  have h2 := he.rep.small
  unfold capOf at h1
  split at h1 <;> omega

omit [Kraken.Labels] in
/-- The new table has no full bucket. -/
theorem tabAt_new {d : DataMem} (h : ∀ j < b + 16, d.get? (nb + BitVec.ofNat 64 (24 * b + j)) = some ctrlEmpty) : TabAt N d nb b (new b) where
  ctrlB j hj := h j (by omega)
  elems _ _ hf := absurd hf (by unfold RawTable.Full; exact (by decide : ¬ ctrlEmpty.toNat < 0x80))

end

section
variable [Host] {rt : Runtime} {S j k' k'' : Nat} {tb : BitVec 64} {N R W : BitVec 64 → Prop} {ctrl nb : BitVec 64} {t : Tab}
  {mp : String → Option Nat} {m0 : MachineData} {b : Nat} {stop : MachineState → Prop} {st : MachineState}

/-- **The old table's first group.** -/
theorem at45 (hp : NativeRustcX64.Placed code k') (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) (h : At45 S N R W ctrl t m0 nb b st.data) (h0 : t.mask ≠ 0) (hpc : st.pc = Host.addrOf (k' + 45))
    (cont : ∀ st1, Lp S N R W ctrl t mp m0 nb b 0 0 (new b) (fun _ ↦ none) st1.data →
      Fulls (fun j ↦ t.ctrl (16 * 0 + j)) 0 (reg st1.data .rbp) → st1.pc = Host.addrOf (k' + 53) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) :
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st := by
  obtain ⟨x, hx, hx0⟩ := hn.pow.four
  have hfill := Fill.start he.rep hn.pow.succ (by omega)
  have hlen : (next t 0).length = t.items := (Nat.zero_add _).symm.trans hfill.count
  have hw := h.mid.base.oldRng (nb := nb) (b := b) he h0 (o := 24 * (t.mask + 1) + 16 * 0) (k := 16) (by decide) (by omega)
  have hal : (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * 0)).toNat % 16 = 0 := by
    have := he.tbl.align
    rw [ctrl_at, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine goRead hp he.fn.stack hS h.mid.base.frm rfl (Rs := [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * 0), 16)])
    (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hw) rfl w45 hpc (by decide +kernel) trivial trivial
    (fun _ h ↦ nomatch h) ⟨al0 rfl ?_, trivial⟩ ⟨al16_ok (r := 1) rfl hal, trivial⟩ (by decide +kernel) (by decide +kernel)
    fun lf hlf st1 hh hf1 hoff ↦ ?_
  · rw [ctrl_at]
    exact h.rdi.trans (BitVec.add_zero _).symm
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  have e := kept_regs (l := [.rdi, .rsi, .rax, .r15]) (m := st.data) hm (fun _ ↦ rfl) (by decide +kernel)
  have hgrp := old_grp (k' := k') (m0 := m0) (h.mid.base.old he h0) (G := 0) (Nat.zero_le _)
  have hbp : (reg st1.data .rbp).toNat % 2 ^ 16 = nlo ((msk 1).eval (envG k' ctrl t m0 0 st)) := by
    rw [show reg st1.data .rbp = _ from hm.regs .rbp (.un .not .W32 (msk 1)) (by decide +kernel)]
    exact not32_lo _
  refine cont st1 ⟨h.mid.keep he hn hf1 hoff, hfill, Nat.zero_le _, fun h1 ↦ ?_, ⟨(e _ (by simp)).trans h.rdi, (e _ (by simp)).trans h.rsi,
    (e _ (by simp)).trans h.rax, hm.regs .r10 (.lit 11400714819323198485) (by decide +kernel), hm.regs .r9 (.lit 0) (by decide +kernel), ?_⟩, ?_,
    (e _ (by simp)).trans h.r15⟩ (nlo_fulls hgrp hbp) hpc1
  · rw [h1] at hlen
    exact h0 ((items_zero he).mp hlen.symm)
  · exact ((hm.regs .r11 (.reg .rdi) (by decide +kernel)).trans h.rdi).trans (BitVec.add_zero _).symm
  · rw [hlen]
    exact (hm.regs .r14 (.load 0 16 8) (by decide +kernel)).trans (h.mid.base.frm.fm.load (List.mem_append_left _ (by simp [exD])))

/-- The environment of the walk after `fallible_with_capacity`: it reads the header. -/
abbrev envH (k' : Nat) (m0 : MachineData) (st : MachineState) : Env := envR m0 st.data [(reg m0 .rdi, 32)] (Host.addrOf (k' + 0)).toBitVec

/-- **After `fallible_with_capacity`.** -/
theorem at34 (hp : NativeRustcX64.Placed code k') (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) (h : At34 S N R W ctrl t m0 nb b st.data) (hpc : st.pc = Host.addrOf (k' + 34))
    (cont : ∀ st1, At45 S N R W ctrl t m0 nb b st1.data → t.mask ≠ 0 → st1.pc = Host.addrOf (k' + 45) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1)
    (fin : ∀ st1, At45 S N R W ctrl t m0 nb b st1.data → t.mask = 0 → st1.pc = Host.addrOf (k' + 177) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) :
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st := by
  have hf := h.mid.base.frm
  have hfew := he.few
  have htop := hn.top
  have hw : Rng S m0 st.data (AllocRd S R W m0 (tabBlk nb b :: oldBlk ctrl t)) (reg m0 .rdi, 32) :=
    (Rng.of (r := (reg m0 .rdi, 32)) (A := W) (Nat.succ_pos _) (fun i hi ↦ by
      rw [h.mid.base.at he (.inr (.inl (pre_hdr he hi)))]
      exact (he.fn.own _ (.inr (pre_hdr he hi))).1) he.noWrap he.wr fun q hq ↦ pre_off he (.inr (.inl hq))).mono fun _ h ↦ .inr (.inl h)
  refine goWalk (Ws := []) (Rs := [(reg m0 .rdi, 32)]) (j := 0) hp w34 he.fn.stack hS hf.stk (fun _ h ↦ nomatch h)
    (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hw) .nil (fun _ h ↦ nomatch h) hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ ⟨hf.fm.rsp, h.r12.trans (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h) trivial trivial
    [(0, 16, 24), (0, 32, 48)] (b := 48) (by decide +kernel) rfl (by decide) fun lf hlf st1 hh hk hs hoff ↦ ?_
  have ld : ∀ {o : Nat} {y : BitVec 64}, (o, y) ∈ ex34 t nb b → (Sym.load 0 o 8).eval (envH k' m0 st) = y := fun hy ↦ hf.fm.load (List.mem_append_left _ hy)
  have l48 := ld (o := 48) (y := nb + BitVec.ofNat 64 (24 * b)) (by simp [ex34])
  have hne : (Sym.load 0 48 8).eval (envH k' m0 st) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg BitVec.toNat (l48.symm.trans h0)
    rw [toNat_add_of_lt (by omega)] at h1
    have h2 : (0 : BitVec 64).toNat = 0 := rfl
    exact hn.ne (BitVec.eq_of_toNat_eq (by omega))
  have h16 : ((Sym.reg .rbp).eval (envH k' m0 st)).toNat = t.items :=
    (congrArg BitVec.toNat h.rbp).trans (toNat_lt64 (by omega))
  -- What both live leaves leave.
  have key : ∀ {S1 : SState}, Match (envH k' m0 st) S1 st1.data →
      S1.reg .rsp = some (.ptr 0 8) → S1.reg .rax = some (.load 0 56 8) → S1.reg .rsi = some (.load 0 48 8) →
      S1.reg .rdi = some (.load 1 0 8) → S1.reg .r15 = some (.reg .r15) →
      (∀ i < 8, findWrite 0 (16 + i) S1.mem = some (.reg .rbp, i)) → (∀ i < 8, findWrite 0 (40 + i) S1.mem = some (.ptr 1 0, i)) →
      (∀ i < 8, findWrite 0 (32 + i) S1.mem = some (.load 0 64 8, i)) → At45 S N R W ctrl t m0 nb b st1.data := by
    intro S1 hm hsp hax hsi hdi h15 g16 g40 g32
    have hlt : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ Nat.lt_of_lt_of_eq x.isLt (by decide)
    have hf0 : Frm S 128 8 [] pu m0 st1.data := (hf.sub (ex' := []) fun _ h ↦ nomatch h).next (Ws := []) he.fn.stack hS
      (fun _ h ↦ nomatch h) hm hk hs (b := 48) rfl rfl hsp
    have v16 := word_written hm (r := 0) (o := 16) (n := 8) (b := fr 128 m0) (sz := 136) rfl (by decide) g16 (hlt _)
    have v40 := word_written hm (r := 0) (o := 40) (n := 8) (b := fr 128 m0) (sz := 136) rfl (by decide) g40 (hlt _)
    have v32 := word_written hm (r := 0) (o := 32) (n := 8) (b := fr 128 m0) (sz := 136) rfl (by decide) g32 (hlt _)
    rw [show (Sym.reg .rbp).eval (envH k' m0 st) = _ from h.rbp] at v16
    rw [show (Sym.ptr 1 0).eval (envH k' m0 st) = reg m0 .rdi from (eval_ptr (sz := 32) rfl 0).trans (BitVec.add_zero _)] at v40
    rw [ld (o := 64) (y := BitVec.ofNat 64 (capOf (b - 1))) (by simp [ex34])] at v32
    have v24 : WordAt st1.data.dmem (fr 128 m0 + BitVec.ofNat 64 24) 8 (BitVec.ofNat 64 t.mask).toNat := by
      refine (hf.word (o := 24) (x := BitVec.ofNat 64 t.mask) (by simp [ex34])).of_agree fun i hi ↦ hs _ fun hq ↦ ?_
      obtain ⟨q, hq, x, sz, hx, h3, h4⟩ := hq
      rw [addr_add, fr_off he.fn.stack hS (by omega)] at h3 h4
      have h5 := fr_toNat he.fn.stack hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have hx' : some (fr 128 m0, 128 + 8) = some (x, sz) := hx
        cases hx'
        simp only at h3 h4
        omega
      · have hx' : some (fr 128 m0, 128 + 8) = some (x, sz) := hx
        cases hx'
        simp only at h3 h4
        omega
    have hf1 : Frm S 128 8 (exD t m0 b) pu m0 st1.data := (((hf0.add v40).add v32).add v16).add v24
    refine ⟨h.mid.keep he hn hf1 (fun q hq ↦ hoff q hq fun _ h ↦ nomatch h), (hm.regs _ _ hdi).trans ?_, (hm.regs _ _ hsi).trans l48,
      (hm.regs _ _ hax).trans (ld (o := 56) (y := BitVec.ofNat 64 (b - 1)) (by simp [ex34])), (hm.regs _ _ h15).trans h.r15⟩
    have w0 : WordAt st.data.dmem (reg m0 .rdi) 8 ctrl.toNat := (he.tbl.ptr).of_agree fun i hi ↦
      h.mid.base.at he (.inr (.inl (pre_hdr he (by omega))))
    exact (load_word (by rw [Env.base_eq (n := 32) rfl]; exact BitVec.add_zero _) w0).trans (ofNat_self _)
  rcases List.mem_cons.mp hlf with rfl | hlf
  · exact absurd (zero64 hh.2.1.1) hne
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := hh
    exact fin st1 (key hm rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) ((items_zero he).mp (h16.symm.trans (congrArg BitVec.toNat (zero64 hc.1)))) hpc1
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := hh
    exact cont st1 (key hm rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) (fun h0 ↦ ne64 hc.1 (BitVec.eq_of_toNat_eq (h16.trans ((items_zero he).mpr h0)))) hpc1

/-- **From the entry**, through `fallible_with_capacity`. -/
theorem at0 (hp : NativeRustcX64.Placed code k') (hpc' : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal.code k'')
    (hstop : ∀ st, AtAllocFailure st → stop st) (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 + (rt.budget + 64) ≤ S)
    (cont : ∀ st1 nb b, New S R W ctrl t m0 nb b → At34 S N R W ctrl t m0 nb b st1.data → st1.pc = Host.addrOf (k' + 34) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) :
    Go rt S tb N R W mp m0 stop (j + 1) (oldBlk ctrl t) ⟨m0, Kraken.label! strRehashLabel⟩ := by
  have hS' : 128 ≤ S := by omega
  have hstk : StackAt S m0 m0 := fun p hp ↦ ProverX64V3Clmul.KeccakGkr.stackOk_mapped he.fn.stack hp
  have hfew := he.few
  have hmask := pre_mask_lt he
  have hw : Rng S m0 m0 (AllocRd S R W m0 (oldBlk ctrl t)) (reg m0 .rdi, 32) :=
    (Rng.of (r := (reg m0 .rdi, 32)) (A := W) (Nat.succ_pos _) (fun i hi ↦ (he.fn.own _ (.inr (pre_hdr he hi))).1) he.noWrap he.wr
      fun q hq ↦ pre_off he (.inr (.inl hq))).mono fun _ h ↦ .inr (.inl h)
  refine goWalk (st := ⟨m0, Kraken.label! strRehashLabel⟩) (F := 128) (Ws := []) (Rs := [(reg m0 .rdi, 32)]) (j := 34) hp w0 he.fn.stack hS' hstk
    (fun _ h ↦ nomatch h) (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hw) .nil (fun _ h ↦ nomatch h)
    (hp.label (j := 0) rfl) (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ ⟨?_, (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h)
    trivial trivial [(0, 0, 128)] (b := 128) (by decide +kernel) rfl (by decide) fun lf hlf st1 hh hk hs hoff ↦ ?_
  · show rspOf m0 = _
    exact ((eval_ptr (sz := 136) rfl 128).trans (BitVec.sub_add_cancel _ _)).symm
  -- The header's counts.
  have l8 : (Sym.load 1 8 8).eval (wenv 128 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 34)).toBitVec) = BitVec.ofNat 64 t.mask :=
    load_word (by rw [Env.base_eq (n := 32) rfl]) he.tbl.mask
  have l24 : (Sym.load 1 24 8).eval (wenv 128 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 34)).toBitVec) = BitVec.ofNat 64 t.items :=
    load_word (by rw [Env.base_eq (n := 32) rfl]) he.tbl.items
  obtain ⟨hhalf, hneed⟩ := need_val he
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- One more entry overflows: dead.
    have h1 := congrArg BitVec.toNat (add64.symm.trans (of_decide_eq_true (eq64.symm.trans hh.2.1.1)))
    rw [l24, BitVec.toNat_add, toNat_lt64 (by omega)] at h1
    have h2 : ((t.items + 1) % 2 ^ 64) = 0 := h1
    omega
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- The table is half empty: dead.
    have h1 : halfB ((Sym.load 1 8 8).eval (wenv 128 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 34)).toBitVec))
      ((Sym.load 1 24 8).eval (wenv 128 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 34)).toBitVec)) = true := hh.2.1.1
    rw [l8, l24, hhalf] at h1
    exact absurd h1 (by decide)
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  have hf0 : Frm S 128 0 [] pu m0 st1.data := ⟨Fr.start (Ws := []) he.fn.stack hS' (fun _ h ↦ nomatch h) he.fn.df hm hs
    (by decide +kernel) rfl (by decide +kernel) rfl, fun p hp ↦ hk p (hstk p hp)⟩
  have v24 := word_written hm (r := 0) (o := 24) (n := 8) (b := fr 128 m0) (sz := 136) rfl (by decide) (v := .load 1 8 8) (by decide +kernel)
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [l8] at v24
  have hf1 := hf0.add v24
  have hoff1 : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = m0.dmem.get? q := fun q hq ↦ hoff q hq fun _ h ↦ nomatch h
  have hdi : reg st1.data .rdi = fr 128 m0 + BitVec.ofNat 64 48 := (hm.regs .rdi (.ptr 0 48) (by decide +kernel)).trans (eval_ptr (sz := 136) rfl 48)
  have hsi : (reg st1.data .rsi).toNat = 24 := congrArg BitVec.toNat (hm.regs .rsi (.lit 24) (by decide +kernel))
  have hdx : (reg st1.data .rdx).toNat = t.items + 1 := by
    have h1 : reg st1.data .rdx = needB ((Sym.load 1 8 8).eval (wenv 128 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 34)).toBitVec))
      ((Sym.load 1 24 8).eval (wenv 128 m0 [] [(reg m0 .rdi, 32)] m0 (Host.addrOf (k' + 34)).toBitVec)) := hm.regs .rdx _ rfl
    rw [h1, l8, l24, hneed]
  have hnw : NoWrap (fr 128 m0 + BitVec.ofNat 64 48) 32 := by
    have h1 := fr_noWrap he.fn.stack hS'
    have h2 := fr_off he.fn.stack hS' (o := 48) (by decide)
    have h3 := fr_toNat he.fn.stack hS'
    unfold NoWrap at h1 ⊢
    omega
  have hin : ∀ q, InRange (fr 128 m0 + BitVec.ofNat 64 48) 32 q → ∃ o, 48 ≤ o ∧ o < 80 ∧ q = fr 128 m0 + BitVec.ofNat 64 o := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact ⟨48 + i, by omega, by omega, addr_add _ _ _⟩
  have hsk := stackOk_down he.fn.stack hf1.stk hf1.rsp0 hS
  -- The call.
  refine AllocFn.call (k₂ := j) (k := 1) (S' := rt.budget + 64) (R' := fun _ ↦ False) (W' := InRange (fr 128 m0 + BitVec.ofNat 64 48) 32)
    (cs := []) (rest := oldBlk ctrl t) (capFn hpc' (Nat.le_refl _) hstop) hpc1.1 ⟨hsk, hf1.fm.df, fun l hl hne ↦ ?_, hdi ▸ hnw,
      fun q hq ↦ hdi ▸ hq, fun q hq ↦ ?_, by omega, by omega, by omega, rfl⟩
    ⟨fun _ h ↦ h.elim, fun q hq ↦ ?_, fun q hq ↦ hf1.down he.fn.stack hS hq⟩ (fun q ⟨_, h, _⟩ ↦ nomatch h) fun cs' st2 hpc2 hrsp hreg hQ hfr ↦ ?_
  · obtain ⟨h1, h2, h3⟩ := he.fn.got l hl hne
    exact ⟨h1.of_agree fun i hi ↦ hoff1 _ (h3 _ (inRange_at h2 hi)), h2, fun q hq h4 ↦ h3 q hq (hf1.down he.fn.stack hS h4)⟩
  · obtain ⟨o, ho, ho', rfl⟩ := hin q hq
    exact ⟨hf1.stk _ (frame_scr he.fn.stack hS' (by omega)), hf1.miss he.fn.stack hS (by omega) (by omega)⟩
  · obtain ⟨o, ho, ho', rfl⟩ := hin q hq
    exact .inr (.inl (frame_scr he.fn.stack hS' (by omega)))
  -- The new table.
  obtain ⟨hdf, nb, b, rfl, hbk, htab, hblk⟩ := hQ
  rw [hsi] at htab hblk hfr ⊢
  rw [hdx] at hbk
  rw [hdi] at htab
  obtain ⟨⟨e, hb, he2, -⟩, hcap, hle⟩ := hbk
  have hpow : Pow b := ⟨e, hb, he2⟩
  obtain ⟨x, hx, hx0⟩ := hpow.four
  have hoffb : ctrlOff 24 b = 24 * b := by unfold ctrlOff; omega
  have hnb : nbN 24 b = 25 * b + 16 := by unfold nbN; omega
  rw [hnb] at hblk hfr ⊢
  obtain ⟨hne, -, hmap, -, htop⟩ := hblk _ (List.mem_singleton_self _)
  simp only at hne hmap htop
  have hn : New S R W ctrl t m0 nb b := ⟨hpow, by omega, hcap, htab.align, hne, htop, fun q hq ↦ hfr.off q ⟨_, List.mem_singleton_self _, hq⟩⟩
  obtain ⟨wp, wm, wg, -, -, hctrl⟩ := htab
  rw [hoffb] at wp hctrl
  have hcl := RawTable.capOf_lt (b - 1)
  -- The frame.
  have hf2 : Frm S 128 8 [(24, BitVec.ofNat 64 t.mask)] pu m0 st2.data := by
    refine hf1.call hrsp hdf (fun p hp ↦ hfr.mapped p (allocRd_stk hp) (hf1.stk p hp)) fun q hq i hi ↦ ?_
    obtain ⟨h1, h2⟩ := above (b := 24) (show aboveOk 24 128 [(24, BitVec.ofNat 64 t.mask)] pu = true from rfl) hq
    refine hfr.same _ (allocRd_stk (frame_scr he.fn.stack hS' (by omega))) (fun h3 ↦ ?_) (hf1.miss he.fn.stack hS (by omega) (by omega))
    have h4 : q.1 = 24 ∨ 80 ≤ q.1 := by
      simp only [svOf, pu, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [Sym.inRange_iff hnw, fr_off he.fn.stack hS' (by omega), fr_off he.fn.stack hS' (by omega)] at h3
    omega
  have a8 : fr 128 m0 + BitVec.ofNat 64 48 + 8#64 = fr 128 m0 + BitVec.ofNat 64 56 := addr_add _ 48 8
  have a16 : fr 128 m0 + BitVec.ofNat 64 48 + 16#64 = fr 128 m0 + BitVec.ofNat 64 64 := addr_add _ 48 16
  rw [a8, ← toNat_lt64 (n := b - 1) (by omega)] at wm
  rw [a16, ← toNat_lt64 (n := capOf (b - 1)) (by omega)] at wg
  have hf3 : Frm S 128 8 (ex34 t nb b) pu m0 st2.data := (((hf2.add wg).add wm).add wp).sub fun q hq ↦ by
    simp only [ex34, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl <;> simp
  refine cont st2 nb b hn ⟨⟨⟨hf3, fun q hq h1 ↦ ?_⟩, hmap, tabAt_new hctrl⟩, ?_, ?_, ?_⟩ (hpc2.trans hpc1.2)
  · refine (hfr.same q hq (fun h2 ↦ ?_) fun h2 ↦ h1 (hf1.down he.fn.stack hS h2)).trans (hoff1 q h1)
    obtain ⟨o, ho, ho', rfl⟩ := hin q h2
    exact h1 (frame_scr he.fn.stack hS' (by omega))
  · exact ((hreg .r12 rfl).trans (hm.regs .r12 (.ptr 1 0) (by decide +kernel))).trans ((eval_ptr (sz := 32) rfl 0).trans (BitVec.add_zero _))
  · exact ((hreg .rbp rfl).trans (hm.regs .rbp (.load 1 24 8) (by decide +kernel))).trans l24
  · exact ((hreg .r15 rfl).trans (hm.regs .r15 (.load 1 8 8) (by decide +kernel))).trans l8

end

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
