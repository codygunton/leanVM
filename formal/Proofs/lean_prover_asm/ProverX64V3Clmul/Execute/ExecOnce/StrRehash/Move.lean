module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Scan
-- The walks' states, whose registers and writes the proofs read.
import all ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Walks
import ProverAsm.Heavy

/-!
# The names' `reserve_rehash`: a bucket is moved

`at133`: the slot's control byte, its mirror (`134`) and the entry (`140`) are written, and the loop goes on (`Lp`) or ends (`Done`).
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
open ProverAsm.Runtime.Topo.HashSet.Rehash (byte_trunc in_part apart_sub)

public section

section
variable [Kraken.Labels] {S : Nat} {N R W : BitVec 64 → Prop} {ctrl nb : BitVec 64} {t u : Tab} {mp mu : String → Option Nat}
  {m0 m m1 : MachineData} {ex ex' : List (Nat × BitVec 64)} {b : Nat} {Ws : List (BitVec 64 × Nat)}

/-- **A state after writes into the new block.** -/
theorem Base.put (hn : New S R W ctrl t m0 nb b) (h : Base S R W ctrl t m0 ex m) (hf : Frm S 128 8 ex' pu m0 m1)
    (hs : Off S m0 Ws m.dmem m1.dmem) (hW : ∀ w ∈ Ws, ∀ q, InRange w.1 w.2 q → InRange nb (25 * b + 16) q) :
    Base S R W ctrl t m0 ex' m1 :=
  ⟨hf, fun q hq h1 ↦ (hs q h1 fun w hw h2 ↦ hn.off q (hW w hw q h2) hq).trans (h.same q hq h1)⟩

/-- A part of the new block is in it. -/
theorem New.part (hn : New S R W ctrl t m0 nb b) {o k : Nat} (ho : o + k ≤ 25 * b + 16) {q : BitVec 64}
    (hq : InRange (nb + BitVec.ofNat 64 o) k q) : InRange nb (25 * b + 16) q := by
  obtain ⟨i, hi, rfl⟩ := inRange_off hq
  rw [addr_add]
  exact inRange_at hn.noWrap (by omega)

/-- A byte of the new block that a write of a part misses. -/
theorem New.miss (hn : New S R W ctrl t m0 nb b) {o k q : Nat} (hk : 0 < k) (ho : o + k ≤ 25 * b + 16) (hq : q < 25 * b + 16)
    (hd : ¬ (o ≤ q ∧ q < o + k)) {d d' : DataMem} (hs : Off S m0 [(nb + BitVec.ofNat 64 o, k)] d d') :
    d'.get? (nb + BitVec.ofNat 64 q) = d.get? (nb + BitVec.ofNat 64 q) := by
  refine hs _ (hn.safe hq) fun w hw h ↦ ?_
  rw [List.mem_singleton] at hw
  subst hw
  exact hd ((in_part hn.noWrap ho hk hq).mp h)

/-- The byte that a walk writes at a region's start. -/
theorem byte_written {env : Env} {S1 : SState} (hm : Match env S1 m1) {a : BitVec 64} (hb : env.regions[1]? = some (a, 1)) {c : UInt8}
    (hw : findWrite 1 0 S1.mem = some (.un .trunc .W8 (.reg .rcx), 0)) (hc : UInt8.ofNat (env.regs .rcx).toNat = c) :
    m1.dmem.get? a = some c := by
  have h1 := word_written hm (r := 1) (o := 0) (n := 1) hb (by decide) (v := .un .trunc .W8 (.reg .rcx)) (fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    exact hw) (by
      rw [Sym.eval]
      simp only [UnOp.apply]
      rw [toNat_ext, toNat_low]
      exact Nat.mod_lt _ (by decide))
  have h2 := h1.bytes 0 (by decide)
  rw [show a + BitVec.ofNat 64 (0 + 0) = a from BitVec.add_zero _] at h2
  refine h2.trans (congrArg some ?_)
  rw [← hc]
  exact byte_trunc _

/-- **A word that a walk copies**: its bytes. -/
theorem word_copied {env : Env} {S1 : SState} (hm : Match env S1 m1) {a a' : BitVec 64} (hb : env.regions[1]? = some (a', 24))
    (hb2 : env.regions[2]? = some (a, 24)) (hmp : Mapped env.mem0 a 24) {o : Nat} (ho : o + 8 ≤ 24)
    (hw : ∀ i < 8, findWrite 1 (o + i) S1.mem = some (.load 2 o 8, i)) : ∀ i < 8,
    m1.dmem.get? (a' + BitVec.ofNat 64 (o + i)) = env.mem0.get? (a + BitVec.ofNat 64 (o + i)) := fun i hi ↦ by
  have h1 : WordAt env.mem0 (a + BitVec.ofNat 64 o) 8 (wordOf env.mem0 (a + BitVec.ofNat 64 o) 8) :=
    ⟨fun i hi ↦ by rw [addr_add]; exact hmp _ (by omega), rfl⟩
  have hv : (Sym.load 2 o 8).eval env = BitVec.ofNat 64 (wordOf env.mem0 (a + BitVec.ofNat 64 o) 8) :=
    load_word (by rw [Env.base_eq hb2]) h1
  have h2 := word_written hm (r := 1) (o := o) (n := 8) hb ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [hv, toNat_lt64 (ProverAsm.Runtime.Topo.HashSet.Rehash.word_lt h1)] at h2
  rw [← addr_add, ← addr_add, h2.byte hi, h1.byte hi]

omit [Kraken.Labels] in
theorem not_ofNat (n : Nat) : (~~~ BitVec.ofNat 64 n) = -BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_not, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

/-- `-3 (n + 1)`, as the code computes it. -/
theorem not3_eval {env : Env} {r : Reg64} {n : Nat} (h : env.regs r = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 (.un .not .W64 (.reg r)) (.bin .mul .W64 (.un .not .W64 (.reg r)) (.lit 2))).eval env =
      -BitVec.ofNat 64 (3 * (n + 1)) := by
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, h]
  rw [not_ofNat]
  exact neg3 _

end

section
variable [Host] {rt : Runtime} {S j k' : Nat} {tb : BitVec 64} {N R W : BitVec 64 → Prop} {ctrl nb : BitVec 64} {t u : Tab}
  {mp mu : String → Option Nat} {m0 : MachineData} {b G i s : Nat} {stop : MachineState → Prop} {st : MachineState}

/-- **The slot `s` of the new table gets the entry of the old bucket `i`.** -/
theorem at133 (hp : NativeRustcX64.Placed code k') (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) (h : Got S N R W ctrl t mp m0 nb b G i s u mu st.data) (hpc : st.pc = Host.addrOf (k' + 133))
    (cont : ∀ st1 u' mu' c, Lp S N R W ctrl t mp m0 nb b G (i + 1) u' mu' st1.data → 16 * G + c = i + 1 → c ≤ 16 →
      Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg st1.data .rbp) → st1.pc = Host.addrOf (k' + 53) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1)
    (fin : ∀ st1 u', Done S N R W ctrl t mp m0 nb b u' st1.data → st1.pc = Host.addrOf (k' + 177) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) :
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st := by
  have hble := hn.le
  obtain ⟨x, hx, hx0⟩ := hn.pow.four
  have hum := h.fill.mask_eq
  have hi := h.hi
  have h0 := pre_ne he hi h.hf
  have hs : s ≤ b - 1 := hum ▸ (h.fill.rep.findInsertSlot_spec h.slot).1
  have hmp : RawTable.mirrorPos u.mask s = RawTable.mirrorPos (b - 1) s := by rw [hum]
  have hmr : 16 ≤ RawTable.mirrorPos (b - 1) s ∧ RawTable.mirrorPos (b - 1) s ≤ b + 15 := by
    have : (s + 16 * (b - 1)) % (b - 1 + 1) < b - 1 + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    unfold RawTable.mirrorPos
    omega
  obtain ⟨-, hom, how, -⟩ := pre_held he h0
  -- The control byte.
  refine goWalk (Ws := [(nb + BitVec.ofNat 64 (24 * b + s), 1)]) (Rs := []) (j := 0) hp w133 he.fn.stack hS h.mid.base.frm.stk
    (fun w hw ↦ by rw [List.mem_singleton] at hw; rw [hw]; exact h.mid.newWr hn (Nat.succ_pos _) (by omega)) (fun _ h ↦ nomatch h)
    (List.pairwise_singleton _ _) (fun _ _ _ h ↦ nomatch h) hpc (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩
    ⟨h.mid.base.frm.fm.rsp, trivial⟩ trivial (fun _ h ↦ nomatch h) ⟨al0 rfl (add64.trans (by
      show reg st.data .rsi + reg st.data .r8 = _
      rw [h.fix.rsi, h.r8, addr_add])), trivial⟩ trivial [(1, 0, 1)] (b := 8) (by decide +kernel) rfl (by decide)
    fun lf hlf st1 hh hk1 hs1 hoff1 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := hh
  have hW1 := (h.mid.newWr hn (o := 24 * b + s) (k := 1) (Nat.succ_pos _) (by omega) (bs := oldBlk ctrl t)).win
  have hf1 := h.mid.base.frm.next (Ws := [(nb + BitVec.ofNat 64 (24 * b + s), 1)]) he.fn.stack hS
    (fun w hw ↦ by rw [List.mem_singleton] at hw; rw [hw]; exact hW1) hm1 hk1 hs1 (b := 8) rfl rfl rfl
  have hB1 := h.mid.base.put hn hf1 hoff1 fun w hw q hq ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact hn.part (by simp only; omega) hq
  have hM1 : Mapped st1.data.dmem nb (25 * b + 16) := fun i hi ↦ hk1 _ (h.mid.mapped i hi)
  have hb1 : st1.data.dmem.get? (nb + BitVec.ofNat 64 (24 * b + s)) = some (h2 (strFoldHash (t.key i))) :=
    byte_written hm1 rfl (by decide +kernel) (congrArg UInt8.ofNat h.rcx)
  -- Its mirror.
  have hmir : ∀ {bs : List (BitVec 64 × Nat)}, Rng S m0 st1.data (AllocWr S W m0 (tabBlk nb b :: bs))
      (nb + BitVec.ofNat 64 (24 * b + RawTable.mirrorPos (b - 1) s), 1) := fun {bs} ↦
    rng_part hM1 hn.noWrap (fun _ hq ↦ .inr (.inr ⟨_, List.mem_cons_self, hq⟩)) (fun _ hi ↦ hn.safe hi) (Nat.succ_pos _) (by omega)
  refine goWalk (Ws := [(nb + BitVec.ofNat 64 (24 * b + RawTable.mirrorPos (b - 1) s), 1)]) (Rs := []) (j := 0) hp w134 he.fn.stack hS
    hf1.stk (fun w hw ↦ by rw [List.mem_singleton] at hw; rw [hw]; exact hmir) (fun _ h ↦ nomatch h)
    (List.pairwise_singleton _ _) (fun _ _ _ h ↦ nomatch h) hpc1 (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩
    ⟨hf1.fm.rsp, trivial⟩ trivial (fun _ h ↦ nomatch h) ⟨?_, trivial⟩ trivial [(1, 0, 1)] (b := 8) (by decide +kernel) rfl (by decide)
    fun lf hlf st2 hh hk2 hs2 hoff2 ↦ ?_
  · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 (-16)) (Env.base_eq (n := 1) rfl).symm)
    refine add64.trans ?_
    show reg st1.data .rsi + reg st1.data .rdx = _
    rw [show reg st1.data .rsi = _ from (hm1.regs .rsi _ rfl).trans h.fix.rsi, show reg st1.data .rdx = _ from (hm1.regs .rdx _ rfl).trans h.rdx,
      show BitVec.ofInt 64 (-16) = -BitVec.ofNat 64 16 from by decide, ← BitVec.sub_eq_add_neg, add_sub_ofNat (by omega), addr_add]
    congr 2
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm2, -, hpc2⟩ := hh
  have hf2 := hf1.next (Ws := [(nb + BitVec.ofNat 64 (24 * b + RawTable.mirrorPos (b - 1) s), 1)]) he.fn.stack hS
    (fun w hw ↦ by rw [List.mem_singleton] at hw; rw [hw]; exact (hmir (bs := [])).win) hm2 hk2 hs2 (b := 8) rfl rfl rfl
  have hB2 := hB1.put hn hf2 hoff2 fun w hw q hq ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact hn.part (by simp only; omega) hq
  have hM2 : Mapped st2.data.dmem nb (25 * b + 16) := fun i hi ↦ hk2 _ (hM1 i hi)
  have hb2 : st2.data.dmem.get? (nb + BitVec.ofNat 64 (24 * b + RawTable.mirrorPos (b - 1) s)) = some (h2 (strFoldHash (t.key i))) :=
    byte_written hm2 rfl (by decide +kernel) (congrArg UInt8.ofNat ((congrArg BitVec.toNat (hm1.regs .rcx _ rfl)).trans h.rcx))
  -- The registers at `140`.
  have e : ∀ r ∈ ([.rdi, .rsi, .rax, .r10, .r9, .r11, .r14, .r15, .rbp] : List Reg64), reg st2.data r = reg st.data r := fun r hr ↦
    (kept_regs hm2 (fun _ ↦ rfl) (by decide +kernel) r hr).trans (kept_regs hm1 (fun _ ↦ rfl) (by decide +kernel) r hr)
  have rcx2 : reg st2.data .rcx = -BitVec.ofNat 64 (3 * (i + 1)) :=
    (hm2.regs .rcx _ (by decide +kernel)).trans (not3_eval (r := .r13) ((hm1.regs .r13 _ rfl).trans h.r13))
  have rdx2 : reg st2.data .rdx = -BitVec.ofNat 64 (3 * (s + 1)) :=
    (hm2.regs .rdx _ (by decide +kernel)).trans (not3_eval (r := .r8) ((hm1.regs .r8 _ rfl).trans h.r8))
  -- The entry.
  have hnew : ∀ {bs : List (BitVec 64 × Nat)}, Rng S m0 st2.data (AllocWr S W m0 (tabBlk nb b :: bs))
      (nb + BitVec.ofNat 64 (24 * (b - 1 - s)), 24) := fun {bs} ↦
    rng_part hM2 hn.noWrap (fun _ hq ↦ .inr (.inr ⟨_, List.mem_cons_self, hq⟩)) (fun _ hi ↦ hn.safe hi) (Nat.succ_pos _) (by omega)
  have hold := hB2.oldRng (nb := nb) (b := b) he h0 (o := 24 * (t.mask + 1 - 1 - i)) (k := 24) (Nat.succ_pos _) (by omega)
  refine goWalk (Ws := [(nb + BitVec.ofNat 64 (24 * (b - 1 - s)), 24)])
    (Rs := [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)]) (j := 0) hp w140 he.fn.stack hS
    hf2.stk (fun w hw ↦ by rw [List.mem_singleton] at hw; rw [hw]; exact hnew)
    (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hold) (List.pairwise_singleton _ _) (fun w hw r hr ↦ ?_) hpc2
    (by decide +kernel) rfl ⟨rfl, rfl, rfl, trivial⟩ ⟨hf2.fm.rsp, trivial⟩ trivial (fun _ h ↦ nomatch h)
    ⟨al0 rfl ?_, al0 rfl ?_, trivial⟩ trivial [(1, 0, 24)] (b := 8) (by decide +kernel) rfl (by decide)
    fun lf hlf st3 hh hk3 hs3 hoff3 ↦ ?_
  · rw [List.mem_singleton] at hw hr
    subst hw hr
    exact apart_sub hn.noWrap how (hn.apart he h0) (by simp only; omega) (by simp only; omega) (Nat.succ_pos _) (Nat.succ_pos _)
  · rw [idx_eval ((e .rdi (by simp)).trans h.fix.rdi) rcx2, old_bucket hi]
  · rw [idx_eval ((e .rsi (by simp)).trans h.fix.rsi) rdx2, add_sub_ofNat (by omega)]
    congr 2
    omega
  -- What both leaves leave: the new table with the entry.
  have key : ∀ {S1 : SState}, Match (wenv 128 m0 [(nb + BitVec.ofNat 64 (24 * (b - 1 - s)), 24)]
      [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)] st2.data (Host.addrOf (k' + 0)).toBitVec) S1 st3.data →
      S1.reg .rsp = some (.ptr 0 8) → (∀ j < 8, findWrite 1 (0 + j) S1.mem = some (.load 2 0 8, j)) →
      (∀ j < 8, findWrite 1 (8 + j) S1.mem = some (.load 2 8 8, j)) → (∀ j < 8, findWrite 1 (16 + j) S1.mem = some (.load 2 16 8, j)) →
      Mid S N R W ctrl t m0 nb b (exD t m0 b) (u.setSlot s (t.key i) (t.val i) (h2 (strFoldHash (t.key i)))) st3.data := by
    intro S1 hm hsp g0 g8 g16
    have hf3 := hf2.next (Ws := [(nb + BitVec.ofNat 64 (24 * (b - 1 - s)), 24)]) he.fn.stack hS
      (fun w hw ↦ by rw [List.mem_singleton] at hw; rw [hw]; exact (hnew (bs := [])).win) hm hk3 hs3 (b := 8) rfl rfl hsp
    have hB3 := hB2.put hn hf3 hoff3 fun w hw q hq ↦ by
      rw [List.mem_singleton] at hw
      subst hw
      exact hn.part (by simp only; omega) hq
    have cp : ∀ o < 24, st3.data.dmem.get? (nb + BitVec.ofNat 64 (24 * (b - 1 - s)) + BitVec.ofNat 64 o) =
        st2.data.dmem.get? (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)) + BitVec.ofNat 64 o) := fun o ho ↦ by
      have hmp2 := hold.win.2.1
      have h3 : o < 8 ∨ (8 ≤ o ∧ o < 16) ∨ 16 ≤ o := by omega
      rcases h3 with h3 | h3 | h3
      · have := word_copied hm rfl rfl hmp2 (o := 0) (by decide) g0 o h3
        rwa [Nat.zero_add] at this
      · have := word_copied hm rfl rfl hmp2 (o := 8) (by decide) g8 (o - 8) (by omega)
        rwa [show 8 + (o - 8) = o by omega] at this
      · have := word_copied hm rfl rfl hmp2 (o := 16) (by decide) g16 (o - 16) (by omega)
        rwa [show 16 + (o - 16) = o by omega] at this
    have hN : ∀ q, N q → R q := he.names
    refine ⟨hB3, fun i hi ↦ hk3 _ (hM2 i hi), h.mid.mem.put h.fill.rep.shape (by omega) (by omega) (fun o ho hos ↦ ?_)
      (entry_move ((hB2.old he h0).elems i (by omega) h.hf) cp fun q hq ↦
        (hB3.at he (.inl (hN q hq))).trans (hB2.at he (.inl (hN q hq))).symm) (fun o ho h1 h2 h3 ↦ ?_)
      fun q hq ↦ (hB3.at he (.inl (hN q hq))).trans (h.mid.base.at he (.inl (hN q hq))).symm⟩
    · rw [hmp] at hos
      rw [hn.miss (Nat.succ_pos _) (by omega) (by omega) (by omega) hoff3]
      by_cases hom : o = RawTable.mirrorPos (b - 1) s
      · rw [hom]
        exact hb2
      · obtain rfl := hos.resolve_right hom
        exact (hn.miss (Nat.succ_pos _) (by omega) (by omega) (by omega) hoff2).trans hb1
    · rw [hmp] at h3
      exact (hn.miss (Nat.succ_pos _) (by omega) (by omega) (by omega) hoff3).trans
        ((hn.miss (Nat.succ_pos _) (by omega) (by omega) (by omega) hoff2).trans
          (hn.miss (Nat.succ_pos _) (by omega) (by omega) (by omega) hoff1))
  have hfill := h.fill.step h.slot (by have := hn.cap; omega)
  have hlen64 : (next t (i + 1)).length < 2 ^ 64 := by
    have := next_len_lt (t := t) (n := i + 1)
    have := pre_mask_lt he
    omega
  have r14 : (reg st2.data .r14).toNat = (next t (i + 1)).length := by rw [e _ (by simp), h.r14, toNat_lt64 hlen64]
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- More buckets.
    obtain ⟨hm, hc2, hpc3⟩ := hh
    have hne : reg st2.data .r14 ≠ 0 := ne64 (not_true hc2.1)
    have e' : ∀ r ∈ ([.rdi, .rsi, .rax, .r10, .r9, .r11, .r14, .r15, .rbp] : List Reg64), reg st3.data r = reg st.data r := fun r hr ↦
      (kept_regs hm (fun _ ↦ rfl) (by decide +kernel) r hr).trans (e r hr)
    obtain ⟨c, hc, hc16, hcf⟩ := h.rbp
    refine cont st3 _ _ c ⟨key hm rfl (by decide +kernel) (by decide +kernel) (by decide +kernel), hfill, h.hG, fun h1 ↦ hne ?_,
      ⟨(e' _ (by simp)).trans h.fix.rdi, (e' _ (by simp)).trans h.fix.rsi, (e' _ (by simp)).trans h.fix.rax,
        (e' _ (by simp)).trans h.fix.r10, (e' _ (by simp)).trans h.fix.r9, (e' _ (by simp)).trans h.fix.r11⟩,
      (e' _ (by simp)).trans h.r14, (e' _ (by simp)).trans h.r15⟩ hc hc16 (by rw [e' .rbp (by simp)]; exact hcf) hpc3
    exact BitVec.eq_of_toNat_eq (by rw [r14, h1]; rfl)
  · -- The last one.
    rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc2, hpc3⟩ := hh
    have hz : reg st2.data .r14 = 0 := zero64 (not_false hc2.1)
    have hnil : next t (i + 1) = [] := List.length_eq_zero_iff.mp (by rw [← r14, hz]; rfl)
    have e' : ∀ r ∈ ([.rdi, .rsi, .rax, .r10, .r9, .r11, .r14, .r15, .rbp] : List Reg64), reg st3.data r = reg st.data r := fun r hr ↦
      (kept_regs hm (fun _ ↦ rfl) (by decide +kernel) r hr).trans (e r hr)
    rw [hnil] at hfill
    exact fin st3 _ (hfill.fin (key hm rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)) ((e' _ (by simp)).trans h.fix.rdi)
      ((e' _ (by simp)).trans h.fix.rsi) ((e' _ (by simp)).trans h.fix.rax) ((e' _ (by simp)).trans h.r15)) hpc3

end

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
