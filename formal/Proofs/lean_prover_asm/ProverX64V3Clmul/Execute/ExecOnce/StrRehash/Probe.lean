module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.HashStep
-- The walks' states, whose registers and writes the proofs read.
import all ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Walks
import ProverAsm.Heavy
import ProverX64V3Clmul.DropGlue.SegLinks

/-!
# The names' `reserve_rehash`: the probe of the new table

`at117` and `at152` probe the new table for a group with a bucket that is not full, `at125` finds the bucket (`Got`), as the model's
`findInsertSlot` does.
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
open ProverAsm.Runtime.Topo.HashSet.Rehash (mask_zero slot_test shr57 small_of)
open ProverX64V3Clmul.DropGlue.Seg (blsr_lo)

public section

section
variable [Kraken.Labels] {S : Nat} {N R W : BitVec 64 → Prop} {ctrl nb : BitVec 64} {t u : Tab} {mp mu : String → Option Nat}
  {m0 m m1 : MachineData} {ex : List (Nat × BitVec 64)} {b G i s : Nat}

/-- **A group of the new table**, in a walk's region 1. -/
theorem Mid.grp (h : Mid S N R W ctrl t m0 nb b ex u m) (hb : 1 ≤ b) {q : Nat} (hq : q ≤ b - 1) {ret : BitVec 64} :
    GrpAt (envR m0 m [(nb + BitVec.ofNat 64 (24 * b + q), 16)] ret) 1 (fun j ↦ u.ctrl (q + j)) := fun j hj ↦ by
  rw [Env.base_eq (n := 16) rfl, addr_add, Nat.add_assoc]
  exact h.mem.ctrlB _ (by omega)

/-- **`Got`**, from the slot's register in a walk's leaf. -/
theorem got_of (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hn : New S R W ctrl t m0 nb b)
    (h : Cur S N R W ctrl t mp m0 nb b G i u mu m) (h15 : reg m .r15 = BitVec.ofNat 64 t.mask)
    (hcx : reg m .rcx = BitVec.ofNat 64 (strFoldHash (t.key i))) (hsl : u.findInsertSlot (strFoldHash (t.key i)) = some s)
    (hf : Frm S 128 8 (exD t m0 b) pu m0 m1) (hs : ∀ q, ¬ scratchRet m0 S q → m1.dmem.get? q = m.dmem.get? q) {env : Env} {S1 : SState}
    (hm : Match env S1 m1) (hv : ∀ r, env.regs r = reg m r) (hk : keepsAll [.rdi, .rsi, .rax, .r10, .r9, .r11, .r13, .r15] S1 = true)
    {x : Sym} (hx : x.eval env = BitVec.ofNat 64 s) (e8 : S1.reg .r8 = some x)
    (ecx : S1.reg .rcx = some (.bin .shr .W64 (.reg .rcx) (.lit 57)))
    (edx : S1.reg .rdx = some (.bin .and .W64 (.bin .add .W64 x (.lit 18446744073709551600)) (.reg .rax)))
    (ebp : S1.reg .rbp = some (.bin .and .W32 (.reg .rbp) (.bin .sub .W32 (.reg .rbp) (.lit 1))))
    (e14 : S1.reg .r14 = some (.bin .sub .W64 (.reg .r14) (.lit 1))) :
    Got S N R W ctrl t mp m0 nb b G i s u mu m1 := by
  have e := kept_regs hm hv hk
  obtain ⟨⟨c0, hx0⟩, hnz, hctz⟩ := h.rbp
  obtain ⟨o, ho, ho16, -, -, -⟩ := hx0.first hnz
  exact {
    mid := h.mid.keep he hn hf hs
    fill := h.fill
    hG := h.hG
    hi := h.hi
    hf := h.hf
    slot := hsl
    fix := ⟨(e _ (by simp)).trans h.fix.rdi, (e _ (by simp)).trans h.fix.rsi, (e _ (by simp)).trans h.fix.rax,
      (e _ (by simp)).trans h.fix.r10, (e _ (by simp)).trans h.fix.r9, (e _ (by simp)).trans h.fix.r11⟩
    r13 := (e _ (by simp)).trans h.r13
    rbp := by
      refine ⟨o + 1, by omega, by omega, ?_⟩
      have := hx0.clear hnz (y := reg m1 .rbp) (by
        rw [show reg m1 .rbp = _ from hm.regs _ _ ebp]
        show (BinOp.apply .and .W32 (env.regs .rbp) (BinOp.apply .sub .W32 (env.regs .rbp) (BitVec.ofNat 64 1))).toNat % 2 ^ 16 = _
        rw [hv]
        exact blsr_lo _ hnz)
      rwa [ho] at this
    r14 := by
      refine (hm.regs _ _ e14).trans (sub64.trans ?_)
      show env.regs .r14 - BitVec.ofNat 64 1 = _
      rw [hv, show reg m .r14 = _ from h.r14, ProverAsm.Runtime.Topo.HashSet.Rehash.pred_ofNat]
    r15 := (e _ (by simp)).trans h15
    r8 := (hm.regs _ _ e8).trans hx
    rcx := by
      refine (congrArg BitVec.toNat (hm.regs _ _ ecx)).trans ((shr57 _).trans ?_)
      show (env.regs .rcx).toNat / 2 ^ 57 = _
      rw [hv, show reg m .rcx = _ from hcx, toNat_lt64 (strFoldHash_lt _)]
    rdx := by
      refine (hm.regs _ _ edx).trans ?_
      obtain ⟨f, hf1, -⟩ := hn.pow
      have hle := hn.le
      have hf64 : f ≤ 64 := by
        by_contra hc
        have : 2 ^ 65 ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h1 := Nat.one_le_two_pow (n := f)
      refine Eq.trans ?_ (ProverAsm.Runtime.Topo.HashSet.Rehash.mirror_apply (i := s) (m := b - 1) (n := f) (by omega) hf64)
      show BinOp.apply .and .W64 (BinOp.apply .add .W64 (x.eval env) (BitVec.ofNat 64 18446744073709551600)) (env.regs .rax) = _
      rw [hx, hv, show reg m .rax = _ from h.fix.rax] }

end

section
variable [Host] {rt : Runtime} {S j k' : Nat} {tb : BitVec 64} {N R W : BitVec 64 → Prop} {ctrl nb : BitVec 64} {t u : Tab}
  {mp mu : String → Option Nat} {m0 : MachineData} {b G i : Nat} {stop : MachineState → Prop} {st : MachineState}

/-- The environment of a walk that reads the new table's group at `q`. -/
abbrev envN (k' : Nat) (nb : BitVec 64) (m0 : MachineData) (b q : Nat) (st : MachineState) : Env :=
  envR m0 st.data [(nb + BitVec.ofNat 64 (24 * b + q), 16)] (Host.addrOf (k' + 0)).toBitVec

/-- **The slot's bucket is not full, or the table is small** and the first group has the slot. -/
theorem at125 (hp : NativeRustcX64.Placed code k') (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) (h : Cur S N R W ctrl t mp m0 nb b G i u mu st.data)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 t.mask) (hcx : reg st.data .rcx = BitVec.ofNat 64 (strFoldHash (t.key i)))
    {q o : Nat} (hq : q ≤ b - 1) (ho : o < 16) (hsp : 0x80 ≤ (u.ctrl (q + o)).toNat)
    (hsl : u.findInsertSlot (strFoldHash (t.key i)) = some (u.fixup ((q + o) &&& (b - 1))))
    (h8 : reg st.data .r8 = BitVec.ofNat 64 ((q + o) &&& (b - 1))) (hpc : st.pc = Host.addrOf (k' + 125))
    (cont : ∀ st1 s, Got S N R W ctrl t mp m0 nb b G i s u mu st1.data → st1.pc = Host.addrOf (k' + 133) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) :
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st := by
  obtain ⟨x, hx, hx0⟩ := hn.pow.four
  have hble := hn.le
  have hum := h.fill.mask_eq
  have hs : (q + o) &&& (b - 1) ≤ b - 1 := Nat.and_le_right
  have hsb : st.data.dmem.get? (nb + BitVec.ofNat 64 (24 * b + ((q + o) &&& (b - 1)))) = some (u.ctrl ((q + o) &&& (b - 1))) :=
    h.mid.mem.ctrlB _ (by omega)
  refine goRead hp he.fn.stack hS h.mid.base.frm rfl (Rs := [(nb + BitVec.ofNat 64 (24 * b + ((q + o) &&& (b - 1))), 1)])
    (h.mid.newRd hn (by decide) (by omega)) rfl w125 hpc (by decide +kernel) trivial trivial (fun _ h ↦ nomatch h)
    ⟨al0 rfl (add64.trans ?_), trivial⟩ trivial (by decide +kernel) (by decide +kernel) fun lf hlf st1 hh hf1 hoff ↦ ?_
  · show reg st.data .rsi + reg st.data .r8 = _
    rw [h.fix.rsi, h8, addr_add]
  have htest := slot_test (env := envR m0 st.data [(nb + BitVec.ofNat 64 (24 * b + ((q + o) &&& (b - 1))), 1)]
    (Host.addrOf (k' + 0)).toBitVec) rfl hsb
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- A small table: the first byte that is not full.
    obtain ⟨hm, hc, hpc1⟩ := hh
    have hfl : u.Full ((q + o) &&& u.mask) := by
      rw [hum]
      exact of_decide_eq_true (htest.symm.trans hc.1)
    have hsm := small_of (t := bare u) (bare_shape h.fill.rep.shape) (show q ≤ u.mask by omega) ho hsp hfl
    have hsm' : u.mask + 1 < 16 := hsm
    have h1 := h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel)
    have hal : (nb + BitVec.ofNat 64 (24 * b + 0)).toNat % 16 = 0 := by
      have := hn.align
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine goRead hp he.fn.stack hS h1.mid.base.frm rfl (Rs := [(nb + BitVec.ofNat 64 (24 * b + 0), 16)])
      (h1.mid.newRd hn (by decide) (by omega)) rfl w159 hpc1 (by decide +kernel) trivial trivial (fun _ h ↦ nomatch h)
      ⟨al0 rfl h1.fix.rsi, trivial⟩ ⟨al16_ok (r := 1) rfl hal, trivial⟩ (by decide +kernel) (by decide +kernel)
      fun lf hlf st2 hh hf2 hoff2 ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm2, -, hpc2⟩ := hh
    have hg0 := msk_specials (h1.mid.grp (by omega) (q := 0) (Nat.zero_le _) (ret := (Host.addrOf (k' + 0)).toBitVec))
    obtain ⟨e, hem, hef⟩ := h.fill.rep.exists_not_full
    have hne0 : ((msk 1).eval (envN k' nb m0 b 0 st1)).toNat ≠ 0 := fun h0 ↦ by
      have := hg0.none h0 e (by omega)
      simp only [Nat.zero_add] at this
      exact hef this
    obtain ⟨c, hc', hc16, hcs, hlow⟩ := hg0.first hne0
    have hfix : u.fixup ((q + o) &&& (b - 1)) = c := by
      unfold RawTable.fixup
      rw [ite_eq_left (hum ▸ hfl), firstSpecial_eq hc16 hcs hlow]
      rfl
    rw [hfix] at hsl
    refine cont st2 c (got_of he hn h1 ((hm.regs .r15 _ rfl).trans h15) ((hm.regs .rcx _ rfl).trans hcx) hsl hf2 hoff2 hm2
      (fun _ ↦ rfl) (by decide +kernel) (x := .un .ctz .W32 (msk 1)) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) hpc2
    exact eq_ofNat hc'
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := hh
    have hfl : ¬ u.Full ((q + o) &&& (b - 1)) := of_decide_eq_false (htest.symm.trans hc.1)
    have hfix : u.fixup ((q + o) &&& (b - 1)) = (q + o) &&& (b - 1) := by
      unfold RawTable.fixup
      rw [ite_eq_right hfl]
    rw [hfix] at hsl
    exact cont st1 _ (got_of he hn h h15 hcx hsl hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel) (x := .reg .r8) h8 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) hpc1

/-- The slot in the group at `q`, as the code computes it. -/
theorem slot_val (hb : b ≤ 2 ^ 40) {env : Env} {q o : Nat} {y : Sym} (hq : q ≤ b - 1) (ho : o < 16)
    (hdx : env.regs .rdx = BitVec.ofNat 64 q) (hax : env.regs .rax = BitVec.ofNat 64 (b - 1))
    (hy : (UnOp.apply .ctz .W32 (y.eval env)).toNat = o) :
    (Sym.bin .and .W64 (.bin .add .W64 (.reg .rdx) (.un .ctz .W32 y)) (.reg .rax)).eval env = BitVec.ofNat 64 ((q + o) &&& (b - 1)) := by
  rw [and_eval]
  show BinOp.apply .add .W64 (env.regs .rdx) (UnOp.apply .ctz .W32 (y.eval env)) &&& env.regs .rax = _
  rw [add64, hdx, hax, eq_ofNat hy, ← BitVec.ofNat_add, and_ofNat (by omega) (by omega)]

/-- **The probe's next groups**, as `slotFrom` goes on. -/
theorem at152 (hp : NativeRustcX64.Placed code k') (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) {s0 : Nat} (hsl : u.findInsertSlot (strFoldHash (t.key i)) = some (u.fixup s0))
    (cont : ∀ st1 s, Got S N R W ctrl t mp m0 nb b G i s u mu st1.data → st1.pc = Host.addrOf (k' + 133) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) : ∀ (f : Nat) {q r : Nat} {st : MachineState},
    Cur S N R W ctrl t mp m0 nb b G i u mu st.data → reg st.data .r15 = BitVec.ofNat 64 t.mask →
    reg st.data .rcx = BitVec.ofNat 64 (strFoldHash (t.key i)) → u.slotFrom f q r = some s0 → q ≤ b - 1 → r + 16 * f ≤ 2 ^ 50 →
    reg st.data .rdx = BitVec.ofNat 64 q → reg st.data .rbx = BitVec.ofNat 64 r → st.pc = Host.addrOf (k' + 152) →
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st
  | 0, _, _, _, _, _, _, hs, _, _, _, _, _ => nomatch hs
  | f + 1, q, r, st, h, h15, hcx, hs, hq, hr, hdx, hbx, hpc => by
    have hble := hn.le
    have hum := h.fill.mask_eq
    obtain ⟨x, hx, hx0⟩ := hn.pow.four
    refine goRead hp he.fn.stack hS h.mid.base.frm rfl (Rs := [(nb + BitVec.ofNat 64 (24 * b + q), 16)])
      (h.mid.newRd hn (by decide) (by omega)) rfl w152 hpc (by decide +kernel) trivial trivial (fun _ h ↦ nomatch h)
      ⟨al0 rfl (add64.trans ?_), trivial⟩ trivial (by decide +kernel) (by decide +kernel) fun lf hlf st1 hh hf1 hoff ↦ ?_
    · show reg st.data .rsi + reg st.data .rdx = _
      rw [h.fix.rsi, hdx, addr_add]
    have hg := h.mid.grp (by omega) hq (ret := (Host.addrOf (k' + 0)).toBitVec)
    have hsm := msk_specials hg
    have hz := mask_zero hg
    rcases List.mem_cons.mp hlf with rfl | hlf
    · obtain ⟨hm, hc, hpc1⟩ := hh
      obtain ⟨o, ho, ho16, hos, hlow⟩ := hsm.first (of_decide_eq_false (hz.symm.trans (not_true hc.1)))
      rw [slotFrom_hit ho16 hos hlow, hum] at hs
      obtain rfl := Option.some.inj hs
      exact at125 hp he hS hn (h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel)) ((hm.regs .r15 _ rfl).trans h15)
        ((hm.regs .rcx _ rfl).trans hcx) hq ho16 hos hsl ((hm.regs .r8 _ (by decide +kernel)).trans
          (slot_val hble hq ho16 hdx h.fix.rax ho)) hpc1 cont
    · rw [List.mem_singleton] at hlf
      subst hlf
      obtain ⟨hm, hc, hpc1⟩ := hh
      have hno := hsm.none (of_decide_eq_true (hz.symm.trans (not_false hc.1)))
      rw [slotFrom_next hno, hum] at hs
      refine at152 hp he hS hn hsl cont f (h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel)) ((hm.regs .r15 _ rfl).trans h15)
        ((hm.regs .rcx _ rfl).trans hcx) hs Nat.and_le_right (by omega) ?_ ?_ hpc1
      · refine (hm.regs .rdx _ rfl).trans ?_
        rw [and_eval]
        show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rbx)) (reg st.data .rdx) &&&
          reg st.data .rax = _
        rw [add64, add64, hbx, hdx, h.fix.rax, ← BitVec.ofNat_add, ← BitVec.ofNat_add, and_ofNat (by omega) (by omega),
          show 16 + r + q = q + r + 16 by omega]
      · refine (hm.regs .rbx _ rfl).trans (add64.trans ?_)
        show BitVec.ofNat 64 16 + reg st.data .rbx = _
        rw [hbx, ← BitVec.ofNat_add, Nat.add_comm]

/-- **The probe**, from the hash. -/
theorem at117 (hp : NativeRustcX64.Placed code k') (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) (h : Cur S N R W ctrl t mp m0 nb b G i u mu st.data) (hh1 : Hashed t b i st.data)
    (hpc : st.pc = Host.addrOf (k' + 117))
    (cont : ∀ st1 s, Got S N R W ctrl t mp m0 nb b G i s u mu st1.data → st1.pc = Host.addrOf (k' + 133) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) :
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st := by
  have hble := hn.le
  have hum := h.fill.mask_eq
  obtain ⟨x, hx, hx0⟩ := hn.pow.four
  obtain ⟨h15, hcx, hdx⟩ := hh1
  obtain ⟨s, hsl⟩ := h.fill.rep.findInsertSlot_isSome (strFoldHash (t.key i))
  obtain ⟨s0, hs, rfl⟩ := Option.map_eq_some_iff.mp hsl
  rw [hum] at hs
  have hq : strFoldHash (t.key i) &&& (b - 1) ≤ b - 1 := Nat.and_le_right
  generalize strFoldHash (t.key i) &&& (b - 1) = q at hs hq hdx
  refine goRead hp he.fn.stack hS h.mid.base.frm rfl (Rs := [(nb + BitVec.ofNat 64 (24 * b + q), 16)])
    (h.mid.newRd hn (by decide) (by omega)) rfl w117 hpc (by decide +kernel) trivial trivial (fun _ h ↦ nomatch h)
    ⟨al0 rfl (add64.trans ?_), trivial⟩ trivial (by decide +kernel) (by decide +kernel) fun lf hlf st1 hh hf1 hoff ↦ ?_
  · show reg st.data .rsi + reg st.data .rdx = _
    rw [h.fix.rsi, hdx, addr_add]
  have hg := h.mid.grp (by omega) hq (ret := (Host.addrOf (k' + 0)).toBitVec)
  have hsm := msk_specials hg
  have hz := mask_zero hg
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := hh
    have hno := hsm.none (of_decide_eq_true (hz.symm.trans hc.1))
    rw [slotFrom_next hno, hum] at hs
    refine at152 hp he hS hn hsl cont (b - 1) (h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel))
      ((hm.regs .r15 _ rfl).trans h15) ((hm.regs .rcx _ rfl).trans hcx) hs Nat.and_le_right (by omega) ?_ (hm.regs .rbx _ rfl) hpc1
    refine (hm.regs .rdx _ rfl).trans ?_
    rw [and_eval]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rdx) &&& reg st.data .rax = _
    rw [add64, hdx, h.fix.rax, ← BitVec.ofNat_add, and_ofNat (by omega) (by omega), show 16 + q = q + 0 + 16 by omega]
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := hh
    obtain ⟨o, ho, ho16, hos, hlow⟩ := hsm.first (of_decide_eq_false (hz.symm.trans hc.1))
    rw [slotFrom_hit ho16 hos hlow, hum] at hs
    obtain rfl := Option.some.inj hs
    exact at125 hp he hS hn (h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel)) ((hm.regs .r15 _ rfl).trans h15)
      ((hm.regs .rcx _ rfl).trans hcx) hq ho16 hos hsl ((hm.regs .r8 _ (by decide +kernel)).trans
        (slot_val hble hq ho16 hdx h.fix.rax ho)) hpc1 cont

end

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
