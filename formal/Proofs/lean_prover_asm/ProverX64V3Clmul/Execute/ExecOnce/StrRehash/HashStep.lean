module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.State
-- The walks' states, whose registers and writes the proofs read.
import all ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Walks
import ProverAsm.Heavy

/-!
# The names' `reserve_rehash`: the hash of the bucket's name

From `70` to `117`: RCX is `Fold`'s hash of the name, RDX its bucket (`Hashed`). `at88` takes two bytes a turn, `at104` the last one.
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

@[expose] public section

/-- **The state with the hash.** -/
def Hashed (t : Tab) (b i : Nat) (m : MachineData) : Prop :=
  reg m .r15 = BitVec.ofNat 64 t.mask ∧ reg m .rcx = BitVec.ofNat 64 (strFoldHash (t.key i)) ∧
    reg m .rdx = BitVec.ofNat 64 (strFoldHash (t.key i) &&& (b - 1))

/-- **The name `s` at `p`**, its bytes among `N`. -/
structure Name (N : BitVec 64 → Prop) (d : DataMem) (p : BitVec 64) (s : String) : Prop where
  bytes : BytesAt d p s.toUTF8.toList
  noWrap : NoWrap p s.utf8ByteSize
  names : ∀ j < s.utf8ByteSize, N (p + BitVec.ofNat 64 j)

end

public section

/-- The length's parity, as `testb $1` checks it. -/
theorem odd_eval [Kraken.Labels] {env : Env} {x : Sym} :
    (SBool.cmp .eq .W8 (.bin .and .W8 x (.lit 1)) (.lit 0)).eval env = decide ((x.eval env).toNat % 2 = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (x.eval env) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
  simp only [BinOp.apply, CmpOp.apply, low, ext]
  generalize x.eval env = y
  by_cases h : y.toNat % 2 = 0
  · rw [decide_eq_true h]
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
    omega
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits] at this
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod] at this
    omega

section
variable [Kraken.Labels] {S : Nat} {N R W : BitVec 64 → Prop} {ctrl nb p : BitVec 64} {t u : Tab} {mp mu : String → Option Nat}
  {m0 m : MachineData} {ex : List (Nat × BitVec 64)} {b G i : Nat} {s : String}

/-- A byte of a name, in a state of the body. -/
theorem Base.byte (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (h : Base S R W ctrl t m0 ex m) (hs : Name N m0.dmem p s)
    {j : Nat} (hj : j < s.utf8ByteSize) : ∃ c, s.toUTF8.toList[j]? = some c ∧ m.dmem.get? (p + BitVec.ofNat 64 j) = some c := by
  have hj' : j < s.toUTF8.toList.length := by rwa [name_len]
  exact ⟨_, List.getElem?_eq_getElem hj', (h.at he (.inl (he.names _ (hs.names j hj)))).trans (hs.bytes j hj')⟩

/-- **The bucket's name.** -/
theorem Cur.name (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (h : Cur S N R W ctrl t mp m0 nb b G i u mu m) :
    ∃ p, WordAt m.dmem (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i))) 8 p.toNat ∧
      WordAt m.dmem (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)) + BitVec.ofNat 64 8) 8 (t.key i).utf8ByteSize ∧
      Name N m0.dmem p (t.key i) := by
  have hi := h.hi
  obtain ⟨⟨⟨p, h1, h2, h3, h4⟩, -⟩, p', h6, h7⟩ := (h.mid.base.old he (pre_ne he h.hi h.hf)).elems i (by omega) h.hf
  obtain rfl : p = p' := BitVec.eq_of_toNat_eq (h1.2.symm.trans h6.2)
  exact ⟨p, h1, h2, fun j hj ↦ (h.mid.base.at he (.inl (he.names _ (h7 j (by rwa [name_len] at hj))))).symm.trans (h3 j hj), h4, h7⟩

/-- The hash and its bucket, as the walks leave them. -/
theorem hashed_of {env : Env} {x : Sym} (hb : b ≤ 2 ^ 40) (hk : env.regs .r10 = foldK) (ha : env.regs .rax = BitVec.ofNat 64 (b - 1))
    (hx : (x.eval env).toNat = part (t.key i) (t.key i).utf8ByteSize) (h15 : reg m .r15 = BitVec.ofNat 64 t.mask)
    (hc : reg m .rcx = (endS x).eval env) (hd : reg m .rdx = (Sym.bin .and .W64 (.reg .rax) (endS x)).eval env) : Hashed t b i m := by
  have h1 : (endS x).eval env = BitVec.ofNat 64 (strFoldHash (t.key i)) := eq_ofNat (end_eval hk hx)
  refine ⟨h15, hc.trans h1, hd.trans ?_⟩
  rw [and_eval, h1]
  show env.regs .rax &&& _ = _
  rw [ha, BitVec.and_comm, and_ofNat (strFoldHash_lt _) (by omega)]

end

section
variable [Host] {rt : Runtime} {S j k' : Nat} {tb : BitVec 64} {N R W : BitVec 64 → Prop} {ctrl nb p : BitVec 64} {t u : Tab}
  {mp mu : String → Option Nat} {m0 : MachineData} {b G i : Nat} {stop : MachineState → Prop} {st : MachineState}

/-- **The last byte of an odd length.** -/
theorem at104 (hp : NativeRustcX64.Placed code k') (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) (h : Cur S N R W ctrl t mp m0 nb b G i u mu st.data) (h15 : reg st.data .r15 = BitVec.ofNat 64 t.mask)
    (hs : Name N m0.dmem p (t.key i)) {c : Nat} (hc : c + 1 = (t.key i).utf8ByteSize) (h8 : reg st.data .r8 = p + BitVec.ofNat 64 c)
    (hdx : (reg st.data .rdx).toNat = part (t.key i) c) (hpc : st.pc = Host.addrOf (k' + 104))
    (cont : ∀ st1, Cur S N R W ctrl t mp m0 nb b G i u mu st1.data → Hashed t b i st1.data → st1.pc = Host.addrOf (k' + 117) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) :
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st := by
  refine goRead hp he.fn.stack hS h.mid.base.frm rfl (Rs := [(p + BitVec.ofNat 64 c, 1)])
    (h.mid.base.nameRng he hs.names hs.noWrap (by decide) (by omega)) rfl w104 hpc (by decide +kernel) trivial trivial
    (fun _ h ↦ nomatch h) ⟨al0 rfl h8, trivial⟩ trivial (by decide +kernel) (by decide +kernel) fun lf hlf st1 hh hf1 hoff ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  obtain ⟨y, hy1, hy2⟩ := h.mid.base.byte he hs (j := c) (by omega)
  have hx := one_eval (env := envR m0 st.data [(p + BitVec.ofNat 64 c, 1)] (Host.addrOf (k' + 0)).toBitVec) h.fix.r10 rfl
    (by rw [show p + BitVec.ofNat 64 c + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 c from BitVec.add_zero _]; exact hy2) hy1 hdx
  rw [hc] at hx
  exact cont st1 (h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel))
    (hashed_of hn.le h.fix.r10 h.fix.rax hx ((hm.regs .r15 _ rfl).trans h15) (hm.regs .rcx _ (by decide +kernel))
      (hm.regs .rdx _ (by decide +kernel))) hpc1

/-- **Two bytes a turn**, `c` bytes done, `r + 1` turns left. -/
theorem at88 (hp : NativeRustcX64.Placed code k') (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) (hs : Name N m0.dmem p (t.key i))
    (cont : ∀ st1, Cur S N R W ctrl t mp m0 nb b G i u mu st1.data → Hashed t b i st1.data → st1.pc = Host.addrOf (k' + 117) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) : ∀ (f r : Nat) {c : Nat} {st : MachineState}, r < f →
    Cur S N R W ctrl t mp m0 nb b G i u mu st.data → c + 2 * (r + 1) = (t.key i).utf8ByteSize / 2 * 2 →
    reg st.data .r15 = BitVec.ofNat 64 (2 * (r + 1)) → reg st.data .rbx = BitVec.ofNat 64 (t.key i).utf8ByteSize →
    reg st.data .r8 = p + BitVec.ofNat 64 c → (reg st.data .rdx).toNat = part (t.key i) c → st.pc = Host.addrOf (k' + 88) →
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st
  | 0, _, _, _, hf, _, _, _, _, _, _, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, r, c, st, hf, h, hc, h15, hbx, h8, hdx, hpc => by
    have hlen : (t.key i).utf8ByteSize ≤ 2 ^ 64 := by have := hs.noWrap; unfold NoWrap at this; omega
    refine goRead hp he.fn.stack hS h.mid.base.frm rfl (Rs := [(p + BitVec.ofNat 64 c, 2)])
      (h.mid.base.nameRng he hs.names hs.noWrap (by decide) (by omega)) rfl w88 hpc (by decide +kernel) trivial trivial
      (fun _ h ↦ nomatch h) ⟨al0 rfl h8, trivial⟩ trivial (by decide +kernel) (by decide +kernel) fun lf hlf st1 hh hf1 hoff ↦ ?_
    obtain ⟨y, hy1, hy2⟩ := h.mid.base.byte he hs (j := c) (by omega)
    obtain ⟨z, hz1, hz2⟩ := h.mid.base.byte he hs (j := c + 1) (by omega)
    have hx := pair_eval (env := envR m0 st.data [(p + BitVec.ofNat 64 c, 2)] (Host.addrOf (k' + 0)).toBitVec) h.fix.r10 rfl
      (by rw [show p + BitVec.ofNat 64 c + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 c from BitVec.add_zero _]; exact hy2)
      (by rw [addr_add]; exact hz2) hy1 hz1 hdx
    have hld : (Sym.load 0 24 8).eval (envR m0 st.data [(p + BitVec.ofNat 64 c, 2)] (Host.addrOf (k' + 0)).toBitVec) =
        BitVec.ofNat 64 t.mask := h.mid.base.frm.fm.load (List.mem_append_left _ (by simp [exD]))
    have e8 : ∀ {S1 : SState}, Match (envR m0 st.data [(p + BitVec.ofNat 64 c, 2)] (Host.addrOf (k' + 0)).toBitVec) S1 st1.data →
        S1.reg .r8 = some (.bin .add .W64 (.lit 2) (.reg .r8)) → reg st1.data .r8 = p + BitVec.ofNat 64 (c + 2) := fun hm e ↦ by
      refine (hm.regs _ _ e).trans (add64.trans ?_)
      show BitVec.ofNat 64 2 + reg st.data .r8 = _
      rw [h8, BitVec.add_comm, addr_add]
    have e15 : (Sym.bin .add .W64 (.lit 18446744073709551614) (.reg .r15)).eval (envR m0 st.data [(p + BitVec.ofNat 64 c, 2)]
        (Host.addrOf (k' + 0)).toBitVec) = BitVec.ofNat 64 (2 * r) := by
      refine add64.trans ?_
      show BitVec.ofNat 64 18446744073709551614 + reg st.data .r15 = _
      rw [h15]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hz : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551614) (.reg .r15)) (.lit 0)).eval (envR m0 st.data
        [(p + BitVec.ofNat 64 c, 2)] (Host.addrOf (k' + 0)).toBitVec) = decide (r = 0) := by
      rw [eq64, e15, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ by rw [h1]; rfl⟩
      have := congrArg BitVec.toNat h1
      rw [toNat_lt64 (by omega)] at this
      have h0 : (BitVec.ofNat 64 0).toNat = 0 := rfl
      have : 2 * r = 0 := this.trans h0
      omega
    have hodd : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rbx) (.lit 1)) (.lit 0)).eval (envR m0 st.data
        [(p + BitVec.ofNat 64 c, 2)] (Host.addrOf (k' + 0)).toBitVec) = decide ((t.key i).utf8ByteSize % 2 = 0) := by
      rw [odd_eval, show ((Sym.reg .rbx).eval (envR m0 st.data [(p + BitVec.ofNat 64 c, 2)] (Host.addrOf (k' + 0)).toBitVec)).toNat =
        (t.key i).utf8ByteSize % 2 ^ 64 from (congrArg BitVec.toNat hbx).trans (BitVec.toNat_ofNat _ _),
        Nat.mod_mod_of_dvd _ (show 2 ∣ 2 ^ 64 from ⟨2 ^ 63, rfl⟩)]
    rcases List.mem_cons.mp hlf with rfl | hlf
    · obtain ⟨hm, hc1, hpc1⟩ := hh
      have hr : r ≠ 0 := of_decide_eq_false (hz.symm.trans (not_true hc1.1))
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
      exact at88 hp he hS hn hs cont f r (c := c + 2) (by omega) (h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel))
        (by omega) ((hm.regs .r15 _ rfl).trans e15) ((hm.regs .rbx _ rfl).trans hbx) (e8 hm rfl)
        ((congrArg BitVec.toNat (hm.regs .rdx (fS in2S) (by decide +kernel))).trans hx) hpc1
    rcases List.mem_cons.mp hlf with rfl | hlf
    · obtain ⟨hm, hc1, hpc1⟩ := hh
      have hr : r = 0 := of_decide_eq_true (hz.symm.trans (not_false hc1.2.1))
      have he2 : (t.key i).utf8ByteSize % 2 = 0 := of_decide_eq_true (hodd.symm.trans hc1.1)
      rw [show c + 2 = (t.key i).utf8ByteSize by omega] at hx
      exact cont st1 (h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel))
        (hashed_of hn.le h.fix.r10 h.fix.rax hx ((hm.regs .r15 _ rfl).trans hld) (hm.regs .rcx _ (by decide +kernel))
          (hm.regs .rdx _ (by decide +kernel))) hpc1
    · rw [List.mem_singleton] at hlf
      subst hlf
      obtain ⟨hm, hc1, hpc1⟩ := hh
      have hr : r = 0 := of_decide_eq_true (hz.symm.trans (not_false hc1.2.1))
      have he2 : (t.key i).utf8ByteSize % 2 ≠ 0 := of_decide_eq_false (hodd.symm.trans hc1.1)
      exact at104 hp he hS hn (h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel)) ((hm.regs .r15 _ rfl).trans hld) hs
        (c := c + 2) (by omega) (e8 hm rfl) ((congrArg BitVec.toNat (hm.regs .rdx (fS in2S) (by decide +kernel))).trans hx) hpc1 cont

/-- **The bucket's name is hashed.** -/
theorem at70 (hp : NativeRustcX64.Placed code k') (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) (h : Cur S N R W ctrl t mp m0 nb b G i u mu st.data)
    (hcx : reg st.data .rcx = -BitVec.ofNat 64 (3 * i)) (h15 : reg st.data .r15 = BitVec.ofNat 64 t.mask)
    (hpc : st.pc = Host.addrOf (k' + 70))
    (cont : ∀ st1, Cur S N R W ctrl t mp m0 nb b G i u mu st1.data → Hashed t b i st1.data → st1.pc = Host.addrOf (k' + 117) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) :
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st := by
  have hi := h.hi
  have h0 := pre_ne he hi h.hf
  have hw := h.mid.base.oldRng (nb := nb) (b := b) he h0 (o := 24 * (t.mask + 1 - 1 - i)) (k := 24) (by decide) (by omega)
  obtain ⟨p, w0, w8, hs⟩ := h.name he
  refine goRead hp he.fn.stack hS h.mid.base.frm rfl (Rs := [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)])
    (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hw) rfl w70 hpc (by decide +kernel) trivial trivial
    (fun _ h ↦ nomatch h) ⟨?_, trivial⟩ trivial (by decide +kernel) (by decide +kernel) fun lf hlf st1 hh hf1 hoff ↦ ?_
  · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 24) (Env.base_eq (n := 24) rfl).symm)
    rw [idx_eval h.fix.rdi hcx]
    conv => lhs; rw [ctrl_eq (ctrl := ctrl) (t := t)]
    rw [add_sub_ofNat (by omega), show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, addr_add]
    congr 2
    omega
  have hlt := ProverAsm.Runtime.Topo.HashSet.Rehash.word_lt w8
  have l0 : (Sym.load 1 0 8).eval (envR m0 st.data [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)]
      (Host.addrOf (k' + 0)).toBitVec) = p := (load_word (by rw [Env.base_eq (n := 24) rfl]; exact BitVec.add_zero _) w0).trans (ofNat_self _)
  have l8 : (Sym.load 1 8 8).eval (envR m0 st.data [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)]
      (Host.addrOf (k' + 0)).toBitVec) = BitVec.ofNat 64 (t.key i).utf8ByteSize := load_word (by rw [Env.base_eq (n := 24) rfl]) w8
  have n8 : ((Sym.load 1 8 8).eval (envR m0 st.data [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)]
      (Host.addrOf (k' + 0)).toBitVec)).toNat = (t.key i).utf8ByteSize := by rw [l8, toNat_lt64 hlt]
  have p0 : p = p + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- An empty name.
    obtain ⟨hm, hc, hpc1⟩ := hh
    have hl0 : (t.key i).utf8ByteSize = 0 := by rw [← n8, zero64 hc.1]; rfl
    exact cont st1 (h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel)) (by
      have hv : ((fS (.lit 255)).eval (envR m0 st.data [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)]
          (Host.addrOf (k' + 0)).toBitVec)) = BitVec.ofNat 64 (strFoldHash (t.key i)) := by
        refine eq_ofNat ((fS_eval (h := 0) (y := 255) h.fix.r10 rfl).trans ?_)
        have hnil : (t.key i).toUTF8.toList = [] := List.length_eq_zero_iff.mp ((name_len _).trans hl0)
        unfold strFoldHash
        rw [hnil]
        rfl
      refine ⟨(hm.regs .r15 _ rfl).trans h15, (hm.regs .rcx _ (by decide +kernel)).trans hv,
        (hm.regs .rdx (.bin .and .W64 (.reg .rax) (fS (.lit 255))) (by decide +kernel)).trans ?_⟩
      have := hn.le
      rw [and_eval, hv]
      show reg st.data .rax &&& _ = _
      rw [h.fix.rax, BitVec.and_comm, and_ofNat (strFoldHash_lt _) (by omega)]) hpc1
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := hh
    have hl0 : (t.key i).utf8ByteSize ≠ 0 := fun h0 ↦ ne64 hc.2.1 (BitVec.eq_of_toNat_eq (n8.trans h0))
    have hl1 : (t.key i).utf8ByteSize ≠ 1 := fun h1 ↦ of_decide_eq_false (eq64.symm.trans (not_true hc.1)) (by rw [l8, h1]; rfl)
    have hdx : (reg st1.data .rdx).toNat = part (t.key i) 0 := (congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans rfl
    refine at88 hp he hS hn hs cont ((t.key i).utf8ByteSize / 2) ((t.key i).utf8ByteSize / 2 - 1) (c := 0) (by omega)
      (h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel)) (by omega) ?_ ((hm.regs .rbx _ rfl).trans l8)
      ((hm.regs .r8 _ rfl).trans (l0.trans p0)) hdx hpc1
    refine eq_ofNat ((congrArg BitVec.toNat (hm.regs .r15 _ rfl)).trans ?_)
    rw [and_eval]
    refine (ProverAsm.Runtime.Topo.HashSet.and_high (c := 1) (by decide) _).trans ?_
    rw [n8]
    omega
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := hh
    have hl1 : (t.key i).utf8ByteSize = 1 := by
      rw [← n8, of_decide_eq_true (eq64.symm.trans (not_false hc.1))]
      rfl
    exact at104 hp he hS hn (h.walk he hn hf1 hoff hm (fun _ ↦ rfl) (by decide +kernel)) ((hm.regs .r15 _ rfl).trans h15) hs
      (c := 0) (by omega) ((hm.regs .r8 _ rfl).trans (l0.trans p0)) ((congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans rfl) hpc1 cont

end

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
