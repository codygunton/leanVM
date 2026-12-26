module

public import ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Probe
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseBits
import all Kraken.X64.Semantics
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Walks

/-!
# The insert into the set: its end

`e2546_run`: the slot that the probe found is a bucket that is not full; in a small table it may name a full one, and
the first `EMPTY` byte is taken. `e2551_run`: the key's string goes into the bucket: the control byte, its mirror, the
string's three words, the room left and the count. `insert_run`: from the key, at `2465`, to `2572`; a string that is
already there gives the key's block back.
-/

namespace ProverAsm.Runtime.Topo.PerfCores.Siblings

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open ProverAsm.Runtime.Topo.HashSet.Rehash (TabMem tabBlk oldAt ctrl_eq add_sub_ofNat al0 ofNat_self pred_ofNat
  slot0_ok byte_trunc in_part apart_in)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
  (P : Pm) (K : Ky)

/-- **An empty bucket for the key**, at `2551`: AL is its control byte. -/
structure Em (ctrl : BitVec 64) (t : SetTab) (m : MachineData) : Prop where
  hs : ∃ σ i, Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P) ((192, BitVec.ofNat 64 i) :: px P K) m ∧ i ≤ t.mask ∧ ¬ t.Full i
  kr : Kr ctrl P K m
  rdx : reg m .rdx = BitVec.ofNat 64 t.mask
  rax : reg m .rax = 255#64

/-- **After the insert**, at `2572`: the file's string is left. -/
structure Dn (m : MachineData) : Prop where
  hs : ∃ σ ctrl t, Hs rt S σ0 tb R m0 8 σ ctrl t (K.Lf P) (rex P K) m
  r15 : reg m .r15 = K.c
  rbx : reg m .rbx = P.q
  r14 : reg m .r14 = P.q + BitVec.ofNat 64 (8 * K.i)

end

/-- A byte, as `movzbl` loads it. -/
def bySym : Sym := .un (.zext .W8) .W32 (.load 1 0 1)

end

public section

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env} {a : BitVec 64} {c : UInt8}

/-- The loaded byte. -/
theorem bySym_eval (hb : env.regions[1]? = some (a, 1)) (hc : env.mem0.get? a = some c) :
    bySym.eval env = BitVec.ofNat 64 c.toNat := by
  have hlt := c.toNat_lt
  have hx : (BitVec.ofNat 64 c.toNat).toNat = c.toNat := nlit (Nat.lt_trans hlt (by decide))
  have hl : env.load 1 0 1 = BitVec.ofNat 64 c.toNat := by
    have hw : WordAt env.mem0 a 1 (BitVec.ofNat 64 c.toNat).toNat :=
      wordAt_of_bytes (by rw [hx]; exact hlt) fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _, hc, byteOf, hx, Nat.mul_zero, Nat.pow_zero,
          Nat.div_one, UInt8.ofNat_toNat]
    rw [hx] at hw
    exact load_word (by rw [Env.base_eq hb]; exact BitVec.add_zero _) hw
  have key : ∀ x : BitVec 8, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 x.toNat) = BitVec.ofNat 64 x.toNat := by
    decide +kernel
  show UnOp.apply (.zext .W8) .W32 (env.load 1 0 1) = _
  rw [hl]
  exact key c.toBitVec

/-- `testb` and `jns` on it. -/
theorem bySym_test (hb : env.regions[1]? = some (a, 1)) (hc : env.mem0.get? a = some c) :
    (SBool.not (.msb .W8 (.bin .and .W8 bySym bySym))).eval env = decide (c.toNat < 0x80) := by
  have key : ∀ x : BitVec 8, (!(low .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 x.toNat)
      (BitVec.ofNat 64 x.toNat))).msb) = decide (x.toNat < 0x80) := by decide +kernel
  show (!(low .W8 (BinOp.apply .and .W8 (bySym.eval env) (bySym.eval env))).msb) = _
  rw [bySym_eval hb hc]
  exact key c.toBitVec

end

/-- The strings' blocks, by the strings. -/
theorem strB_strs (t : SetTab) : strB t t.fullList = (setStrs t).flatMap fun s ↦ bufBlk s.ptr s.cap := by
  rw [setStrs, List.flatMap_map]
  rfl

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData}
  {P : Pm} {K : Ky} {ctrl : BitVec 64} {t : SetTab} {st : MachineState}

/-- **The slot's bucket is not full**, from `2546`. -/
theorem e2546_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hroom : 1 ≤ t.growth)
    (h : Sl rt S σ0 tb R m0 P K ctrl t st.data) (hpc : st.pc = Host.addrOf (k + 2546)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2551) ∧
      Em rt S σ0 tb R m0 P K ctrl t st'.data) st := by
  obtain ⟨⟨σ, s, hH, hsm, hsf⟩, hk, hdx⟩ := h
  have hb : t.mask ≠ 0 := by have := mask_pos hH.ok hroom; omega
  have hlt := hH.lt hb
  have hes : s = BitVec.ofNat 64 s.toNat := (ofNat_self s).symm
  -- A control byte, as a walk's range.
  have win : ∀ {ex : List (Nat × BitVec 64)} {m : MachineData}, Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P) ex m →
      ∀ i ≤ t.mask, Win S m0 m (ctrl + BitVec.ofNat 64 i, 1) ∧
        m.dmem.get? (ctrl + BitVec.ofNat 64 i) = some (t.ctrl i) := fun {ex m} h i hi ↦ by
    have ea : ctrl + BitVec.ofNat 64 i = oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + i) := by
      rw [← addr_add, ← ctrl_eq]
    rw [ea]
    exact ⟨h.cr.blkWin he (h.mem hb) (by decide) (by omega) (by omega), (h.tab hb).1.ctrlB _ (by omega)⟩
  obtain ⟨hw1, hc1⟩ := win hH s.toNat hsm
  refine hH.step (j := 0) (ex' := (192, s) :: px P K) hp w2546 he hS [(ctrl + BitVec.ofNat 64 s.toNat, 1)] hpc
    (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hw1)
    trivial (fun _ h ↦ nomatch h) ⟨al0 rfl ?_, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h)
    (os := 192 :: osP) rfl (by decide +kernel) ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · rw [addS, add64, hH.load (x := s) (.head _), ← hes]
    exact congrArg (· + s) hk.r12
  all_goals
    have hs1 := hH.leaf he h1 8 rfl
    have hkr := hk.next (leaf_regs h1 [.rbp, .r12, .r13, .r14] (by decide +kernel))
    have hrd : reg st1.data .rdx = BitVec.ofNat 64 t.mask := (h1.hm.regs .rdx (.reg .rdx) rfl).trans hdx
  · -- A small table: the first byte that is not full.
    have hc := leaf_conds h1 [(.not (.msb .W8 (.bin .and .W8 bySym bySym)), true)] (by decide +kernel)
    have hfl : t.Full s.toNat := of_decide_eq_true ((bySym_test rfl hc1).symm.trans hc.1)
    have h16 := hsf hfl
    obtain ⟨hwin, hgrp⟩ := grp_rd hs1 he hb (Nat.zero_le _)
    have hsp := special_bits (grp_reg (hgrp (Host.addrOf (k + 0)).toBitVec))
    obtain ⟨e, hem, hee⟩ := hs1.ok.exists_empty
    have hef := not_full_of_empty hee
    have hne0 : ((movmskB 16 [Sym.load 1 0 8, .load 1 8 8]).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 0, 16)] st1.data
        (Host.addrOf (k + 0)).toBitVec)).toNat ≠ 0 := fun h0 ↦ by
      have := hsp.none h0 e (by omega)
      rw [Nat.zero_add] at this
      exact hef this
    obtain ⟨c, hc', -, hcs, hlow⟩ := hsp.first hne0
    simp only [Nat.zero_add] at hcs hlow
    obtain ⟨hcm, hcf⟩ := slot0_ok ⟨e, hem, hef⟩ hlow hcs
    have hval : (Sym.un .ctz .W32 (movmskB 16 [Sym.load 1 0 8, .load 1 8 8])).eval (cenv m0 []
        [(ctrl + BitVec.ofNat 64 0, 16)] st1.data (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 c := by
      show UnOp.apply .ctz .W32 _ = _
      rw [← ofNat_self (UnOp.apply .ctz .W32 _), hc']
    refine hs1.step (j := 0) (ex' := px P K) hp w2587 he hS [(ctrl + BitVec.ofNat 64 0, 16)] h1.pc
      (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hwin)
      trivial (fun _ h ↦ nomatch h) ⟨al0 rfl (hkr.r12.trans (BitVec.add_zero _).symm), trivial⟩
      ⟨aligned_bound (k := 4) (by decide) (by
        rw [Env.base_eq (n := 16) rfl, show ctrl + BitVec.ofNat 64 0 = ctrl from BitVec.add_zero _]
        exact (hs1.tab hb).2), trivial⟩ [(0, 192, 200)] (by decide +kernel) rfl (fun _ h ↦ .tail _ h) (os := osP) rfl
      (by decide +kernel) ⟨fun st2 h2 ↦ ?_, trivial⟩
    have hs2 := (hs1.leaf he h2 8 rfl).add (leaf_word h2 (o := 192)
      (.un .ctz .W32 (movmskB 16 [.load 1 0 8, .load 1 8 8])) (by decide +kernel) hval (by decide))
    have hkr2 := hkr.next (leaf_regs h2 [.rbp, .r12, .r13, .r14] (by decide +kernel))
    have hrd2 : reg st2.data .rdx = BitVec.ofNat 64 t.mask := (h2.hm.regs .rdx (.reg .rdx) rfl).trans hrd
    have hax : reg st2.data .rax = BitVec.ofNat 64 c :=
      (h2.hm.regs .rax (.un .ctz .W32 (movmskB 16 [.load 1 0 8, .load 1 8 8])) (by decide +kernel)).trans hval
    obtain ⟨hw2, hc2⟩ := win hs2 c hcm
    refine hs2.step (j := 0) (ex' := (192, BitVec.ofNat 64 c) :: px P K) hp w2592 he hS [(ctrl + BitVec.ofNat 64 c, 1)]
      h2.pc (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
        rw [List.mem_singleton] at hr; rw [hr]; exact hw2) trivial (fun _ h ↦ nomatch h) ⟨al0 rfl ?_, trivial⟩ trivial
      [] (by decide +kernel) rfl (fun _ h ↦ h) (os := 192 :: osP) rfl (by decide +kernel) ⟨fun st3 h3 ↦ ?_, trivial⟩
    · rw [addS, add64]
      show reg st2.data .r12 + reg st2.data .rax = _
      rw [hkr2.r12, hax]
    · refine .done _ ⟨h3.pc, ⟨σ, c, hs2.leaf he h3 8 rfl, hcm, hcf⟩,
        hkr2.next (leaf_regs h3 [.rbp, .r12, .r13, .r14] (by decide +kernel)),
        (h3.hm.regs .rdx (.reg .rdx) rfl).trans hrd2, ?_⟩
      refine (h3.hm.regs .rax bySym (by decide +kernel)).trans ((bySym_eval rfl hc2).trans ?_)
      rw [empty_of hs2.ok hcm hcf]
      rfl
  · have hc := leaf_conds h1 [(.not (.msb .W8 (.bin .and .W8 bySym bySym)), false)] (by decide +kernel)
    have hfl : ¬ t.Full s.toNat := of_decide_eq_false ((bySym_test rfl hc1).symm.trans hc.1)
    refine .done _ ⟨h1.pc, ⟨σ, s.toNat, by rw [ofNat_self]; exact hs1, hsm, hfl⟩, hkr, hrd, ?_⟩
    refine (h1.hm.regs .rax bySym (by decide +kernel)).trans ((bySym_eval rfl hc1).trans ?_)
    rw [empty_of hH.ok hsm hfl]
    rfl

/-- **The key's string goes into its bucket**, from `2551`. -/
theorem e2551_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hroom : 1 ≤ t.growth)
    (h : Em rt S σ0 tb R m0 P K ctrl t st.data) (hpc : st.pc = Host.addrOf (k + 2551)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2572) ∧ Dn rt S σ0 tb R m0 P K st'.data) st := by
  obtain ⟨⟨σ, i, hH, him, hif⟩, hk, hdx, hax⟩ := h
  have hb : t.mask ≠ 0 := by have := mask_pos hH.ok hroom; omega
  have hlt := hH.lt hb
  have hmem := (hH.tab hb).1
  have hrd := hH.cr.blkRd (hH.mem hb)
  have hnw : NoWrap (oldAt ctrl t) (25 * (t.mask + 1) + 16) := hrd.2
  have hin : ∀ o < 25 * (t.mask + 1) + 16,
      InBlks (strB t t.fullList ++ (setBlk ctrl t ++ K.L P)) (oldAt ctrl t + BitVec.ofNat 64 o) :=
    fun o ho ↦ ⟨_, hH.mem hb, inRange_at hnw ho⟩
  have hblk : ∀ o n, o + n ≤ 25 * (t.mask + 1) + 16 → ∀ p, InRange (oldAt ctrl t + BitVec.ofNat 64 o) n p →
      InBlks (strB t t.fullList ++ (setBlk ctrl t ++ K.L P)) p := fun o n ho p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_off hp
    rw [addr_add]
    exact hin _ (by omega)
  have safe : ∀ o < 25 * (t.mask + 1) + 16, ¬ scratchRet m0 S (oldAt ctrl t + BitVec.ofNat 64 o) := fun o ho hs ↦
    zone_off_stack he.pre no_blk hs (hH.cr.body.zone _ (hin o ho))
  -- The control byte.
  obtain ⟨c, hc⟩ : ∃ c, c = UInt8.ofNat (reg st.data .r13).toNat := ⟨_, rfl⟩
  have hc7 : c.toNat < 0x80 := by
    have := hk.r13
    rw [hc, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans this (by decide))]
    exact this
  have e192 : (Sym.load 0 192 8).eval (cenv m0 [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + i), 1)] [] st.data
      (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 i := hH.load (.head _)
  refine Cr.step (j := 0) (ex' := (192, BitVec.ofNat 64 i) :: px P K ++ sw ctrl t) hp w2551 he hS hH.cr
    [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + i), 1)] [] hpc (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩
    (fun r hr ↦ ?_) (List.pairwise_singleton _ _) (fun _ _ _ h ↦ nomatch h) ⟨hH.cr.fr.rsp, trivial⟩ trivial
    (fun _ h ↦ nomatch h) ⟨al0 rfl ?_, trivial⟩ trivial [(1, 0, 1)] (by decide +kernel) rfl (fun _ h ↦ h)
    (missOk_os (os := 192 :: osP) rfl (by decide +kernel)) (fun w hw p hp ↦ .inr ?_) ⟨fun st1 h1 ↦ ?_, trivial⟩
  · rw [List.append_nil, List.mem_singleton] at hr
    subst hr
    exact hH.cr.blkWin he (hH.mem hb) (by decide) (by omega) (by omega)
  · rw [addS, add64, e192]
    refine (congrArg (· + BitVec.ofNat 64 i) hk.r12).trans ?_
    rw [← addr_add, ← ctrl_eq]
  · rw [List.mem_singleton] at hw
    subst hw
    exact hblk _ _ (by omega) p hp
  have hC1 := h1.cr 8 rfl
  have same1 : ∀ o < 25 * (t.mask + 1) + 16, o ≠ 24 * (t.mask + 1) + i →
      st1.data.dmem.get? (oldAt ctrl t + BitVec.ofNat 64 o) = st.data.dmem.get? (oldAt ctrl t + BitVec.ofNat 64 o) :=
    fun o ho hne ↦ h1.off _ (safe o ho) fun j w hw _ hq ↦ by
      have hw' := List.mem_of_getElem? (show ([(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + i), 1)] :
        List Blk)[j]? = some w from hw)
      rw [List.mem_singleton] at hw'
      subst hw'
      have := (in_part hnw (by omega) (Nat.succ_pos _) ho).mp hq
      omega
  have hb1 : st1.data.dmem.get? (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + i)) = some c := by
    have h2 := h1.hm.bytesAt_write (r := 1) (o := 0) (n := 1)
      (b := oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + i)) (sz := 1) rfl (by decide)
      (v := .un .trunc .W8 (.reg .r13)) (by decide +kernel) 0 (by simp)
    rw [show ∀ x : BitVec 64, x + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 = x from fun x ↦ by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]] at h2
    refine h2.trans (congrArg some ?_)
    rw [hc, ← byte_trunc]
    rfl
  -- The registers at `2558`.
  have hkr := hk.next (leaf_regs h1 [.rbp, .r12, .r13, .r14] (by decide +kernel))
  have rsi1 : reg st1.data .rsi = BitVec.ofNat 64 i := (h1.hm.regs .rsi (.load 0 192 8) rfl).trans e192
  have hbef : beforeOf t.mask i ≤ t.mask := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have hmp : mirrorPos t.mask i = beforeOf t.mask i + 16 := rfl
  have rcx1 : reg st1.data .rcx = BitVec.ofNat 64 (beforeOf t.mask i) := by
    obtain ⟨n, hn⟩ := hH.ok.shape.pow2
    have hn64 : n ≤ 64 := by
      refine Nat.le_of_not_lt fun hc ↦ ?_
      have h2 : 2 ^ 65 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hc
      omega
    refine (h1.hm.regs .rcx (.bin .and .W64 (.bin .add .W64 (.load 0 192 8) (.lit 18446744073709551600)) (.reg .rdx))
      (by decide +kernel)).trans ?_
    refine Eq.trans ?_ (ProverX64V3Clmul.Execute.WalkMem.Spread.before_apply (i := i) (m := t.mask) (n := n) hn hn64)
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 ((Sym.load 0 192 8).eval _) _) (reg st.data .rdx) = _
    rw [e192, hdx]
    rfl
  have rax1 : reg st1.data .rax = 1#64 := by
    refine (h1.hm.regs .rax (.un (.zext .W8) .W32 (.bin .merge .W8 (.reg .rax) (.bin .and .W8 (.reg .rax) (.lit 1))))
      (by decide +kernel)).trans ?_
    show UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (reg st.data .rax) (BinOp.apply .and .W8
      (reg st.data .rax) (BitVec.ofNat 64 1))) = _
    rw [hax]
    decide +kernel
  -- The constant that counts.
  have hlab : (".LCPI584_17", 16) ∈ topoImageOwn := by simp [topoImageOwn]
  obtain ⟨-, -, -, -, hal, -, -, -, -, -, -, -, -, hvec, -⟩ := he.img
  have hal17 : (Kraken.label! ".LCPI584_17").toBitVec.toNat % 16 = 0 := hal _ (by simp [topoAligned16])
  have hv17 : WordAt st1.data.dmem ((Kraken.label! ".LCPI584_17").toBitVec + BitVec.ofNat 64 8) 8 0xffffffffffffffff :=
    he.img_word hC1.body (own_img hlab) (o := 8) (n := 8) (Nat.le_refl 16)
      (hvec (".LCPI584_17", 0, 0xffffffffffffffff) (by simp [topoVectors])).2
  have himg : ∀ o n, 0 < n → o + n ≤ 25 * (t.mask + 1) + 16 →
      Apart (oldAt ctrl t + BitVec.ofNat 64 o) n (Kraken.label! ".LCPI584_17").toBitVec 16 := fun o n hn ho ↦ by
    have hw := he.img_win hC1.body.kept (own_img hlab) (Nat.succ_pos 15)
    refine apart_of_off hn (by decide) ((Rd.sub ⟨hrd.1, hnw⟩ ho (by omega)).2) hw.2.2.1 fun j hj hq ↦ ?_
    rw [addr_add] at hq
    exact (he.img_still (own_img hlab) hq).1 (hH.cr.body.zone _ (hin _ (by omega)))
  have hwm := hC1.blkWin he (hH.mem hb) (o := 24 * (t.mask + 1) + mirrorPos t.mask i) (k := 1) (by decide) (by omega)
    (by omega)
  have hwe := hC1.blkWin he (hH.mem hb) (o := 24 * (t.mask + 1 - 1 - i)) (k := 24) (by decide) (by omega) (by omega)
  -- The mirror, the string, and the set's counts.
  refine Cr.step (j := 0) (ex' := px P K ++ [(328, ctrl), (336, BitVec.ofNat 64 t.mask)]) hp w2558 he hS hC1
    [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + mirrorPos t.mask i), 1),
      (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)] [((Kraken.label! ".LCPI584_17").toBitVec, 16)]
    h1.pc (by decide +kernel) rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ (fun r hr ↦ ?_) (List.Pairwise.cons (fun r hr ↦ ?_)
      (List.pairwise_singleton _ _)) (fun w hw r hr ↦ ?_) ⟨hC1.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h)
    ⟨?_, ?_, trivial⟩ ⟨aligned_bound (k := 4) (by decide) (by rw [Env.base_eq (n := 16) rfl]; exact hal17),
      frAl_ok he hS (by decide) rfl, trivial⟩ [(0, 344, 360), (1, 0, 1), (2, 0, 24)] (by decide +kernel) rfl
    (fun q hq ↦ ?_) (by
      show missOk (osP ++ [328, 336] ++ pu.map (·.2) ++ [fsz]) _ = true
      decide +kernel) (fun w hw p hp ↦ .inr ?_) ⟨fun st2 h2 ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hwm
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hwe
    · obtain rfl := List.mem_singleton.mp hr
      exact he.img_win hC1.body.kept (own_img hlab) (Nat.succ_pos 15)
  · rw [List.mem_singleton] at hr
    subst hr
    exact apart_in hnw (by simp only; omega) (by simp only; omega) (Nat.succ_pos _) (Nat.succ_pos _) (by omega)
  · rw [List.mem_singleton] at hr
    subst hr
    rcases List.mem_cons.mp hw with rfl | hw
    · exact himg _ _ (Nat.succ_pos _) (by omega)
    · rw [List.mem_singleton] at hw
      subst hw
      exact himg _ _ (Nat.succ_pos _) (by omega)
  · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 (-16)) (Env.base_eq (n := 1) rfl).symm)
    refine add64.trans ?_
    show reg st1.data .r12 + reg st1.data .rcx = _
    rw [hkr.r12, rcx1, show BitVec.ofInt 64 (-16) = -BitVec.ofNat 64 16 from by decide, ← BitVec.sub_eq_add_neg,
      add_sub_ofNat (by omega)]
    conv => lhs; rw [ctrl_eq (ctrl := ctrl) (t := t)]
    rw [addr_add]
    congr 2
  · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 24) (Env.base_eq (n := 24) rfl).symm)
    refine add64.trans ?_
    rw [neg24_eval]
    show reg st1.data .r12 + -BitVec.ofNat 64 (24 * (reg st1.data .rsi).toNat) = _
    rw [hkr.r12, rsi1, nlit (by omega)]
    exact bucket_end him
  · rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (.tail _ hq)
    · refine List.mem_append_right _ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      exact hq.imp id .inl
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact hblk _ _ (by omega) p hp
    · rw [List.mem_singleton] at hw
      subst hw
      exact hblk _ _ (by omega) p hp
  -- The table's block now.
  have hC2 := h2.cr 8 rfl
  have same2 : ∀ o < 25 * (t.mask + 1) + 16, o ≠ 24 * (t.mask + 1) + mirrorPos t.mask i →
      ¬ (24 * (t.mask + 1 - 1 - i) ≤ o ∧ o < 24 * (t.mask + 1 - 1 - i) + 24) →
      st2.data.dmem.get? (oldAt ctrl t + BitVec.ofNat 64 o) = st1.data.dmem.get? (oldAt ctrl t + BitVec.ofNat 64 o) :=
    fun o ho hne hne2 ↦ h2.off _ (safe o ho) fun j w hw hro hq ↦ by
      have hw' : ([(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + mirrorPos t.mask i), 1),
        (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24),
        ((Kraken.label! ".LCPI584_17").toBitVec, 16)] : List Blk)[j]? = some w := hw
      match j, hw', hro with
      | 0, hw', _ =>
        cases hw'
        have := (in_part hnw (by omega) (Nat.succ_pos _) ho).mp hq
        omega
      | 1, hw', _ =>
        cases hw'
        have := (in_part hnw (by omega) (Nat.succ_pos _) ho).mp hq
        omega
      | 2, _, hro => exact hro (show 3 ∈ [3] from List.mem_singleton_self _)
      | j + 3, hw', _ => exact nomatch hw'
  have hb2 : st2.data.dmem.get? (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + mirrorPos t.mask i)) = some c := by
    have h3 := h2.hm.bytesAt_write (r := 1) (o := 0) (n := 1)
      (b := oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + mirrorPos t.mask i)) (sz := 1) rfl (by decide)
      (v := .un .trunc .W8 (.reg .r13)) (by decide +kernel) 0 (by simp)
    rw [show ∀ x : BitVec 64, x + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 = x from fun x ↦ by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]] at h3
    refine h3.trans (congrArg some ?_)
    rw [hc, ← byte_trunc, show reg st.data .r13 = reg st1.data .r13 from
      (leaf_regs h1 [.rbp, .r12, .r13, .r14] (by decide +kernel) .r13 (by simp)).symm]
    rfl
  -- The string's words.
  have e48 : (Sym.load 0 48 8).eval (cenv m0
      [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + mirrorPos t.mask i), 1),
      (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)] [((Kraken.label! ".LCPI584_17").toBitVec, 16)]
      st1.data (Host.addrOf (k + 0)).toBitVec) = K.ks :=
    hC1.fr.load (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))))
  have s0 := leaf_wordR h2 (r := 2) (o := 0) (sz := 24) rfl (.reg .rbp) (by decide +kernel) hkr.rbp (by decide)
  have s8 := leaf_wordR h2 (r := 2) (o := 8) (sz := 24) rfl (.load 0 48 8) (by decide +kernel) e48 (by decide)
  have s16 := leaf_wordR h2 (r := 2) (o := 16) (sz := 24) rfl (.reg .rbp) (by decide +kernel) hkr.rbp (by decide)
  rw [show ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x from BitVec.add_zero] at s0
  have hput := hmem.put (i := i) (k := ⟨K.l.toNat, K.ks, K.l.toNat⟩) (c := c) hH.ok.shape rfl (by omega)
    (d' := st2.data.dmem) (fun j hj hjs ↦ by
      by_cases hjm : j = mirrorPos t.mask i
      · rw [hjm]
        exact hb2
      · obtain rfl := hjs.resolve_right hjm
        exact (same2 _ (by omega) (by omega) (by omega)).trans hb1) ⟨s0, s8, s16, Nat.le_refl _⟩
    fun o ho n1 n2 n3 ↦ (same2 o ho n3 n1).trans (same1 o ho n2)
  -- The set's counts.
  have es : ∀ {o : Nat} {x : BitVec 64}, (o, x) ∈ sw ctrl t → (Sym.load 0 o 8).eval (cenv m0
      [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + mirrorPos t.mask i), 1),
        (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)] [((Kraken.label! ".LCPI584_17").toBitVec, 16)]
      st1.data (Host.addrOf (k + 0)).toBitVec) = x := fun hx ↦
    hC1.fr.load (List.mem_append_left _ (List.mem_append_right _ hx))
  have w344 := leaf_word h2 (o := 344) (.bin .sub .W64 (.load 0 344 8) (.reg .rax))
    (x := BitVec.ofNat 64 (t.growth - 1)) (by decide +kernel) (by
      rw [sub64, es (x := BitVec.ofNat 64 t.growth) (by simp)]
      show _ - reg st1.data .rax = _
      rw [rax1]
      obtain ⟨g, hg⟩ : ∃ g, t.growth = g + 1 := ⟨t.growth - 1, by omega⟩
      rw [hg]
      exact pred_ofNat g) (by decide)
  have w352 := leaf_word h2 (o := 352) (.bin .sub .W64 (.load 0 352 8) (.load 3 8 8))
    (x := BitVec.ofNat 64 (t.items + 1)) (by decide +kernel) (by
      rw [sub64, es (x := BitVec.ofNat 64 t.items) (by simp)]
      refine (congrArg (BitVec.ofNat 64 t.items - ·) (load_word (by rw [Env.base_eq (n := 16) rfl]) hv17)).trans ?_
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega) (by decide)
  have hperm : (strB t t.fullList ++ (setBlk ctrl t ++ K.L P)).Perm
      (strB (ins t i ⟨K.l.toNat, K.ks, K.l.toNat⟩ c) (ins t i ⟨K.l.toNat, K.ks, K.l.toNat⟩ c).fullList ++
        (setBlk ctrl t ++ K.Lf P)) := by
    have h3 := (ins_strs (k := ⟨K.l.toNat, K.ks, K.l.toNat⟩) hH.ok him hif hc7).flatMap_right
      fun s ↦ bufBlk s.ptr s.cap
    rw [← strB_strs, List.flatMap_cons, ← strB_strs] at h3
    refine List.Perm.trans ?_ (h3.symm.append_right _)
    rw [List.append_assoc]
    exact ((List.perm_append_comm_assoc _ _ _).append_left _).trans (List.perm_append_comm_assoc _ _ _)
  refine .done _ ⟨h2.pc, ⟨σ, ctrl, ins t i ⟨K.l.toNat, K.ks, K.l.toNat⟩ c, ⟨⟨hC2.body.leak (tk := []) hperm,
    ((hC2.fr.add w352).add w344).sub fun q hq ↦ ?_, hC2.rnd⟩, fun _ ↦ ⟨⟨hput.ctrlB, hput.elems⟩, (hH.tab hb).2⟩,
      ins_ok hH.ok him hif hc7 hroom⟩⟩, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact .tail _ (.tail _ (List.mem_append_left _ (.tail _ hq)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact .tail _ (.tail _ (List.mem_append_right _ (.head _)))
      · exact .tail _ (.tail _ (List.mem_append_right _ (.tail _ (.head _))))
      · exact .head _
      · exact .tail _ (.head _)
  · exact (h2.hm.regs .r15 (.load 0 16 8) rfl).trans (hC1.fr.load (List.mem_append_left _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.head _)))))))
  · exact (h2.hm.regs .rbx (.load 0 152 8) rfl).trans (hC1.fr.load (List.mem_append_left _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  · exact (h2.hm.regs .r14 (.reg .r14) rfl).trans hkr.r14

/-- **The string is there**, from `2538`: the key's block goes back to `free`. -/
theorem e2538_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : Fd rt S σ0 tb R m0 P K ctrl t st.data) (hpc : st.pc = Host.addrOf (k + 2538)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2572) ∧ Dn rt S σ0 tb R m0 P K st'.data) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨⟨σ, hH⟩, hbp, h14⟩ := h
  refine hH.step (j := 2545) (ex' := px P K) hp w2538 he hS1 [(gotAddr "free", 8)] hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.mem_singleton] at hr; subst hr
      exact slot_win he.pre hH.cr.body.kept hl) ⟨rfl, trivial⟩ (fun w hw ↦ by
      rw [List.mem_singleton] at hw; subst hw
      exact slot_known hH.cr.body.at_ hl) trivial trivial [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h)
    (os := osP) rfl (by decide +kernel) ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have r15 : reg st1.data .r15 = K.c := (h1.hm.regs .r15 (.load 0 16 8) rfl).trans
      (hH.load (.tail _ (.tail _ (.head _))))
    have rbx : reg st1.data .rbx = P.q := (h1.hm.regs .rbx (.load 0 152 8) rfl).trans
      (hH.load (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    have r14 : reg st1.data .r14 = P.q + BitVec.ofNat 64 (8 * K.i) := (h1.hm.regs .r14 (.reg .r14) rfl).trans h14
  · have h0 : K.l = 0 := hbp.symm.trans (zero64 h1.hc.1)
    have hs1 := (hH.leaf he h1 8 rfl).sub (ex' := rex P K) fun _ h ↦ .tail _ h
    rw [Ky.L, show bufBlk K.ks K.l.toNat = [] from ite_eq_left (by rw [h0]; rfl), List.nil_append] at hs1
    exact .done _ ⟨h1.pc, ⟨σ, ctrl, t, hs1⟩, r15, rbx, r14⟩
  · have h0 : K.l.toNat ≠ 0 := fun h0 ↦ ne64 h1.hc.1 (hbp.trans (BitVec.eq_of_toNat_eq h0))
    refine Eventually.bind ((hH.leaf he h1 0 rfl).free hfr he hS h1.pc ((h1.hm.regs .rdi (.load 0 48 8) rfl).trans
      (hH.load (.head _))) (n := K.l.toNat) (Lx' := K.Lf P) (by
        rw [Ky.L, show bufBlk K.ks K.l.toNat = [(K.ks, K.l.toNat)] from ite_eq_right h0]) (os := osP) rfl
      (by decide +kernel)) fun st2 ⟨g1, ⟨σ2, hH2⟩, g2, _⟩ ↦ ?_
    refine hH2.step (j := 0) (ex' := rex P K) hp w2545 he hS1 [] g1 (by decide +kernel) rfl ⟨rfl, trivial⟩
      (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h) trivial trivial [] (by decide +kernel) rfl
      (fun _ h ↦ .tail _ h) (os := [744, 16, 248, 152, 200, 56, 64, 104]) rfl (by decide +kernel)
      ⟨fun st3 h3 ↦ ?_, trivial⟩
    exact .done _ ⟨h3.pc, ⟨σ2, ctrl, t, hH2.leaf he h3 8 rfl⟩,
      (h3.hm.regs .r15 (.reg .r15) rfl).trans ((g2 .r15 rfl).trans r15),
      (h3.hm.regs .rbx (.reg .rbx) rfl).trans ((g2 .rbx rfl).trans rbx),
      (h3.hm.regs .r14 (.reg .r14) rfl).trans ((g2 .r14 rfl).trans r14)⟩

/-- **The insert**, from `2465`: the hash in R15, a table with room. -/
theorem insert_run (hp : NativeRustcX64.Placed code k) (hdf : DfKept) (hcmp : BcmpSpec S') (hfr : FreeSpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hroom : 1 ≤ t.growth)
    (hH : Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P) (rex P K) st.data) (hbx : reg st.data .rbx = K.ks)
    (hbp : reg st.data .rbp = K.l) (h14 : reg st.data .r14 = P.q + BitVec.ofNat 64 (8 * K.i))
    (hpc : st.pc = Host.addrOf (k + 2465)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2572) ∧ Dn rt S σ0 tb R m0 P K st'.data) st := by
  have hS1 : fsz ≤ S := by omega
  refine Eventually.bind (probe_run hp hdf hcmp he hS hroom hH hbx hbp h14 hpc) fun st1 h1 ↦ ?_
  rcases h1 with ⟨g1, h1⟩ | ⟨g1, h1⟩
  · exact e2538_run hp hfr he hS h1 g1
  · exact Eventually.bind (e2546_run hp he hS1 hroom h1 g1) fun st2 ⟨g2, h2⟩ ↦ e2551_run hp he hS1 hroom h2 g2

end

end

end ProverAsm.Runtime.Topo.PerfCores.Siblings
