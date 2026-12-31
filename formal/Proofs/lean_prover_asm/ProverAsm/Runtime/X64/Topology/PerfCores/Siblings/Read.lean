module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.IoEnv
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Format
public import ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Insert
public import ProverAsm.Runtime.X64.CallRule
import all Kraken.X64.Semantics
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Walks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# One CPU: the file of its siblings, and the key

From a CPU at `2391` to its key, at `2454`, or to the next CPU, at `2387`, if the file cannot be read. The calls:
`format!` for the path (`e2391_run`), `read_to_string` (`e2402_run`), `free` of the path (`e2407_run`), `trim`
(`e2411_run`), the key's block and its copy (`e2420_run`). `Cp` is the state at a CPU. `Cr.keysAt`: the image facts of
the setup hold at each call of `perf_cores`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores.Siblings

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open ProverAsm.Runtime.Topo.HashSet.Rehash (al0 ofNat_self word_lt apart_in)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped not_isNone_of_isSome)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The registers at a CPU: its place in the list, the list's end, a slot's address, the list's capacity and address. -/
structure Rk (m0 : MachineData) (P : Pm) (i : Nat) (m : MachineData) : Prop where
  r14 : reg m .r14 = P.q + BitVec.ofNat 64 (8 * i)
  r12 : reg m .r12 = P.fin
  rbp : reg m .rbp = HashSet.fr fsz m0 + BitVec.ofNat 64 112
  r13 : reg m .r13 = P.cap
  rbx : reg m .rbx = P.q

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
  (P : Pm) (i : Nat)

/-- **The state at the CPU `i`**: the blocks `Lx` and the words `ex` besides the loop's. -/
def Cp (Lx : List Blk) (ex : List (Nat × BitVec 64)) (m : MachineData) : Prop :=
  (∃ σ ctrl t, Hs rt S σ0 tb R m0 8 σ ctrl t (Lx ++ P.L) (ex ++ P.ex) m) ∧ Rk m0 P i m

/-- **The file is read**, at `2407`: an error, or a string; the path's block `(p, c)` is still there. `Lp` and `wp` are
the path's block and words, or nothing of them at `2411`. -/
def Rr (Lp : List Blk) (wp : List (Nat × BitVec 64)) (m : MachineData) : Prop :=
  (∃ v, IoErrOk v ∧ Cp rt S σ0 tb R m0 P i Lp ((72, 18446744073709551615#64) :: (80, v) :: wp) m) ∨
    ∃ c' p' l' : BitVec 64, c' ≠ 18446744073709551615#64 ∧ l'.toNat ≤ c'.toNat ∧ StrAt m.dmem p' l'.toNat ∧
      Cp rt S σ0 tb R m0 P i (bufBlk p' c'.toNat ++ Lp) ((72, c') :: (80, p') :: (88, l') :: wp) m

/-- **The key**, at `2454`. -/
structure Kk (K : Ky) (m : MachineData) : Prop where
  hs : ∃ σ ctrl t, Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P) (rex P K) m
  rbx : reg m .rbx = K.ks
  rbp : reg m .rbp = K.l
  r14 : reg m .r14 = P.q + BitVec.ofNat 64 (8 * K.i)

end

end

public section

theorem Rk.next {m0 : MachineData} {P : Pm} {i : Nat} {m m1 : MachineData} (h : Rk m0 P i m)
    (hr : ∀ r ∈ [Reg64.r14, .r12, .rbp, .r13, .rbx], reg m1 r = reg m r) : Rk m0 P i m1 :=
  ⟨(hr _ (by simp)).trans h.r14, (hr _ (by simp)).trans h.r12, (hr _ (by simp)).trans h.rbp,
    (hr _ (by simp)).trans h.r13, (hr _ (by simp)).trans h.rbx⟩

theorem Rk.call {m0 : MachineData} {P : Pm} {i : Nat} {m m1 : MachineData} (h : Rk m0 P i m)
    (hr : ∀ r, calleeSaved r = true → reg m1 r = reg m r) : Rk m0 P i m1 := h.next fun r hr' ↦ hr r (by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl <;> rfl)

/-! ## A call's facts -/

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ : RtState} {tb ctrl : BitVec 64} {t : SetTab}
  {R L Lx : List Blk} {m0 m m1 : MachineData} {ex : List (Nat × BitVec 64)} {p : BitVec 64} {d : Nat}

/-- **The setup's image facts at a call of `perf_cores`.** -/
theorem _root_.ProverAsm.Runtime.Topo.PerfCores.Cr.keysAt (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) : TopoKeys S' σ tb m := by
  refine h.body.keys he.pre he.keys (fun p h ↦ absurd h not_inBlks_nil) (fun p hp ↦ ?_) (h.rnd he.random.1) h.rsp0 hS
    (h.callPre he hS).2.2
  rcases hp with hp | hp | hp | hp | ⟨-, hp | hp⟩
  · exact .inl hp
  · exact .inr (.inr (.inl ⟨_, osf_mem, hp⟩))
  · exact .inr (.inr (.inr (.inr (Nat.lt_of_lt_of_le hp (by decide)))))
  · exact .inr (.inr (.inr (.inl ⟨_, statx_std, hp⟩)))
  · exact .inr (.inr (.inr (.inr hp)))
  · exact .inr (.inr (.inl hp))

/-- A constant of the image at a call. -/
theorem img_at (hk : TopoKeys S' σ tb m) {l : Label} {n : Nat} (hl : (l, n) ∈ topoImageOwn ++ topoImageCallees) :
    CallerBytes σ S' m (Kraken.label! l).toBitVec n :=
  let ⟨h1, h2, h3⟩ := hk.2.2.2.2.2.2.2.1 _ (topoReads_lab hl)
  ⟨h1, h2, fun _ hi ↦ ⟨(h3 _ (inRange_at h2 hi)).2.1, (h3 _ (inRange_at h2 hi)).1⟩⟩

omit [Kraken.Labels] in
theorem readOk_of {n : Nat} (h : CallerBytes σ S' m p n) : ReadOk S' m p n := ⟨h.1, h.2.1, fun i hi ↦ (h.2.2 i hi).2⟩

omit [Kraken.Labels] in
theorem caller_take {n n' : Nat} (h : CallerBytes σ S' m p n) (hn : n' ≤ n) : CallerBytes σ S' m p n' :=
  ⟨fun i hi ↦ h.1 i (by omega), Nat.le_trans (Nat.add_le_add_left hn _) h.2.1, fun i hi ↦ h.2.2 i (by omega)⟩

/-- A buffer's bytes at a call, of a block that may be missing. -/
theorem buf_at (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {n cap : Nat}
    (hb : ∀ b ∈ bufBlk p cap, b ∈ L) (hn : n ≤ cap) : CallerBytes σ S' m p n := by
  by_cases h0 : cap = 0
  · obtain rfl : n = 0 := by omega
    exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), Nat.le_of_lt p.isLt, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  · exact caller_take (h.body.blk he.pre no_blk h.rsp0 hS
      (hb _ (by rw [bufBlk, ite_eq_right h0]; exact List.mem_singleton_self _))) hn

/-- The frame is apart from the image. -/
theorem frame_img (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {l : Label} {k : Nat}
    (hl : (l, k) ∈ topoImageOwn ++ topoImageCallees) (hk : 0 < k) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ fsz + 8) :
    Apart (HashSet.fr fsz m0 + BitVec.ofNat 64 o) n (Kraken.label! l).toBitVec k := by
  obtain ⟨-, h2, h3⟩ := he.img.1 _ (topoReads_lab hl)
  have hfz : fsz = 832 := rfl
  refine apart_of_off hn hk ((Rd.sub (d := m0.dmem) ⟨fun i hi ↦ stackOk_mapped he.stk (frame_scr he.stk hS hi),
    fr_noWrap he.stk hS⟩ ho (by omega)).2) h2 fun j hj hq ↦ (h3 _ hq).1 ?_
  rw [addr_add]
  exact frame_scr he.stk hS (by omega)

/-- The frame is off the bytes that the setup reads or writes by name. -/
theorem frame_named (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {o : Nat} (ho : o < fsz + 8) :
    ¬ Named tb (HashSet.fr fsz m0 + BitVec.ofNat 64 o) := fun h ↦
  (he.keys.named h).2.1 (frame_scr he.stk hS ho)

/-- What the file functions write is the function's to write. -/
theorem ioG_ok (he : Ent rt S σ0 tb m0) (h : IoG p) : WrC S tb m0 p ∧ ¬ Stat p := by
  rcases h with h | h
  · exact he.osf_ok h
  · refine ⟨.inr (.inr (.inr (.inl h))), fun ⟨r, hr, hq⟩ ↦ ?_⟩
    exact (he.std.2.2 p ⟨_, statx_std, h⟩).2.2
      (.inr ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩)

omit [Kraken.Labels] in
/-- A string's bytes stay. -/
theorem StrAt.agree {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : StrAt d a n)
    (hs : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : StrAt d' a n := by
  obtain ⟨cs, h1, h2⟩ := h
  exact ⟨cs, fun i hi ↦ (hs i (by omega)).trans (h1 i hi), h2⟩

/-- A string in a buffer stays through a stretch that keeps the buffer's bytes. -/
theorem str_kept (h : Cr rt S σ0 tb R m0 d σ L ex m) {n cap : Nat} (hs : StrAt m.dmem p n) (hn : n ≤ cap)
    (hb : ∀ b ∈ bufBlk p cap, b ∈ L) (hk : ∀ b ∈ bufBlk p cap, ∀ q, InRange b.1 b.2 q →
      m1.dmem.get? q = m.dmem.get? q) : StrAt m1.dmem p n := StrAt.agree hs fun i hi ↦ by
  have hm : (p, cap) ∈ bufBlk p cap := by
    rw [bufBlk, ite_eq_right (by omega)]
    exact List.mem_singleton_self _
  exact hk _ hm _ (inRange_at (h.blkRd (hb _ hm)).2 (Nat.lt_of_lt_of_le hi hn))

/-- `memcpy` into one of the function's blocks. -/
theorem eff_fill (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {n : Nat}
    (hb : (p, n) ∈ L) (hv : Saved m m1)
    (hs : SameOutside m.dmem m1.dmem fun q ↦ scratch m S' q ∨ InRange p n q) (hd : m1.df = false) :
    Eff rt S' σ σ (InRange p n) [] [] m m1 := by
  have h0 := (h.callPre he hS).1
  have h1 := h0.1.1
  have h2 := h0.1.2.1
  have hsc : ∀ q, scratch m S' q → scratchRet m S' q := fun q hp ↦ by
    rw [scratch_iff h1] at hp
    rw [scratchRet_iff h1 h2]
    omega
  have hin : ∀ q, InRange p n q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦ h.body.blk_byte ⟨_, hb, hq⟩
  have hW : WrOk σ [] m fun q ↦ scratch m S' q ∨ InRange p n q := by
    refine ⟨fun q hq ↦ hq.elim (fun hq ↦ ⟨stackOk_mapped h0.1 (hsc q hq),
      zone_off_stack h0 (fun _ h ↦ absurd h not_inBlks_nil) (hsc q hq)⟩) fun hq ↦ ⟨(hin q hq).1, fun hz ↦ ?_⟩,
      fun l hl i hi hq ↦ hq.elim (fun hq ↦ h0.2.2.2.2.2 l hl i hi (hsc _ hq))
        fun hq ↦ h.body.at_.2.2.2.1 _ (h.body.mem_live hb) l hl i hi hq⟩
    exact hz.elim (hin q hq).2 fun hz ↦ hz.elim (not_isNone_of_isSome (hin q hq).1) not_inBlks_nil
  have hl : σ.live.Perm ([] ++ σ.live) := List.Perm.refl _
  exact ((Body.start h0 hl).write hW hv.2 hs fun _ h ↦ .inl h).eff hl (.refl _) (fun _ h ↦ h) hv.1 hd

end

/-! ## The steps -/

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData}
  {P : Pm} {i : Nat} {st : MachineState}

/-- **The path**, from `2391`. -/
theorem e2391_run (hp : NativeRustcX64.Placed code k) (hfm : CpuFormatSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hi : i < P.n) (hn : P.n ≤ P.cap.toNat) (h : Cp rt S σ0 tb R m0 P i [] [] st.data)
    (hpc : st.pc = Host.addrOf (k + 2391)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2402) ∧ ∃ c p l : BitVec 64, c.toNat ≠ 0 ∧
      l.toNat ≤ c.toNat ∧ Cp rt S σ0 tb R m0 P i [(p, c.toNat)] [(24, c), (32, p), (40, l)] st'.data) ∨
        TopoStop st') st := by
  have hS1 : fsz ≤ S := by omega
  have hfz : fsz = 832 := rfl
  obtain ⟨⟨σ, ctrl, t, hH⟩, hk⟩ := h
  have hbl : wordsBlk P.q P.cap.toNat = [(P.q, 8 * P.cap.toNat)] := ite_eq_right (by omega)
  have hmL : (P.q, 8 * P.cap.toNat) ∈ [] ++ P.L := by
    show _ ∈ wordsBlk P.q P.cap.toNat ++ _
    rw [hbl]
    exact List.mem_cons_self
  have hcl := hH.cr.blk_lt (mem_besides hmL)
  refine hH.step (j := 2402) (ex' := P.ex) hp w2391 he hS1 [(P.q + BitVec.ofNat 64 (8 * i), 8)] hpc (by decide +kernel)
    rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.mem_singleton] at hr
      rw [hr]
      exact hH.cr.blkWin he (mem_besides hmL) (by decide) (by omega) (by omega)) trivial (fun _ h ↦ nomatch h)
    ⟨al0 rfl hk.r14, trivial⟩ trivial [(0, 0, 8), (0, 72, 88), (0, 112, 120)] (by decide +kernel) rfl (fun _ h ↦ h)
    (os := [152, 200, 56, 64, 104]) rfl (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (Sym.load 1 0 8).eval (cenv m0 [] [(P.q + BitVec.ofNat 64 (8 * i), 8)] st.data
    (Host.addrOf (k + 2402)).toBitVec) := ⟨_, rfl⟩
  have hH1 := (((hH.leaf he h1 0 rfl).add (leaf_word h1 (o := 112) (.load 1 0 8) (by decide +kernel) hx.symm
    (by decide))).add (leaf_word h1 (o := 80) (.label cpuDisplayLabel) (by decide +kernel) rfl (by decide))).add
    (leaf_word h1 (o := 72) (.reg .rbp) (by decide +kernel) hk.rbp (by decide))
  have adi : reg st1.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 24 := h1.hm.regs .rdi _ rfl
  have asi : reg st1.data .rsi = (Kraken.label! topoTemplateLabel).toBitVec :=
    h1.hm.regs .rsi (.label topoTemplateLabel) (by decide +kernel)
  have adx : reg st1.data .rdx = HashSet.fr fsz m0 + BitVec.ofNat 64 72 := h1.hm.regs .rdx _ rfl
  have hky := hH1.cr.keysAt he hS
  have him := hky.2.2.2.2.2.2.2
  have hfr : ∀ {o n : Nat}, 48 ≤ o → 0 < n → o + n ≤ fsz + 8 →
      CallerBytes σ S' st1.data (HashSet.fr fsz m0 + BitVec.ofNat 64 o) n ∧
        Apart (HashSet.fr fsz m0 + BitVec.ofNat 64 24) 24 (HashSet.fr fsz m0 + BitVec.ofNat 64 o) n :=
    fun h1 h2 h3 ↦ ⟨(hH1.cr.outOk he hS (by omega) h3).1, apart_in (fr_noWrap he.stk hS1) (by omega) h3 (by decide) h2
      (by omega)⟩
  refine Eventually.bind (stop_apply (hfm σ x.toNat (HashSet.fr fsz m0 + BitVec.ofNat 64 112)) h1.pc.1
    ⟨hH1.cr.callOk he hS (.refl _), by rw [adi]; exact hH1.cr.outOk he hS (by decide) (by decide), ?_, ?_, ?_, ?_,
      ?_⟩) fun st2 h2 ↦ ?_
  · have g1 := he.stk.1
    have g2 := he.call.2.2
    rw [adx, fr_off he.stk hS1 (by omega)]
    omega
  · rw [asi]
    exact him.2.2.2.2.2.2.2.2.2.1
  · rw [adx]
    refine ⟨hH1.word (.head _), ?_, hH1.word (.tail _ (.tail _ (.head _)))⟩
    rw [addr_add]
    exact hH1.word (.tail _ (.head _))
  · exact ⟨him.2.2.2.2.2.2.2.2.2.2.2.1, him.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro r hr
    have m1 : (topoTemplateLabel, 61) ∈ topoImageOwn ++ topoImageCallees := by decide +kernel
    have m2 : (cpuDigitsLabel, 200) ∈ topoImageOwn ++ topoImageCallees := by decide +kernel
    have m3 : (topoStrWriteTable, 48) ∈ topoImageOwn ++ topoImageCallees := by decide +kernel
    rw [adi]
    rw [asi, adx] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨img_at hky m1, frame_img he hS1 m1 (Nat.succ_pos _) (Nat.succ_pos _) (by omega)⟩
    · exact hfr (o := 72) (n := 16) (by decide) (by decide) (by decide)
    · exact hfr (o := 112) (n := 8) (by decide) (by decide) (by decide)
    · exact ⟨img_at hky m2, frame_img he hS1 m2 (Nat.succ_pos _) (Nat.succ_pos _) (by omega)⟩
    · exact ⟨img_at hky m3, frame_img he hS1 m3 (Nat.succ_pos _) (Nat.succ_pos _) (by omega)⟩
  rcases h2.symm with h2 | ⟨g1, g2, σ', p, c, l, ef, hc0, w1, w2, w3, hl⟩
  · exact .done _ (.inr h2)
  rw [adi] at ef w1 w2 w3
  rw [addr_add] at w2 w3
  have hH2 := hH1.call he hS ef g2 (Lx' := [] ++ P.L) (.refl _) (fun _ hq ↦ .inl (frame_ok he hS1 (by decide) hq))
    (ex' := P.ex) (fun _ h ↦ .tail _ (.tail _ (.tail _ h))) (os := [152, 200, 56, 64, 104]) rfl (by decide +kernel)
    (frame_miss' he hS1 (by decide) (by decide) (by decide +kernel))
  have ec : (BitVec.ofNat 64 c).toNat = c := nlit (word_lt w1)
  have el : (BitVec.ofNat 64 l).toNat = l := nlit (word_lt w3)
  refine .done _ (.inl ⟨g1.trans h1.pc.2, BitVec.ofNat 64 c, p, BitVec.ofNat 64 l, by rw [ec]; omega,
    by rw [ec, el]; exact hl, ⟨σ', ctrl, t, ?_⟩, (hk.next (leaf_regs h1 _ (by decide +kernel))).call ef.post.1.1⟩)
  rw [ec]
  exact ((hH2.add (o := 40) (x := BitVec.ofNat 64 l) (by rw [el]; exact w3)).add (o := 32) w2).add (o := 24)
    (x := BitVec.ofNat 64 c) (by rw [ec]; exact w1)

/-- **The file is read**, from `2402`. -/
theorem e2402_run (hp : NativeRustcX64.Placed code k) (hrs : ReadStrSpec rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {c p l : BitVec 64} (hl : l.toNat ≤ c.toNat)
    (h : Cp rt S σ0 tb R m0 P i [(p, c.toNat)] [(24, c), (32, p), (40, l)] st.data)
    (hpc : st.pc = Host.addrOf (k + 2402)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2407) ∧ reg st'.data .r15 = p ∧
      Rr rt S σ0 tb R m0 P i [(p, c.toNat)] [(24, c), (32, p), (40, l)] st'.data) ∨ TopoStop st') st := by
  have hS1 : fsz ≤ S := by omega
  have hfz : fsz = 832 := rfl
  obtain ⟨⟨σ, ctrl, t, hH⟩, hk⟩ := h
  refine hH.step (j := 2407) (ex' := [(24, c), (32, p), (40, l)] ++ P.ex) hp w2402 he hS1 [] hpc (by decide +kernel)
    rfl ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) (os := [24, 32, 40, 152, 200, 56, 64, 104]) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hH1 := hH.leaf he h1 0 rfl
  have adi : reg st1.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 72 := h1.hm.regs .rdi _ rfl
  have asi : reg st1.data .rsi = p := (h1.hm.regs .rsi (.load 0 32 8) rfl).trans (hH.load (.tail _ (.head _)))
  have adx : reg st1.data .rdx = l :=
    (h1.hm.regs .rdx (.load 0 40 8) rfl).trans (hH.load (.tail _ (.tail _ (.head _))))
  have a15 : reg st1.data .r15 = p := (h1.hm.regs .r15 (.load 0 32 8) rfl).trans (hH.load (.tail _ (.head _)))
  refine Eventually.bind (stop_apply (hrs σ) h1.pc.1 ⟨⟨hH1.cr.callOk he hS (.refl _), hH1.cr.keysAt he hS,
    fun _ h ↦ absurd h not_inBlks_nil⟩, by
      rw [adi]
      exact ⟨hH1.cr.outOk he hS (by decide) (by decide), fun j hj ↦ by
        rw [addr_add]
        exact frame_named he hS1 (by omega)⟩, by
      rw [asi, adx]
      exact caller_take (hH1.cr.body.blk he.pre no_blk hH1.cr.rsp0 hS (mem_besides List.mem_cons_self)) hl⟩)
    fun st2 h2 ↦ ?_
  rcases h2.symm with h2 | ⟨g1, g2, σ', h2⟩
  · exact .done _ (.inr h2)
  rw [adi] at h2
  have hks : (offs [24, 32, 40, 152, 200, 56, 64, 104]).all (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true := by
    decide +kernel
  have hGf : ∀ o ∈ offs [24, 32, 40, 152, 200, 56, 64, 104], ∀ j < 8,
      ¬ (InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 72) 24 (HashSet.fr fsz m0 + BitVec.ofNat 64 (o + j)) ∨
        IoG (HashSet.fr fsz m0 + BitVec.ofNat 64 (o + j))) := fun o ho j hj hq ↦ by
    rcases hq with hq | hq
    · exact frame_miss' he hS1 (os := offs [24, 32, 40, 152, 200, 56, 64, 104]) (by decide) (by decide)
        (by decide +kernel) o ho j hj hq
    · have h3 := List.all_eq_true.mp hks o ho
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h3
      exact frame_named (tb := tb) he hS1 (o := o + j) (by omega) (IoG.statics hq).named
  have key : ∀ {gv : List Blk}, Eff rt S' σ σ'
      (fun q ↦ InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 72) 24 q ∨ IoG q) [] gv st1.data st2.data →
      Hs rt S σ0 tb R m0 8 σ' ctrl t (gv ++ ([(p, c.toNat)] ++ P.L))
        ([(24, c), (32, p), (40, l)] ++ P.ex) st2.data ∧ Rk m0 P i st2.data ∧ reg st2.data .r15 = p := fun ef ↦
    ⟨hH1.call he hS ef g2 (.refl _) (fun _ hq ↦ .inl (hq.elim (frame_ok he hS1 (by decide)) (ioG_ok he)))
      (fun _ h ↦ h) rfl hks hGf, (hk.next (leaf_regs h1 _ (by decide +kernel))).call ef.post.1.1,
      (ef.post.1.1 .r15 rfl).trans a15⟩
  rcases h2 with ⟨ef, w1, v, hv, w2⟩ | ⟨p', c', l', ef, ⟨w1, w2, w3, hl'⟩, hc', hstr⟩
  · obtain ⟨hH2, hk2, h15⟩ := key ef
    rw [addr_add] at w2
    exact .done _ (.inl ⟨g1.trans h1.pc.2, h15, .inl ⟨v, hv, ⟨σ', ctrl, t, (hH2.add (o := 80) w2).add (o := 72)
      (x := 18446744073709551615#64) w1⟩, hk2⟩⟩)
  · obtain ⟨hH2, hk2, h15⟩ := key ef
    rw [addr_add] at w2 w3
    have ec : (BitVec.ofNat 64 c').toNat = c' := nlit (word_lt w1)
    have el : (BitVec.ofNat 64 l').toNat = l' := nlit (word_lt w3)
    refine .done _ (.inl ⟨g1.trans h1.pc.2, h15, .inr ⟨BitVec.ofNat 64 c', p', BitVec.ofNat 64 l', fun e ↦ ?_,
      by rw [ec, el]; exact hl', by rw [el]; exact hstr, ⟨σ', ctrl, t, ?_⟩, hk2⟩⟩)
    · have := congrArg BitVec.toNat e
      rw [ec] at this
      exact absurd (this.trans (show _ = 2 ^ 64 - 1 by decide)) (Nat.ne_of_lt hc')
    · rw [ec, List.append_assoc]
      exact ((hH2.add (o := 88) (x := BitVec.ofNat 64 l') (by rw [el]; exact w3)).add (o := 80) w2).add (o := 72)
        (x := BitVec.ofNat 64 c') (by rw [ec]; exact w1)

/-- **The path is freed**, from `2407`. -/
theorem e2407_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {c p l : BitVec 64} (hc : c.toNat ≠ 0) (h15 : reg st.data .r15 = p)
    (h : Rr rt S σ0 tb R m0 P i [(p, c.toNat)] [(24, c), (32, p), (40, l)] st.data)
    (hpc : st.pc = Host.addrOf (k + 2407)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2411) ∧
      Rr rt S σ0 tb R m0 P i [] [] st'.data) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  -- The walk and the call, for both outcomes.
  have run : ∀ {σ : RtState} {ctrl : BitVec 64} {t : SetTab} {Lx Lx' : List Blk} {ex ex' : List (Nat × BitVec 64)}
      {os : List Nat}, Hs rt S σ0 tb R m0 8 σ ctrl t Lx ex st.data → (24, c) ∈ ex → (∀ q ∈ ex', q ∈ ex) →
      Lx.Perm ([(p, c.toNat)] ++ Lx') → ex'.map (·.1) = os →
      missOk (offs os) [(0, 0, 8)] = true →
      (offs os).all (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2411) ∧
        (∃ σ, Hs rt S σ0 tb R m0 8 σ ctrl t Lx' ex' st'.data) ∧
        (∀ r ∈ [Reg64.r14, .r12, .rbp, .r13, .rbx], reg st'.data r = reg st.data r) ∧
        ∀ b ∈ Lx', ∀ q, InRange b.1 b.2 q → st'.data.dmem.get? q = st.data.dmem.get? q) st := by
    intro σ ctrl t Lx Lx' ex ex' os hH h24 hsub hL hos hms hks
    have e24 : ∀ {Rs : List Blk} {ret : BitVec 64}, (Sym.load 0 24 8).eval (cenv m0 [] Rs st.data ret) = c :=
      hH.load h24
    have no : ∀ {Rs : List Blk} {ret : BitVec 64}, (SBool.cmp .eq .W64 (.load 0 24 8) (.lit 0)).eval
        (cenv m0 [] Rs st.data ret) = true → False := fun h ↦
      hc (congrArg BitVec.toNat (e24.symm.trans (of_decide_eq_true (eq64.symm.trans h))))
    refine hH.step (j := 2411) (ex' := ex') hp w2407 he hS1 [(gotAddr "free", 8)] hpc (by decide +kernel) rfl
      ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
        rw [List.mem_singleton] at hr; subst hr
        exact slot_win he.pre hH.cr.body.at_ hl) ⟨rfl, trivial⟩ (fun w hw ↦ by
        rw [List.mem_singleton] at hw; subst hw
        exact slot_known hH.cr.body.at_ hl) trivial trivial [(0, 0, 8)] (by decide +kernel) rfl hsub
      hos hms ⟨fun st1 h1 ↦ (no h1.hc.1).elim, fun st1 h1 ↦ ?_, trivial⟩
    refine ((hH.leaf he h1 0 rfl).free hfr he hS h1.pc ((h1.hm.regs .rdi (.reg .r15) rfl).trans h15) hL hos hks).mono
      fun st2 ⟨g1, g2, g3, g4⟩ ↦ ⟨g1, g2, fun r hr ↦ (g3 r ?_).trans (leaf_regs h1 _ (by decide +kernel) r hr),
        fun b hb q hq ↦ (g4 b hb q hq).trans ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hbL := hL.mem_iff.mpr (List.mem_append_right _ hb)
      obtain ⟨o, ho, rfl⟩ := inRange_off hq
      exact h1.keeps he hH.cr (mem_besides hbL) o ho
  rcases h with ⟨v, hv, ⟨σ, ctrl, t, hH⟩, hk⟩ | ⟨c', p', l', hc', hl', hstr, ⟨σ, ctrl, t, hH⟩, hk⟩
  · refine (run hH (Lx' := P.L) (ex' := (72, 18446744073709551615#64) :: (80, v) :: P.ex) (.tail _ (.tail _ (.head _)))
      (fun q hq ↦ ?_) (.refl _) (os := [72, 80, 152, 200, 56, 64, 104]) rfl (by decide +kernel)
      (by decide +kernel)).mono fun st' ⟨g1, ⟨σ', g2⟩, g3, _⟩ ↦ ⟨g1, .inl ⟨v, hv, ⟨σ', ctrl, t, g2⟩, hk.next g3⟩⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .head _
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ hq))))
  · refine (run hH (Lx' := (bufBlk p' c'.toNat ++ []) ++ P.L) (ex' := (72, c') :: (80, p') :: (88, l') :: P.ex)
      (.tail _ (.tail _ (.tail _ (.head _)))) (fun q hq ↦ ?_) ?_ (os := [72, 80, 88, 152, 200, 56, 64, 104]) rfl
      (by decide +kernel) (by decide +kernel)).mono fun st' ⟨g1, ⟨σ', g2⟩, g3, g4⟩ ↦ ⟨g1, .inr ⟨c', p', l', hc', hl',
        str_kept hH.cr hstr hl' (fun b hb ↦ mem_besides (List.mem_append_left _ (List.mem_append_left _ hb)))
          fun b hb ↦ g4 b (List.mem_append_left _ (List.mem_append_left _ hb)), ⟨σ', ctrl, t, g2⟩, hk.next g3⟩⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact .head _
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .tail _ (.head _)
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .tail _ (.tail _ (.head _))
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hq)))))
    · rw [List.append_nil, List.append_assoc]
      exact List.perm_append_comm_assoc _ _ _

/-- **The file's text is trimmed**, from `2411`; an error is dropped. -/
theorem e2411_run (hp : NativeRustcX64.Placed code k) (htr : TrimSpec trimParallelLabel rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (h : Rr rt S σ0 tb R m0 P i [] [] st.data) (hpc : st.pc = Host.addrOf (k + 2411)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + 2387) ∧ Cp rt S σ0 tb R m0 P i [] [] st'.data) ∨
      (st'.pc = Host.addrOf (k + 2420) ∧ ∃ c' p' : BitVec 64, Cp rt S σ0 tb R m0 P i (bufBlk p' c'.toNat)
        [(16, c'), (248, p')] st'.data ∧ ∃ j, reg st'.data .rax = p' + BitVec.ofNat 64 j ∧
          j + (reg st'.data .rdx).toNat ≤ c'.toNat) ∨ TopoStop st') st := by
  have hS1 : fsz ≤ S := by omega
  have em : ∀ {x : BitVec 64} {env : Env}, (Sym.load 0 72 8).eval env = x →
      ((SBool.cmp .eq .W64 (.load 0 72 8) (.lit 18446744073709551615)).eval env = true → x = 18446744073709551615#64) ∧
      ((SBool.cmp .eq .W64 (.load 0 72 8) (.lit 18446744073709551615)).eval env = false →
        x ≠ 18446744073709551615#64) := fun {x env} e ↦
    ⟨fun h ↦ e.symm.trans (of_decide_eq_true (eq64.symm.trans h)), fun h hx ↦
      of_decide_eq_false (eq64.symm.trans h) (e.trans hx)⟩
  rcases h with ⟨v, hv, ⟨σ, ctrl, t, hH⟩, hk⟩ | ⟨c', p', l', hc', hl', hstr, ⟨σ, ctrl, t, hH⟩, hk⟩
  · have e80 : (Sym.load 0 80 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 2420)).toBitVec) = v :=
      hH.load (.tail _ (.head _))
    refine hH.step (j := 2420) (ex' := P.ex) hp w2411 he hS1 [] hpc (by decide +kernel) rfl ⟨rfl, trivial⟩
      (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 8), (0, 16, 24), (0, 248, 256)]
      (by decide +kernel) rfl (fun _ h ↦ .tail _ (.tail _ h)) (os := [152, 200, 56, 64, 104]) rfl (by decide +kernel)
      ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
    · exact .done _ (.inl ⟨h1.pc, ⟨σ, ctrl, t, hH.leaf he h1 8 rfl⟩, hk.next (leaf_regs h1 _ (by decide +kernel))⟩)
    · exact .done _ (.inl ⟨h1.pc, ⟨σ, ctrl, t, hH.leaf he h1 8 rfl⟩, hk.next (leaf_regs h1 _ (by decide +kernel))⟩)
    · refine absurd (boxed (a := .load 0 80 8) h1.hc.2.1 h1.hc.1) ?_
      rw [e80]
      exact hv
    · exact absurd rfl ((em (hH.load (.head _))).2 h1.hc.1)
  · have e72 : (Sym.load 0 72 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 2420)).toBitVec) = c' :=
      hH.load (.head _)
    have e80 : (Sym.load 0 80 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 2420)).toBitVec) = p' :=
      hH.load (.tail _ (.head _))
    have e88 : (Sym.load 0 88 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 2420)).toBitVec) = l' :=
      hH.load (.tail _ (.tail _ (.head _)))
    refine hH.step (j := 2420) (ex' := P.ex) hp w2411 he hS1 [] hpc (by decide +kernel) rfl ⟨rfl, trivial⟩
      (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 8), (0, 16, 24), (0, 248, 256)]
      (by decide +kernel) rfl (fun _ h ↦ .tail _ (.tail _ (.tail _ h))) (os := [152, 200, 56, 64, 104]) rfl
      (by decide +kernel) ⟨fun st1 h1 ↦ absurd ((em e72).1 h1.hc.2.1) hc',
        fun st1 h1 ↦ absurd ((em e72).1 h1.hc.2.2.1) hc', fun st1 h1 ↦ absurd ((em e72).1 h1.hc.2.2.1) hc',
        fun st1 h1 ↦ ?_, trivial⟩
    have hbL : ∀ b ∈ bufBlk p' c'.toNat, b ∈ strB t t.fullList ++ (setBlk ctrl t ++
        ((bufBlk p' c'.toNat ++ []) ++ P.L)) :=
      fun b hb ↦ mem_besides (List.mem_append_left _ (List.mem_append_left _ hb))
    have hH1 := ((hH.leaf he h1 0 rfl).add (leaf_word h1 (o := 248) (.load 0 80 8) (by decide +kernel) e80
      (by decide))).add (leaf_word h1 (o := 16) (.load 0 72 8) (by decide +kernel) e72 (by decide))
    have adi : reg st1.data .rdi = p' := (h1.hm.regs .rdi (.load 0 80 8) rfl).trans e80
    have asi : reg st1.data .rsi = l' := (h1.hm.regs .rsi (.load 0 88 8) rfl).trans e88
    have hw : (whiteMap, 256) ∈ topoImageOwn ++ topoImageCallees := by decide +kernel
    refine Eventually.bind (stop_apply (htr σ) h1.pc.1 ⟨hH1.cr.callOk he hS (.refl _), by
      rw [adi, asi]
      exact buf_at hH1.cr he hS hbL hl', by
      rw [adi, asi]
      refine str_kept hH.cr hstr hl' hbL fun b hb q hq ↦ ?_
      obtain ⟨o, ho, rfl⟩ := inRange_off hq
      exact h1.keeps he hH.cr (hbL b hb) o ho, img_at (hH1.cr.keysAt he hS) hw, Nat.mod_one _⟩) fun st2 h2 ↦ ?_
    rcases h2.symm with h2 | ⟨g1, g2, ef, -, ⟨j, g3, g4⟩, -⟩
    · exact .done _ (.inr (.inr h2))
    rw [adi] at g3
    rw [asi] at g4
    have hH2 := hH1.quiet he hS ef g2 (os := [16, 248, 152, 200, 56, 64, 104]) rfl (by decide +kernel)
    rw [List.append_nil] at hH2
    exact .done _ (.inr (.inl ⟨g1.trans h1.pc.2, c', p', ⟨⟨σ, ctrl, t, hH2⟩,
      (hk.next (leaf_regs h1 _ (by decide +kernel))).call ef.post.1.1⟩, j, g3, Nat.le_trans g4 hl'⟩))

/-- **The allocation's failure**, from `2596`. -/
theorem e2596_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {σ : RtState} {ctrl : BitVec 64}
    {t : SetTab} {Lx : List Blk} (h : Hs rt S σ0 tb R m0 8 σ ctrl t Lx [] st.data) (h12 : reg st.data .r12 = 1#64)
    (hpc : st.pc = Host.addrOf (k + 2596)) : Eventually (step1 Host.exe) TopoStop st :=
  h.step (j := 2601) (ex' := []) hp w2596 he hS [] hpc (by decide +kernel) rfl ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h)
    trivial (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) (os := []) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ .done _ (.of_call .siblings hp h1.pc (one_ne ((h1.hm.regs .rdi (.reg .r12) rfl).trans h12))), trivial⟩

/-- **The key's block and its copy**, from `2420`: `n` bytes of the file's string. -/
theorem e2420_run (hp : NativeRustcX64.Placed code k) (hal : RustAllocSpec rt S') (hmc : MemcpySpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) {c' p' : BitVec 64}
    (h : Cp rt S σ0 tb R m0 P i (bufBlk p' c'.toNat) [(16, c'), (248, p')] st.data) {j : Nat}
    (hax : reg st.data .rax = p' + BitVec.ofNat 64 j) (hj : j + (reg st.data .rdx).toNat ≤ c'.toNat)
    (hpc : st.pc = Host.addrOf (k + 2420)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2454) ∧ ∃ ks l,
      Kk rt S σ0 tb R m0 P ⟨i, c', p', ks, l⟩ st'.data) ∨ TopoStop st') st := by
  have hS1 : fsz ≤ S := by omega
  have hfz : fsz = 832 := rfl
  have hlm : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨⟨σ, ctrl, t, hH⟩, hk⟩ := h
  refine hH.step (j := 2430) (ex' := [(16, c'), (248, p')] ++ P.ex) hp w2420 he hS1 [] hpc (by decide +kernel) rfl
    ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 8), (0, 744, 752)]
    (by decide +kernel) rfl (fun _ h ↦ h) (os := [16, 248, 152, 200, 56, 64, 104]) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · -- The length is that of a block.
    have h2 := h1.hc.1
    simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h2
    have h3 : (reg st.data .rdx).msb = true := h2
    rw [BitVec.msb_eq_decide] at h3
    have h4 := of_decide_eq_true h3
    have h5 := (hH.cr.body.at_.2.1.2.2 (p', c'.toNat) (hH.cr.body.mem_live (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (by rw [bufBlk, ite_eq_right (by omega)]; exact List.mem_singleton_self _)))))).2.2.2.1
    simp only at h5
    omega
  · -- An empty key.
    have h0 : reg st.data .rdx = 0 := zero64 h1.hc.1
    have hs1 := (hH.leaf he h1 8 rfl).add (leaf_word h1 (o := 744) (.reg .r12) (by decide +kernel) hk.r12 (by decide))
    refine .done _ (.inl ⟨h1.pc, 1#64, 0#64, ⟨⟨σ, ctrl, t, ?_⟩, h1.hm.regs .rbx (.lit 1) rfl,
      (h1.hm.regs .rbp (.reg .rdx) rfl).trans h0, (h1.hm.regs .r14 (.reg .r14) rfl).trans hk.r14⟩⟩)
    show Hs rt S σ0 tb R m0 8 σ ctrl t (bufBlk 1#64 0 ++ _) _ _
    rw [show bufBlk 1#64 0 = [] from ite_eq_left rfl]
    exact hs1
  · obtain ⟨n, hn⟩ : ∃ n, (reg st.data .rdx).toNat = n := ⟨_, rfl⟩
    rw [hn] at hj
    have h0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ ne64 h1.hc.1 (BitVec.eq_of_toNat_eq (hn.trans h0))
    have hs1 := (hH.leaf he h1 0 rfl).add (leaf_word h1 (o := 744) (.reg .r12) (by decide +kernel) hk.r12 (by decide))
    have adi : reg st1.data .rdi = reg st.data .rdx := h1.hm.regs .rdi (.reg .rdx) rfl
    have asi : reg st1.data .rsi = 1#64 := h1.hm.regs .rsi (.lit 1) rfl
    have a15 : reg st1.data .r15 = p' + BitVec.ofNat 64 j := (h1.hm.regs .r15 (.reg .rax) rfl).trans hax
    have abp : reg st1.data .rbp = reg st.data .rdx := h1.hm.regs .rbp (.reg .rdx) rfl
    have a14 : reg st1.data .r14 = _ := (h1.hm.regs .r14 (.reg .r14) rfl).trans hk.r14
    have hcp := hs1.cr.callPre he hS
    refine Eventually.bind (Spec.apply (hal σ) h1.pc.1 ⟨hcp.1, by rw [adi, hn]; exact h0, by rw [asi]; exact ⟨0, rfl⟩,
      (by call_rule hcp.2.1)⟩) fun st2 ⟨g1, g2, ⟨σ', g3⟩, g4⟩ ↦ ?_
    have ef := Eff.of_allocated g3 g4
    rw [adi, hn] at ef
    have hs2 := hs1.call he hS ef g2 (.refl _) (fun _ h ↦ h.elim) (fun _ h ↦ h)
      (os := [744, 16, 248, 152, 200, 56, 64, 104]) rfl (by decide +kernel) fun _ _ _ _ h ↦ h
    have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := ef.post.1.1
    refine hs2.step (j := 2437) (ex' := (744, P.fin) :: (16, c') :: (248, p') :: P.ex) hp w2430 he hS1
      [(gotAddr "memcpy", 8)] (g1.trans h1.pc.2) (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
        rw [List.mem_singleton] at hr; subst hr
        exact slot_win he.pre hs2.cr.body.at_ hlm) ⟨rfl, trivial⟩ (fun w hw ↦ by
        rw [List.mem_singleton] at hw; subst hw
        exact slot_known hs2.cr.body.at_ hlm) trivial trivial [(0, 0, 8), (0, 48, 56)] (by decide +kernel) rfl
      (fun _ h ↦ h) (os := [744, 16, 248, 152, 200, 56, 64, 104]) rfl (by decide +kernel)
      ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
    · exact (e2596_run hp he hS1 ((hs2.leaf he h3 8 rfl).sub (ex' := []) fun _ h ↦ nomatch h)
        ((h3.hm.regs .r12 _ rfl).trans ((hcs .r12 rfl).trans (h1.hm.regs .r12 (.lit 1) rfl))) h3.pc).mono
        fun _ ↦ .inr
    · have hax0 : reg st2.data .rax ≠ 0 := ne64 h3.hc.1
      rw [ite_eq_right hax0] at hs2 h3
      have hs3 := hs2.leaf he h3 0 rfl
      have bdi : reg st3.data .rdi = reg st2.data .rax := h3.hm.regs .rdi (.reg .rax) rfl
      have bsi : reg st3.data .rsi = p' + BitVec.ofNat 64 j :=
        (h3.hm.regs .rsi (.reg .r15) rfl).trans ((hcs .r15 rfl).trans a15)
      have bdx : reg st3.data .rdx = reg st.data .rdx :=
        (h3.hm.regs .rdx (.reg .rbp) rfl).trans ((hcs .rbp rfl).trans abp)
      -- The two blocks.
      have hc0 : c'.toNat ≠ 0 := by omega
      have hbf : bufBlk p' c'.toNat = [(p', c'.toNat)] := ite_eq_right hc0
      have hP : (strB t t.fullList ++ (setBlk ctrl t ++ ([(reg st2.data .rax, n)] ++ (bufBlk p' c'.toNat ++ P.L)))).Perm
          ((reg st2.data .rax, n) :: (p', c'.toNat) :: (strB t t.fullList ++ (setBlk ctrl t ++ P.L))) := by
        rw [hbf]
        show List.Perm _ ([(reg st2.data .rax, n), (p', c'.toNat)] ++ _)
        exact ((List.perm_append_comm_assoc (setBlk ctrl t) [(reg st2.data .rax, n), (p', c'.toNat)] P.L).append_left
          _).trans (List.perm_append_comm_assoc _ _ _)
      have md : (reg st2.data .rax, n) ∈ strB t t.fullList ++ (setBlk ctrl t ++
          ([(reg st2.data .rax, n)] ++ (bufBlk p' c'.toNat ++ P.L))) := hP.mem_iff.mpr List.mem_cons_self
      have ms : (p', c'.toNat) ∈ strB t t.fullList ++ (setBlk ctrl t ++
          ([(reg st2.data .rax, n)] ++ (bufBlk p' c'.toNat ++ P.L))) :=
        hP.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
      have rd := hs3.cr.blkRd md
      have rs := hs3.cr.blkRd ms
      have rs' := rs.sub (o := j) (k := n) hj (by have := c'.isLt; omega)
      have hcp3 := hs3.cr.callPre he hS
      have hap : Apart (reg st2.data .rax) n (p' + BitVec.ofNat 64 j) n := by
        have h4 := blk_disj hs3.cr hP List.mem_cons_self
        have h5 : NoWrap p' c'.toNat := rs.2
        unfold NoWrap at h5
        unfold Apart at h4 ⊢
        simp only at h4
        rw [toNat_add_of_lt (by omega)]
        omega
      have offF : ∀ {q : BitVec 64}, InRange (reg st2.data .rax) n q → ¬ scratchRet m0 S q := fun hq hs ↦
        zone_off_stack he.pre no_blk hs (hs3.cr.body.zone _ ⟨_, md, hq⟩)
      have hret : Apart (reg st2.data .rax) n (rspOf st3.data) 8 := by
        rw [hs3.cr.rsp0]
        refine apart_of_off h0 (by decide) rd.2 ?_ fun o ho hq ↦ ?_
        · have h4 : NoWrap _ (fsz + 8) := fr_noWrap he.stk hS1
          unfold NoWrap at h4 ⊢
          omega
        · obtain ⟨o', ho', e⟩ := inRange_off hq
          exact offF (inRange_at rd.2 ho) (e ▸ frame_scr he.stk hS1 (by omega))
      refine Eventually.bind (Spec.apply hmc h3.pc.1 ⟨by
        unfold MemcpyPre
        simp only [bdi, bsi, bdx, hn]
        exact ⟨stackOk_down he.stk (hs3.cr.body.stack he.pre no_blk) hs3.cr.rsp0 (by omega), rd.1, rs'.1, rd.2, rs'.2, hap, hret⟩,
        hcp3.1.1, .of_rt (by call_rule hcp3.2.1) hcp3.1 fun q hq ↦ by
          rw [bdi, bdx, hn] at hq
          obtain ⟨o, ho, rfl⟩ := inRange_off hq
          exact hs3.cr.body.at_.2.1.1 _ (hs3.cr.body.mem_live md) o ho⟩) fun st4 ⟨g5, g6, g7, g8⟩ ↦ ?_
      obtain ⟨g9, g10⟩ := memcpy_same g7
      rw [bdi, bdx, hn] at g10
      have hs4 := hs3.call he hS (eff_fill hs3.cr he hS md g9 g10 g8) g6 (.refl _)
        (fun q hq ↦ .inr ⟨_, List.mem_cons_self, hq⟩) (fun _ h ↦ h)
        (os := [744, 16, 248, 152, 200, 56, 64, 104]) rfl (by decide +kernel) fun o ho d hd hq ↦ offF hq
          (frame_scr he.stk hS1 (by
            have h4 : ∀ o ∈ offs [744, 16, 248, 152, 200, 56, 64, 104], o ≤ 832 := by decide +kernel
            have := h4 o ho
            omega))
      refine hs4.step (j := 0) (ex' := (744, P.fin) :: (16, c') :: (248, p') :: P.ex) hp w2437 he hS1 []
        (g5.trans h3.pc.2) (by decide +kernel) rfl ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h)
        trivial trivial [] (by decide +kernel) rfl (fun _ h ↦ h) (os := [744, 16, 248, 152, 200, 56, 64, 104]) rfl
        (by decide +kernel) ⟨fun st5 h5 ↦ ?_, trivial⟩
      refine .done _ (.inl ⟨h5.pc, reg st2.data .rax, reg st.data .rdx, ⟨⟨σ', ctrl, t, ?_⟩,
        (h5.hm.regs .rbx (.reg .rbx) rfl).trans ((g9.1 .rbx rfl).trans (h3.hm.regs .rbx (.reg .rax) rfl)),
        (h5.hm.regs .rbp (.reg .rbp) rfl).trans ((g9.1 .rbp rfl).trans ((h3.hm.regs .rbp (.reg .rbp) rfl).trans
          ((hcs .rbp rfl).trans abp))),
        (h5.hm.regs .r14 (.reg .r14) rfl).trans ((g9.1 .r14 rfl).trans ((h3.hm.regs .r14 (.reg .r14) rfl).trans
          ((hcs .r14 rfl).trans a14)))⟩⟩)
      show Hs rt S σ0 tb R m0 8 σ' ctrl t (bufBlk _ (reg st.data .rdx).toNat ++ _) _ _
      rw [hn, show bufBlk (reg st2.data .rax) n = [(reg st2.data .rax, n)] from ite_eq_right (by omega)]
      exact hs4.leaf he h5 8 rfl

end

end

end ProverAsm.Runtime.Topo.PerfCores.Siblings
