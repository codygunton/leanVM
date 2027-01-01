import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Words
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: the reads copied, one or four at a time (x86-64)

The last words of the buffer are the run's unconstrained reads, each a `u32` in a word of its own. `CopyAt j`: the first `j` of them are written.

- `Now.copyOnes`: one read after the other (326 to 332);
- `Now.copyFours`: four at a time (340 to 352);
- `Now.copyTail`: both, from the place 319 (to 352).
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Blk Within within_add and_self_eq0 loadW apart_of_off)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call entryFrame)

section
variable [Host] {c : Call}

/-- `n` bytes of an area, read by a block. -/
theorem load_areaN (m : MachineData) {rest : List Blk} {r : Nat} {b : Blk} (h : rest[r]? = some b) (o n : Nat) : (En c m rest).load (r + 1) o n = BitVec.ofNat 64 (wordOf m.dmem (b.1 + BitVec.ofNat 64 o) n) := by
  rw [loadW, Env.base_ofMachine m ((c.base, 976) :: rest) (fun _ ↦ 0) 0 (r := r + 1) h]
  rfl

/-- **The reads**: `nr` of them at `ub`, in a buffer for `ucap`, and the words `w` that are written for them from word `T`. -/
structure ReadsIn (c : Call) (d : DataMem) (all : List Blk) (ub : BitVec 64) (nr ucap T : Nat) (w : Nat → Nat) : Prop where
  le : nr ≤ ucap
  mem : nr ≠ 0 → (ub, 4 * ucap) ∈ all
  fit : T + nr ≤ c.cap
  val : ∀ x < nr, w (T + x) = wordOf d (ub + BitVec.ofNat 64 (4 * x)) 4

/-- **The state of the copy**, the first `j` reads written. -/
structure CopyAt (c : Call) (σ1 : RtState) (m1 : MachineData) (all : List Blk) (ub : BitVec 64) (nr T : Nat) (w : Nat → Nat) (σ : RtState) (j : Nat) (m : MachineData) : Prop where
  now : Now c σ1 m1 all (Xw c) [] σ m
  bw : Bw c m.dmem w (T + j)
  buf : wordOf m.dmem (c.base + BitVec.ofNat 64 8) 8 = c.buf.toNat
  r9 : m.regs.get64 .r9 = BitVec.ofNat 64 nr
  r10 : 3 + (m.regs.get64 .r10).toNat = T
  r14 : m.regs.get64 .r14 = ub

variable {σ σ1 : RtState} {m m1 m' : MachineData} {all : List Blk} {k : Nat} {st : MachineState} {R : MachineState → Prop} {ub : BitVec 64} {nr ucap T j : Nat} {w : Nat → Nat}

/-- A step that writes nothing and keeps the registers. -/
theorem CopyAt.keep (I : CopyAt c σ1 m1 all ub nr T w σ j m) (F : T + nr ≤ c.cap) (hj : j ≤ nr) (N : Now c σ1 m1 all (Xw c) [] σ m') (hs : SameOutside m.dmem m'.dmem fun _ ↦ False) (hk : ∀ r ∈ copyRegs, m'.regs.get64 r = m.regs.get64 r) : CopyAt c σ1 m1 all ub nr T w σ j m' where
  now := N
  bw := I.bw.keep (by omega) fun q _ ↦ hs q fun h ↦ h
  buf := (frm_keep hs fun _ _ h ↦ h).trans I.buf
  r9 := (hk .r9 (by simp)).trans I.r9
  r10 := by rw [hk .r10 (by simp)]; exact I.r10
  r14 := (hk .r14 (by simp)).trans I.r14

/-- **A step that writes the next `b` reads' words**, `rs` its regions, the window of the buffer the region `r`. -/
theorem CopyAt.write (hc : c.Legal) (I : CopyAt c σ1 m1 all ub nr T w σ j m) (F : T + nr ≤ c.cap) {b : Nat} (hj : j + b ≤ nr) (hb : 0 < b) (N : Now c σ1 m1 all (Xw c) [] σ m') {rest : List Blk} {r : Nat} (hr : ((c.base, 976) :: rest)[r]? = some (c.buf + BitVec.ofNat 64 (8 * (T + j)), 8 * b))
    (hs : SameOutside m.dmem m'.dmem fun q ↦ ∃ p ∈ [(r, 0, 8 * b)], ∃ b sz, ((c.base, 976) :: rest)[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)
    (hk : ∀ r ∈ copyRegs, m'.regs.get64 r = m.regs.get64 r) (hn : ∀ i < b, wordOf m'.dmem (c.buf + BitVec.ofNat 64 (8 * (T + j)) + BitVec.ofNat 64 (8 * i)) 8 = w (T + j + i)) : CopyAt c σ1 m1 all ub nr T w σ (j + b) m' := by
  have hq : ∀ q : BitVec 64, (∃ p ∈ [(r, 0, 8 * b)], ∃ b sz, ((c.base, 976) :: rest)[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) →
      InRange c.buf (8 * c.cap) q ∧ c.buf.toNat + 8 * (T + j) ≤ q.toNat ∧ q.toNat < c.buf.toNat + 8 * (T + j) + 8 * b := fun q ⟨p, hp, b', sz, hb', h1, h2⟩ ↦ by
    rw [List.mem_singleton] at hp
    subst hp
    rw [hr] at hb'
    cases hb'
    exact win_bw hc (by omega) hb h1 h2
  refine ⟨N, ?_, (frm_keep hs fun i hi h ↦ frm_buf hc (by omega) (hq _ h).1).trans I.buf, (hk .r9 (by simp)).trans I.r9, by rw [hk .r10 (by simp)]; exact I.r10, (hk .r14 (by simp)).trans I.r14⟩
  rw [← Nat.add_assoc]
  exact I.bw.ext hc (by omega) (hs.mono fun q h ↦ .inr (hq q h).2) hn

/-- **The regions of a copy** of the `b` reads from read `j`: their bytes, and the window of the buffer. -/
theorem CopyAt.areas (S : Start c σ1 m1 all (Xw c)) (W : ReadsIn c m1.dmem all ub nr ucap T w) (N : Now c σ1 m1 all (Xw c) [] σ m) {b : Nat} (hj : j + b ≤ nr) (hb : 0 < b) :
    (En c m [(ub + BitVec.ofNat 64 (4 * j), 4 * b), (c.buf + BitVec.ofNat 64 (8 * (T + j)), 8 * b)]).WF ∧ ∀ i < b, wordOf m.dmem (ub + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (4 * i)) 4 = w (T + j + i) := by
  have hle := W.le
  have hF := W.fit
  have hB := W.mem (by omega)
  have hnw := (S.pt.rt.2.1.2.2 _ (S.live _ hB)).2.1
  have hw : Within (ub + BitVec.ofNat 64 (4 * j)) (4 * b) ub (4 * ucap) := within_add hnw (by omega) (by omega)
  have a1 := N.blkArea S hB List.not_mem_nil hw (by omega)
  have a2 := N.win S (a := T + j) (b := b) (by omega) hb
  have ap : Apart (ub + BitVec.ofNat 64 (4 * j)) (4 * b) (c.buf + BitVec.ofNat 64 (8 * (T + j))) (8 * b) := apart_of_off a1.wrap a2.wrap (by omega) (by omega) fun i hi h ↦ S.off _ hB _ (hw.inRange hnw hi) (.inr (.inr (by
    obtain ⟨i', hi', e⟩ := ProverAsm.Runtime.range_exists h
    rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact buf_io (by omega))))
  refine ⟨N.pt.wf S.legal (fun x hx ↦ ?_) (List.pairwise_pair.mpr ap), fun i hi ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact a1
    · exact a2
  · rw [Nat.add_assoc, W.val (j + i) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * j + 4 * i = 4 * (j + i) by omega]
    exact N.blkWord S hB List.not_mem_nil (within_add hnw (by omega) (by decide))

theorem src_eval (rest : List Blk) (h14 : m.regs.get64 .r14 = ub) (hdx : m.regs.get64 .rdx = BitVec.ofNat 64 j) : srcA.eval (En c m rest) = ub + BitVec.ofNat 64 (4 * j) := by
  show BinOp.apply .add .W64 (m.regs.get64 .r14) (BinOp.apply .mul .W64 (m.regs.get64 .rdx) (BitVec.ofNat 64 4)) = _
  rw [h14, hdx, mul64, add64, Nat.mul_comm]

theorem dst_eval (rest : List Blk) {a : BitVec 64} (hax : m.regs.get64 .rax = a) (hdx : m.regs.get64 .rdx = BitVec.ofNat 64 j) : dstA.eval (En c m rest) = a + BitVec.ofNat 64 (8 * j) := by
  show BinOp.apply .add .W64 (m.regs.get64 .rax) (BinOp.apply .mul .W64 (m.regs.get64 .rdx) (BitVec.ofNat 64 8)) = _
  rw [hax, hdx, mul64, add64, Nat.mul_comm]

omit [Host] in
theorem dst_addr (T j : Nat) : c.buf + BitVec.ofNat 64 (8 * T) + BitVec.ofNat 64 (8 * j) = c.buf + BitVec.ofNat 64 (8 * (T + j)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

omit [Host] in
theorem sub1n {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) : BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n - 1) := Drop.sub1_ofNat h1 hn

/-- **One read after the other**: the `s` reads from read `j`. -/
theorem Now.copyOnes (S : Start c σ1 m1 all (Xw c)) (hp : Placed ec k) (W : ReadsIn c m1.dmem all ub nr ucap T w) (s : Nat) : ∀ (j : Nat) (st : MachineState), j + (s + 1) ≤ nr → CopyAt c σ1 m1 all ub nr T w σ j st.data → st.pc = Host.addrOf (k + 326) →
    st.data.regs.get64 .rax = c.buf + BitVec.ofNat 64 (8 * T) → st.data.regs.get64 .rdx = BitVec.ofNat 64 j → st.data.regs.get64 .rsi = BitVec.ofNat 64 (s + 1) →
    (∀ st', st'.pc = Host.addrOf (k + 332) → CopyAt c σ1 m1 all ub nr T w σ (j + (s + 1)) st'.data → st'.data.regs.get64 .rdx = BitVec.ofNat 64 (j + (s + 1)) → st'.data.regs.get64 .rcx = st.data.regs.get64 .rcx → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have hcap := hc.width
  have hfit := W.fit
  induction s with
  | zero => ?_
  | succ s ih => ?_
  all_goals
    intro j st hj I hpc hax hdx hsi cont
    obtain ⟨hwf, hval⟩ := CopyAt.areas S W I.now (j := j) (b := 1) (by omega) (by decide)
    have hm : Match (En c st.data [(ub + BitVec.ofNat 64 (4 * j), 4), (c.buf + BitVec.ofNat 64 (8 * (T + j)), 8)]) s1 st.data :=
      I.now.start (rest := [(ub + BitVec.ofNat 64 (4 * j), 4), (c.buf + BitVec.ofNat 64 (8 * (T + j)), 8)]) (sz := [4, 8]) (kr := []) (al := [(srcA, 1, 0), (dstA, 2, 0)]) rfl trivial
        ⟨(src_eval _ I.r14 hdx).trans (BitVec.add_zero _).symm, ((dst_eval _ hax hdx).trans (dst_addr T j)).trans (BitVec.add_zero _).symm, trivial⟩
    refine I.now.runW S hp v326 rfl (by decide) (fun p hp b sz hb q h1 h2 ↦ ?_) hwf hm hpc fun st1 S' x ⟨e', hmem, hdx', hsi', hk⟩ N1 hs1 hm1 hpc1 ↦ ?_
    · rw [List.mem_singleton] at hp
      subst hp
      cases hb
      exact .inr (.inr (win_bw hc (a := T + j) (b := 1) (by omega) (by decide) h1 h2).1)
    subst e'
    have hks := keepB_reg hk hm hm1
    have I1 : CopyAt c σ1 m1 all ub nr T w σ (j + 1) st1.data := by
      refine I.write hc hfit (b := 1) (by omega) (by decide) N1 (r := 2) rfl hs1 (fun r hr ↦ hks r (by simp only [copyRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) fun i hi ↦ ?_
      obtain rfl : i = 0 := by omega
      refine (word_written hm1 (r := 2) (o := 0) (b := c.buf + BitVec.ofNat 64 (8 * (T + j))) rfl (by decide) (v := .load 1 0 4) (by rw [hmem]; decide)).trans ?_
      show ((En c st.data [(ub + BitVec.ofNat 64 (4 * j), 4), (c.buf + BitVec.ofNat 64 (8 * (T + j)), 8)]).load 1 0 4).toNat = _
      rw [load_areaN st.data (r := 0) rfl, ← hval 0 (by decide), toNat_ofNat64 (Nat.lt_of_lt_of_le (wordOf_lt_pow _ _ 4) (by decide))]
    have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (j + 1) := by
      rw [hm1.regs _ _ hdx']
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
      rw [hdx, add64n]
    have hcx1 : st1.data.regs.get64 .rcx = st.data.regs.get64 .rcx := hks .rcx (by simp)
  · have hsv : BinOp.apply .sub .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = BitVec.ofNat 64 0 := by rw [hsi, sub1n (by omega) (by omega)]
    have hcond : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rsi) (.lit 1)) (.lit 0))).eval (En c st.data [(ub + BitVec.ofNat 64 (4 * j), 4), (c.buf + BitVec.ofNat 64 (8 * (T + j)), 8)]) = false := by
      show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
      rw [hsv, eq64]
      rfl
    simp only [PcOk, hcond, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact cont st1 hpc1 I1 hdx1 hcx1
  · have hsv : BinOp.apply .sub .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (s + 1) := by rw [hsi, sub1n (by omega) (by omega)]; rfl
    have hcond : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rsi) (.lit 1)) (.lit 0))).eval (En c st.data [(ub + BitVec.ofNat 64 (4 * j), 4), (c.buf + BitVec.ofNat 64 (8 * (T + j)), 8)]) = true := by
      show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
      rw [hsv, eq64, Bool.not_eq_true', decide_eq_false_iff_not, ofNat64_inj (by omega) (by decide)]
      omega
    simp only [PcOk, hcond, ↓reduceIte] at hpc1
    refine ih (j + 1) st1 (by omega) I1 (hpc1.trans (ec_label hp cLabels.2.2.1)) ((hks .rax (by simp)).trans hax) hdx1 ((hm1.regs _ _ hsi').trans hsv) fun st' h1 h2 h3 h4 ↦ cont st' h1 ?_ ?_ (h4.trans hcx1)
    · rwa [show j + (s + 1 + 1) = j + 1 + (s + 1) by omega]
    · rwa [show j + (s + 1 + 1) = j + 1 + (s + 1) by omega]

/-- **Four reads at a time**, from read `j` to the last. -/
theorem Now.copyFours (S : Start c σ1 m1 all (Xw c)) (hp : Placed ec k) (W : ReadsIn c m1.dmem all ub nr ucap T w) (s : Nat) : ∀ (j : Nat) (st : MachineState), j + 4 * (s + 1) = nr → CopyAt c σ1 m1 all ub nr T w σ j st.data → st.pc = Host.addrOf (k + 340) →
    st.data.regs.get64 .rax = c.buf + BitVec.ofNat 64 (8 * T) + BitVec.ofNat 64 24 → st.data.regs.get64 .rdx = BitVec.ofNat 64 j →
    (∀ st', st'.pc = Host.addrOf (k + 352) → CopyAt c σ1 m1 all ub nr T w σ nr st'.data → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have hcap := hc.width
  have hfit := W.fit
  induction s with
  | zero => ?_
  | succ s ih => ?_
  all_goals
    intro j st hj I hpc hax hdx cont
    obtain ⟨hwf, hval⟩ := CopyAt.areas S W I.now (j := j) (b := 4) (by omega) (by decide)
    have hm : Match (En c st.data [(ub + BitVec.ofNat 64 (4 * j), 16), (c.buf + BitVec.ofNat 64 (8 * (T + j)), 32)]) s4 st.data :=
      I.now.start (rest := [(ub + BitVec.ofNat 64 (4 * j), 16), (c.buf + BitVec.ofNat 64 (8 * (T + j)), 32)]) (sz := [16, 32]) (kr := []) (al := [(srcA, 1, 0), (dstA, 2, 24)]) rfl trivial
        ⟨(src_eval _ I.r14 hdx).trans (BitVec.add_zero _).symm, (dst_eval _ hax hdx).trans (by
          show _ = c.buf + BitVec.ofNat 64 (8 * (T + j)) + BitVec.ofNat 64 24
          rw [← dst_addr T j]
          show _ = c.buf + BitVec.ofNat 64 (8 * T) + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 24
          ac_rfl), trivial⟩
    refine I.now.runW S hp v340 rfl (by decide) (fun p hp b sz hb q h1 h2 ↦ ?_) hwf hm hpc fun st1 S' x ⟨e', hmem, hdx', hk⟩ N1 hs1 hm1 hpc1 ↦ ?_
    · rw [List.mem_singleton] at hp
      subst hp
      cases hb
      exact .inr (.inr (win_bw hc (a := T + j) (b := 4) (by omega) (by decide) h1 h2).1)
    subst e'
    have hks := keepB_reg hk hm hm1
    have hr : (En c st.data [(ub + BitVec.ofNat 64 (4 * j), 16), (c.buf + BitVec.ofNat 64 (8 * (T + j)), 32)]).regions[2]? = some (c.buf + BitVec.ofNat 64 (8 * (T + j)), 32) := rfl
    have hl : ∀ i < 4, ((En c st.data [(ub + BitVec.ofNat 64 (4 * j), 16), (c.buf + BitVec.ofNat 64 (8 * (T + j)), 32)]).load 1 (4 * i) 4).toNat = w (T + j + i) := fun i hi ↦ by
      rw [load_areaN st.data (r := 0) rfl, ← hval i hi, toNat_ofNat64 (Nat.lt_of_lt_of_le (wordOf_lt_pow _ _ 4) (by decide))]
    have I1 : CopyAt c σ1 m1 all ub nr T w σ (j + 4) st1.data := by
      refine I.write hc hfit (b := 4) (by omega) (by decide) N1 (r := 2) rfl hs1 (fun r hr ↦ hks r (by simp only [copyRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) fun i hi ↦ ?_
      match i, hi with
      | 0, _ => exact (word_written hm1 (r := 2) (o := 0) hr (by decide) (v := .load 1 0 4) (by rw [hmem]; decide)).trans (hl 0 (by decide))
      | 1, _ => exact (word_written hm1 (r := 2) (o := 8) hr (by decide) (v := .load 1 4 4) (by rw [hmem]; decide)).trans (hl 1 (by decide))
      | 2, _ => exact (word_written hm1 (r := 2) (o := 16) hr (by decide) (v := .load 1 8 4) (by rw [hmem]; decide)).trans (hl 2 (by decide))
      | 3, _ => exact (word_written hm1 (r := 2) (o := 24) hr (by decide) (v := .load 1 12 4) (by rw [hmem]; decide)).trans (hl 3 (by decide))
    have hinc : BinOp.apply .add .W64 (BitVec.ofNat 64 4) (st.data.regs.get64 .rdx) = BitVec.ofNat 64 (j + 4) := by rw [hdx, add64n, Nat.add_comm]
    have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (j + 4) := (hm1.regs _ _ hdx').trans hinc
    have hcond : (SBool.not (.cmp .eq .W64 (.reg .r9) (.bin .add .W64 (.lit 4) (.reg .rdx)))).eval (En c st.data [(ub + BitVec.ofNat 64 (4 * j), 16), (c.buf + BitVec.ofNat 64 (8 * (T + j)), 32)]) = !decide (nr = j + 4) := by
      show (!CmpOp.apply .eq .W64 (st.data.regs.get64 .r9) (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (st.data.regs.get64 .rdx))) = _
      rw [I.r9, hinc, eq64]
      congr 1
      exact decide_eq_decide.mpr (ofNat64_inj (by omega) (by omega))
  · simp only [PcOk, hcond, show nr = j + 4 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact cont st1 hpc1 (show nr = j + 4 by omega ▸ I1)
  · simp only [PcOk, hcond, show ¬ nr = j + 4 by omega, decide_false, Bool.not_false, ↓reduceIte] at hpc1
    exact ih (j + 4) st1 (by omega) I1 (hpc1.trans (ec_label hp cLabels.2.2.2.2.1)) ((hks .rax (by simp)).trans hax) hdx1 cont

end

/-! ## The rest of the reads -/

theorem andHi {n s t : Nat} (h : n < 2 ^ (s + t)) : n &&& ((2 ^ t - 1) * 2 ^ s) = 2 ^ s * (n / 2 ^ s) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.mul_comm (2 ^ s), Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h1 : s ≤ i
  · simp only [h1, decide_true, Bool.true_and, Nat.sub_add_cancel h1]
    by_cases h2 : i - s < t
    · simp [h2]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp [h1]

theorem and64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BinOp.apply .and .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a &&& b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat64 ha, toNat_ofNat64 hb, toNat_ofNat64 (lt_of_le_of_lt Nat.and_le_left ha)]

theorem and3 {n : Nat} (h : n < 2 ^ 64) : BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (n % 4) := by
  rw [and64 n 3 h (by decide), show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

section
variable [Host] {c : Call} {σ σ1 : RtState} {m m1 m' : MachineData} {all : List Blk} {k : Nat} {st : MachineState} {R : MachineState → Prop} {ub : BitVec 64} {nr ucap T j : Nat} {w : Nat → Nat}

/-- **The last reads**, from read `j`, a multiple of 4 (319 to 352). -/
theorem Now.copyTail (S : Start c σ1 m1 all (Xw c)) (hp : Placed ec k) (W : ReadsIn c m1.dmem all ub nr ucap T w) (hj : j < nr) (h4 : j % 4 = 0) (I : CopyAt c σ1 m1 all ub nr T w σ j st.data) (hpc : st.pc = Host.addrOf (k + 319))
    (hax : st.data.regs.get64 .rax = c.buf + BitVec.ofNat 64 (8 * T)) (hcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 j)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 352) → CopyAt c σ1 m1 all ub nr T w σ nr st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have hcap := hc.width
  have hfit := W.fit
  -- After the first loop (332).
  have tail : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 332) → CopyAt c σ1 m1 all ub nr T w σ (j + nr % 4) st2.data → st2.data.regs.get64 .rdx = BitVec.ofNat 64 (j + nr % 4) → st2.data.regs.get64 .rcx = BitVec.ofNat 64 j →
      Eventually (step1 Host.exe) R st2 := fun st2 hpc2 I2 hdx2 hcx2 ↦ by
    have hle : j + nr % 4 ≤ nr := by omega
    refine I2.now.runW S hp v332 rfl (by decide) noWrites (I2.now.wf0 S) I2.now.start0 hpc2 fun st3 S' x ⟨e', hk⟩ N3 hs3 hm3 hpc3 ↦ ?_
    subst e'
    have hks := keepB_reg hk I2.now.start0 hm3
    have hs3 := noWrite_same hs3
    have I3 := I2.keep hfit hle N3 hs3 fun r hr ↦ hks r (List.mem_cons_of_mem _ hr)
    have hsub : BinOp.apply .sub .W64 (st2.data.regs.get64 .rcx) (st2.data.regs.get64 .r9) = BitVec.ofNat 64 (2 ^ 64 - (nr - j)) := by
      rw [hcx2, I2.r9]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, toNat_ofNat64 (by omega), toNat_ofNat64 (by omega), toNat_ofNat64 (by omega)]
      change (2 ^ 64 - nr + j) % 2 ^ 64 = 2 ^ 64 - (nr - j)
      omega
    have hcond : (SBool.and (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r9)) (.lit 18446744073709551612))) (.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r9)) (.lit 18446744073709551612)))).eval (En c st2.data []) = decide (nr - j < 4) := by
      show (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (st2.data.regs.get64 .rcx) (st2.data.regs.get64 .r9)) (BitVec.ofNat 64 18446744073709551612) && !CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st2.data.regs.get64 .rcx) (st2.data.regs.get64 .r9)) (BitVec.ofNat 64 18446744073709551612)) = _
      rw [hsub, ult64, eq64, toNat_ofNat64 (by omega), toNat_ofNat64 (by decide), decide_eq_decide.mpr (ofNat64_inj (by omega) (by decide)), ← decide_not, ← decide_not, ← Bool.decide_and]
      exact decide_eq_decide.mpr (by omega)
    simp only [PcOk, hcond] at hpc3
    by_cases h1 : nr - j < 4
    · simp only [h1, decide_true, ↓reduceIte] at hpc3
      have e : j + nr % 4 = nr := by omega
      rw [e] at I3
      exact cont st3 (hpc3.trans (ec_label hp vLabels.2.2.2)) I3
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
      refine N3.runW S hp v336 rfl (by decide) noWrites (N3.wf0 S) N3.start0 hpc3 fun st4 S4 x ⟨e', hax4, hk4⟩ N4 hs4 hm4 hpc4 ↦ ?_
      subst e'
      have hks4 := keepB_reg hk4 N3.start0 hm4
      have I4 := I3.keep hfit hle N4 (noWrite_same hs4) fun r hr ↦ hks4 r (List.mem_cons_of_mem _ hr)
      refine Now.copyFours S hp W ((nr - (j + nr % 4)) / 4 - 1) (j + nr % 4) st4 (by omega) I4 hpc4 ?_ ((hks4 .rdx (by simp)).trans ((hks .rdx (by simp)).trans hdx2)) cont
      rw [hm4.regs _ _ hax4]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (BinOp.apply .add .W64 ((En c st3.data []).load 0 8 8) (BinOp.apply .mul .W64 (st3.data.regs.get64 .r10) (BitVec.ofNat 64 8))) = _
      have e10 : st3.data.regs.get64 .r10 = BitVec.ofNat 64 (T - 3) := by rw [← I3.r10, Nat.add_sub_cancel_left, ofNat_toNat']
      have h3 := I3.r10
      rw [load_frm, I3.buf, ofNat_toNat', e10, mul64, add64, add64, BitVec.add_comm, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
      omega
  refine I.now.runW S hp v319 rfl (by decide) noWrites (I.now.wf0 S) I.now.start0 hpc fun st1 S' x ⟨e', hdx, hsi, hk⟩ N1 hs1 hm1 hpc1 ↦ ?_
  subst e'
  have hks := keepB_reg hk I.now.start0 hm1
  have I1 := I.keep hfit (by omega) N1 (noWrite_same hs1) fun r hr ↦ hks r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have hand : BinOp.apply .and .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (nr % 4) := by rw [I.r9, and3 (by omega)]
  have hcond : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r9) (.lit 3)) (.lit 0)).eval (En c st.data []) = decide (nr % 4 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 0) = _
    rw [hand, eq64]
    exact decide_eq_decide.mpr (ofNat64_inj (by omega) (by decide))
  have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 j := (hm1.regs _ _ hdx).trans hcx
  have hcx1 : st1.data.regs.get64 .rcx = BitVec.ofNat 64 j := (hks .rcx (by simp)).trans hcx
  simp only [PcOk, hcond] at hpc1
  by_cases h0 : nr % 4 = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1
    rw [h0, Nat.add_zero] at tail
    exact tail st1 (hpc1.trans (ec_label hp cLabels.2.2.2.1)) I1 hdx1 hcx1
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    refine N1.runW S hp v324 rfl (by decide) noWrites (N1.wf0 S) N1.start0 hpc1 fun st2 S2 x ⟨e', hdx2, hk2⟩ N2 hs2 hm2 hpc2 ↦ ?_
    subst e'
    have hks2 := keepB_reg hk2 N1.start0 hm2
    have I2 := I1.keep hfit (by omega) N2 (noWrite_same hs2) fun r hr ↦ hks2 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
    have e : nr % 4 - 1 + 1 = nr % 4 := by omega
    refine Now.copyOnes S hp W (nr % 4 - 1) j st2 (by omega) I2 hpc2 ((hks2 .rax (by simp)).trans ((hks .rax (by simp)).trans hax)) ((hm2.regs _ _ hdx2).trans hcx1)
      ((hks2 .rsi (by simp)).trans ((hm1.regs _ _ hsi).trans (by rw [e]; exact hand))) fun st3 h1 h2 h3 h5 ↦ ?_
    rw [e] at h2 h3
    exact tail st3 h1 h2 h3 (h5.trans ((hks2 .rcx (by simp)).trans hcx1))

end

#guard_axioms Now.copyTail

end ProverX64V3Clmul.Shim.ExecuteExit
