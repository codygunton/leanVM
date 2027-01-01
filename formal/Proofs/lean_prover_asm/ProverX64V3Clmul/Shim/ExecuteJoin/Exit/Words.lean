import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.WordsRuns
import ProverX64V3Clmul.KeccakGkr.IntoPcsProof
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: the run's words in the output's buffer (x86-64)

- `Bw`: the first words of the buffer. `Bw.ext`: a step that writes the next ones;
- `Now.length`: the number of the words, in the output, and the comparison with the buffer's size (120);
- `Now.header`: the first three words (253 to 266);
- `Now.cells`: three words for each cell of the memory (266 to 297).
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.ProveExec.Sites
open ProverX64V3Clmul.Shim.Drop (Blk Within notin_of_pfx within_add and_self_eq0 wordOf_eq_of)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call entryFrame)
open ProverX64V3Clmul.Execute.Word (pageOf entryOf cellOf wordBytes)

/-! ## Arithmetic -/

theorem ult64 (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  rw [CmpOp.apply, low_W64, low_W64]
  rfl

theorem mul64 (a b : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul]

theorem add64n (a b : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  rw [add64, ← BitVec.ofNat_add]

theorem toNat_ofNat64 {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem addC_false {a b : Nat} (h : a + b < 2 ^ 64) : CmpOp.apply .addC .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  rw [CmpOp.apply, low_W64, low_W64, ← BitVec.ofNat_add]
  show (((BitVec.ofNat 64 (a + b)).toNat : Int) != ((BitVec.ofNat 64 a).toNat : Int) + ((BitVec.ofNat 64 b).toNat : Int)) = false
  rw [toNat_ofNat64 h, toNat_ofNat64 (by omega), toNat_ofNat64 (by omega)]
  simp

/-- **The division by 3**, as the compiler writes it. -/
theorem third {l : Nat} (h : 3 * l < 2 ^ 64) : BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 (3 * l)) (BitVec.ofNat 64 12297829382473034411)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 l := by
  have h1 : BinOp.apply .mulhi .W64 (BitVec.ofNat 64 (3 * l)) (BitVec.ofNat 64 12297829382473034411) = BitVec.ofNat 64 (2 * l) := by
    show ext .W64 (BitVec.ofInt 64 ((((low .W64 (BitVec.ofNat 64 (3 * l))).toNat : Int) * ((low .W64 (BitVec.ofNat 64 12297829382473034411)).toNat : Int)) >>> (64 : Nat))) = _
    rw [low_W64, low_W64, ext_W64, toNat_ofNat64 h, toNat_ofNat64 (by decide), ← Int.natCast_mul, Int.shiftRight_eq_div_pow, ← Int.natCast_ediv, BitVec.ofInt_natCast]
    congr 1
    omega
  rw [h1]
  show ext .W64 ((low .W64 (BitVec.ofNat 64 (2 * l))).ushiftRight (shiftCount .W64 (BitVec.ofNat 64 1))) = _
  rw [low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 1) = 1 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, toNat_ofNat64 (by omega), toNat_ofNat64 (by omega), Nat.shiftRight_eq_div_pow]
  omega

/-- **A word that a block writes.** -/
theorem word_written [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o sz : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, sz)) (ho : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) : wordOf m.dmem (b + BitVec.ofNat 64 o) 8 = (v.eval env).toNat :=
  (LibcWitness.wordAt_of_byteOf (hm.bytesAt_write hb ho hw)).2

/-! ## The words of the buffer -/

/-- **The first `n` words of the output's buffer** are those of `w`. -/
def Bw (c : Call) (d : DataMem) (w : Nat → Nat) (n : Nat) : Prop := ∀ i < n, wordOf d (c.buf + BitVec.ofNat 64 (8 * i)) 8 = w i

section
variable [Host] {c : Call}

theorem buf_wrap (hc : c.Legal) (h : c.cap ≠ 0) : NoWrap c.buf (8 * c.cap) := (hc.output.2.2.2.2 h).2.2.2

omit [Host] in
theorem buf_io {i : Nat} (h : i < 8 * c.cap) : InRange c.buf (8 * c.cap) (c.buf + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add h

theorem buf_toNat (hc : c.Legal) {i : Nat} (h : i < 8 * c.cap) : (c.buf + BitVec.ofNat 64 i).toNat = c.buf.toNat + i := by
  have := buf_wrap hc (by omega)
  unfold NoWrap at this
  exact toNat_add_of_lt (by omega)

/-- **A step that writes the next `b` words**, and no other byte of the buffer. -/
theorem Bw.ext (hc : c.Legal) {d d' : DataMem} {w : Nat → Nat} {a b : Nat} (h : Bw c d w a) (hab : a + b ≤ c.cap) (hs : SameOutside d d' fun q ↦ ¬ InRange c.buf (8 * c.cap) q ∨ (c.buf.toNat + 8 * a ≤ q.toNat ∧ q.toNat < c.buf.toNat + 8 * a + 8 * b))
    (hn : ∀ i < b, wordOf d' (c.buf + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * i)) 8 = w (a + i)) : Bw c d' w (a + b) := fun i hi ↦ by
  by_cases h1 : i < a
  · rw [← h i h1]
    refine wordOf_eq_of fun j hj ↦ hs _ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h2 := buf_io (c := c) (i := 8 * i + j) (by omega)
    have h3 := buf_toNat hc (i := 8 * i + j) (by omega)
    rintro (h | h)
    · exact h h2
    · omega
  · have := hn (i - a) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * a + 8 * (i - a) = 8 * i by omega, show a + (i - a) = i by omega] at this
    exact this

omit [Host] in
/-- A step that writes no byte of the buffer. -/
theorem Bw.keep {d d' : DataMem} {w : Nat → Nat} {a : Nat} (h : Bw c d w a) (ha : a ≤ c.cap) (hs : ∀ q, InRange c.buf (8 * c.cap) q → d'.get? q = d.get? q) : Bw c d' w a := fun i hi ↦ by
  rw [← h i hi]
  refine wordOf_eq_of fun j hj ↦ hs _ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact buf_io (by omega)

variable {σ σ1 : RtState} {m m1 : MachineData} {all d : List Blk} {X : BitVec 64 → Prop} {k : Nat} {st : MachineState} {R : MachineState → Prop}

/-- A window of the buffer, as a region. -/
theorem Now.win (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) {a b : Nat} (h : a + b ≤ c.cap) (hb : 0 < b) : Area c m (c.buf + BitVec.ofNat 64 (8 * a), 8 * b) := by
  have hw := buf_wrap S.legal (by omega)
  refine N.ioArea S ?_ (by omega) fun i hi ↦ .inr ?_
  · unfold NoWrap at hw ⊢
    rw [buf_toNat S.legal (by omega)]
    omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact buf_io (by omega)

/-- The next part of a run that has given no block back starts where another ends. -/
theorem Now.next (N : Now c σ1 m1 (d ++ all) X d σ m) (S : Start c σ1 m1 (d ++ all) X) {X' : BitVec 64 → Prop} (hX : ∀ q, X' q → Obj c q) : Start c σ m all X' where
  legal := S.legal
  pt := N.pt
  nodup := (List.nodup_append.mp S.nodup).2.1
  live := fun _ hb ↦ N.mem S (List.mem_append_right _ hb) (notin_of_pfx List.prefix_rfl S.nodup hb)
  off := fun b hb ↦ S.off b (List.mem_append_right _ hb)
  io := hX

/-! ## The number of the words -/

/-- The output's `length`. -/
def OutLen (c : Call) (q : BitVec 64) : Prop := InRange (reg c.m .rsi + 16#64) 8 q

theorem outLen_toNat (hc : c.Legal) {q : BitVec 64} : OutLen c q ↔ (reg c.m .rsi).toNat + 16 ≤ q.toNat ∧ q.toNat < (reg c.m .rsi).toNat + 24 := by
  have h := hc.outWrap
  unfold NoWrap at h
  unfold OutLen
  rw [inRange_num (toNat_add_of_lt (i := 16) (by omega)) (by omega)]

theorem out_toNat (hc : c.Legal) {q : BitVec 64} : InRange (reg c.m .rsi) 32 q ↔ (reg c.m .rsi).toNat ≤ q.toNat ∧ q.toNat < (reg c.m .rsi).toNat + 32 := by
  have h := hc.outWrap
  exact Runtime.inRange_iff (by unfold NoWrap at h; omega)

theorem outLen_obj (hc : c.Legal) : ∀ q, OutLen c q → Obj c q := fun q h ↦ .inr (.inl (by rw [out_toNat hc]; rw [outLen_toNat hc] at h; omega))

/-- **The output in the frame and in memory**: its address at 16(%rsp), its buffer and capacity. -/
structure OutIn (c : Call) (d : DataMem) : Prop where
  ptr : wordOf d (c.base + BitVec.ofNat 64 16) 8 = (reg c.m .rsi).toNat
  buf : wordOf d (reg c.m .rsi + BitVec.ofNat 64 0) 8 = c.buf.toNat
  cap : wordOf d (reg c.m .rsi + BitVec.ofNat 64 8) 8 = c.cap

/-- **The number of the words** (120 to 130 or 253): it is written in the output. -/
theorem Now.length (S : Start c σ1 m1 all (OutLen c)) (hp : Placed ec k) (O : OutIn c m1.dmem) {len nr : Nat} (hl : wordOf m1.dmem (c.base + BitVec.ofNat 64 384) 8 = len) (hr : wordOf m1.dmem (c.base + BitVec.ofNat 64 408) 8 = nr) (hlt : 3 + 3 * len + nr < 2 ^ 64)
    (N : Now c σ1 m1 all (OutLen c) d σ st.data) (hpc : st.pc = Host.addrOf (k + 120))
    (cont : ∀ st', st'.pc = (if 3 + 3 * len + nr ≤ c.cap then Host.addrOf (k + 253) else Host.addrOf (k + 130)) → Now c σ1 m1 all (OutLen c) d σ st'.data → wordOf st'.data.dmem (reg c.m .rsi + BitVec.ofNat 64 16) 8 = 3 + 3 * len + nr →
      st'.data.regs.get64 .rax = BitVec.ofNat 64 len → st'.data.regs.get64 .rcx = BitVec.ofNat 64 (3 + 3 * len + nr) → st'.data.regs.get64 .rdx = BitVec.ofNat 64 nr → st'.data.regs.get64 .rsi = BitVec.ofNat 64 (3 * len) → st'.data.regs.get64 .rdi = reg c.m .rsi →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have hX : ∀ o < 976, ¬ OutLen c (c.base + BitVec.ofNat 64 o) := fun o ho h ↦ io_stk hc (.inl (by rw [out_toNat hc]; rw [outLen_toNat hc] at h; omega)) (frm_obj hc ho)
  have hA : Area c st.data (reg c.m .rsi, 32) := N.ioArea S hc.outWrap (by decide) fun i hi ↦ .inl (ProverAsm.Runtime.inRange_add hi)
  have hwf : (En c st.data [(reg c.m .rsi, 32)]).WF := N.pt.wf hc (fun _ hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hA) (List.pairwise_singleton _ _)
  have h16 : (En c st.data [(reg c.m .rsi, 32)]).load 0 16 8 = reg c.m .rsi := by rw [N.frmLoad S hX _ (by decide), O.ptr, ofNat_toNat']
  have hm : Match (En c st.data [(reg c.m .rsi, 32)]) sO st.data := N.start (rest := [(reg c.m .rsi, 32)]) (sz := [32]) (kr := []) (al := [(.load 0 16 8, 1, 0)]) rfl trivial ⟨h16.trans (BitVec.add_zero _).symm, trivial⟩
  have l384 : (En c st.data [(reg c.m .rsi, 32)]).load 0 384 8 = BitVec.ofNat 64 len := by rw [N.frmLoad S hX _ (by decide), hl]
  have l408 : (En c st.data [(reg c.m .rsi, 32)]).load 0 408 8 = BitVec.ofNat 64 nr := by rw [N.frmLoad S hX _ (by decide), hr]
  have hcw : wordOf st.data.dmem (reg c.m .rsi + BitVec.ofNat 64 8) 8 = c.cap := by
    refine Eq.trans (wordOf_eq_of fun i hi ↦ N.out S (.inl ?_) fun h ↦ ?_) O.cap
    · show InRange _ _ (reg c.m .rsi + _ + _)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverAsm.Runtime.inRange_add (by omega)
    · have hw := hc.outWrap
      unfold NoWrap at hw
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, outLen_toNat hc, toNat_add_of_lt (by omega)] at h
      omega
  have hcap : (En c st.data [(reg c.m .rsi, 32)]).load 1 8 8 = BitVec.ofNat 64 c.cap := by rw [load_area st.data (rest := [(reg c.m .rsi, 32)]) (r := 0) rfl, hcw]
  have ht : (tri (.load 0 384 8)).eval (En c st.data [(reg c.m .rsi, 32)]) = BitVec.ofNat 64 (3 * len) := by
    show BinOp.apply .add .W64 ((En c st.data [(reg c.m .rsi, 32)]).load 0 384 8) (BinOp.apply .mul .W64 ((En c st.data [(reg c.m .rsi, 32)]).load 0 384 8) (BitVec.ofNat 64 2)) = _
    rw [l384, mul64, add64n]
    congr 1
    omega
  have hL : lenS.eval (En c st.data [(reg c.m .rsi, 32)]) = BitVec.ofNat 64 (3 + 3 * len + nr) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 3) (BinOp.apply .add .W64 ((En c st.data [(reg c.m .rsi, 32)]).load 0 408 8) ((tri (.load 0 384 8)).eval (En c st.data [(reg c.m .rsi, 32)]))) = _
    rw [l408, ht, add64n, add64n]
    congr 1
    omega
  refine N.run S hp v120 rfl (by decide) (fun p hp b sz hb q h1 h2 ↦ ?_) hwf hm hpc fun st1 S' x ⟨e', hmem, hax, hcx, hdx, hsi, hdi⟩ N1 hm1 hpc1 ↦ ?_
  · rw [List.mem_singleton] at hp
    subst hp
    cases hb
    exact .inr ((outLen_toNat hc).2 ⟨h1, h2⟩)
  subst e'
  have hw := hc.width
  have hcond : (SBool.or (.cmp .ult .W64 lenS (.load 1 8 8)) (.cmp .eq .W64 lenS (.load 1 8 8))).eval (En c st.data [(reg c.m .rsi, 32)]) = decide (3 + 3 * len + nr ≤ c.cap) := by
    show (CmpOp.apply .ult .W64 (lenS.eval (En c st.data [(reg c.m .rsi, 32)])) ((En c st.data [(reg c.m .rsi, 32)]).load 1 8 8) || CmpOp.apply .eq .W64 (lenS.eval (En c st.data [(reg c.m .rsi, 32)])) ((En c st.data [(reg c.m .rsi, 32)]).load 1 8 8)) = _
    rw [hL, hcap, ult64, eq64, toNat_ofNat64 hlt, toNat_ofNat64 (by omega), decide_eq_decide.mpr (ofNat64_inj hlt (by omega)), ← Bool.decide_or]
    exact decide_eq_decide.mpr (by omega)
  simp only [PcOk, hcond] at hpc1
  refine cont st1 ?_ N1 ?_ ((hm1.regs _ _ hax).trans l384) ((hm1.regs _ _ hcx).trans hL) ((hm1.regs _ _ hdx).trans l408) ((hm1.regs _ _ hsi).trans ht) ((hm1.regs _ _ hdi).trans h16)
  · rw [hpc1]
    by_cases h : 3 + 3 * len + nr ≤ c.cap
    · simp only [h, decide_true, ↓reduceIte]
      exact ec_label hp vLabels.1
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
  · refine (word_written hm1 (r := 1) (o := 16) (b := reg c.m .rsi) rfl (by decide) (v := lenS) (by rw [hmem]; decide)).trans ?_
    rw [hL, toNat_ofNat64 hlt]


omit [Host] in
/-- A block that writes nothing. -/
theorem noWrite_same {d d' : DataMem} {rs : List Blk} (h : SameOutside d d' fun q ↦ ∃ p ∈ ([] : List (Nat × Nat × Nat)), ∃ b sz, rs[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) : SameOutside d d' fun _ ↦ False :=
  h.mono fun _ ⟨_, hp, _⟩ ↦ absurd hp List.not_mem_nil

/-! ## The header -/

/-- **What the code writes for the words**: its own words in the frame, and the buffer. -/
def Xw (c : Call) (q : BitVec 64) : Prop := Loc c q ∨ InRange c.buf (8 * c.cap) q

theorem xw_obj (hc : c.Legal) : ∀ q, Xw c q → Obj c q := fun _ h ↦ h.elim (loc_obj hc) fun h ↦ .inr (.inr h)

/-- A byte of the frame is not in the buffer. -/
theorem frm_buf (hc : c.Legal) {o : Nat} (ho : o < 976) : ¬ InRange c.buf (8 * c.cap) (c.base + BitVec.ofNat 64 o) := fun h ↦ io_stk hc (.inr h) (frm_obj hc ho)

theorem xw_frm (hc : c.Legal) {o : Nat} (ho : 32 ≤ o ∧ o < 64 ∨ 88 ≤ o ∧ o < 976) : ¬ Xw c (c.base + BitVec.ofNat 64 o) := by
  rintro (h | h)
  · have := rsp_facts hc
    rw [loc_iff hc, frm_toNat hc (by omega) (.inl (by omega))] at h
    omega
  · exact frm_buf hc (by omega) h

theorem frm_loc (hc : c.Legal) {o : Nat} (ho : 8 ≤ o ∧ o < 32 ∨ 64 ≤ o ∧ o < 88) : Xw c (c.base + BitVec.ofNat 64 o) := by
  have := rsp_facts hc
  left
  rw [loc_iff hc, frm_toNat hc (by omega) (.inl (by omega))]
  omega

/-- A word of the frame that the steps of this part leave alone, read by a block. -/
theorem Now.xwLoad (N : Now c σ1 m1 all (Xw c) d σ m) (S : Start c σ1 m1 all (Xw c)) (rest : List Blk) {o : Nat} (ho : 32 ≤ o ∧ o + 8 ≤ 64 ∨ 88 ≤ o ∧ o + 8 ≤ 976) :
    (En c m rest).load 0 o 8 = BitVec.ofNat 64 (wordOf m1.dmem (c.base + BitVec.ofNat 64 o) 8) := by
  rw [load_frm, N.frmWord S (by omega) fun i hi ↦ xw_frm S.legal (by omega)]

/-- **The code's own words in the frame**: the buffer at 8(%rsp), `t` at 16(%rsp), the number of the reads at 24(%rsp). -/
structure Own3 (c : Call) (d : DataMem) (t nr : Nat) : Prop where
  buf : wordOf d (c.base + BitVec.ofNat 64 8) 8 = c.buf.toNat
  mid : wordOf d (c.base + BitVec.ofNat 64 16) 8 = t
  num : wordOf d (c.base + BitVec.ofNat 64 24) 8 = nr

omit [Host] in
theorem frm_keep {d d' : DataMem} {Q : BitVec 64 → Prop} {o n : Nat} (hs : SameOutside d d' Q) (h : ∀ i < n, ¬ Q (c.base + BitVec.ofNat 64 (o + i))) : wordOf d' (c.base + BitVec.ofNat 64 o) n = wordOf d (c.base + BitVec.ofNat 64 o) n :=
  wordOf_eq_of fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (h i hi)

omit [Host] in
theorem Own3.keep {d d' : DataMem} {Q : BitVec 64 → Prop} {t nr : Nat} (h : Own3 c d t nr) (hs : SameOutside d d' Q) (hQ : ∀ o, 8 ≤ o → o < 32 → ¬ Q (c.base + BitVec.ofNat 64 o)) : Own3 c d' t nr :=
  ⟨(frm_keep hs fun i hi ↦ hQ _ (by omega) (by omega)).trans h.buf, (frm_keep hs fun i hi ↦ hQ _ (by omega) (by omega)).trans h.mid, (frm_keep hs fun i hi ↦ hQ _ (by omega) (by omega)).trans h.num⟩

/-- What a write of the window of `b` words from word `a` changes. -/
theorem win_bw (hc : c.Legal) {a b : Nat} (h : a + b ≤ c.cap) (hb : 0 < b) {q : BitVec 64} (h1 : (c.buf + BitVec.ofNat 64 (8 * a)).toNat ≤ q.toNat) (h2 : q.toNat < (c.buf + BitVec.ofNat 64 (8 * a)).toNat + 8 * b) :
    InRange c.buf (8 * c.cap) q ∧ c.buf.toNat + 8 * a ≤ q.toNat ∧ q.toNat < c.buf.toNat + 8 * a + 8 * b := by
  rw [buf_toNat hc (by omega)] at h1 h2
  have hw := buf_wrap hc (by omega)
  refine ⟨(Runtime.inRange_iff (by unfold NoWrap at hw; omega)).2 (by omega), by omega, by omega⟩

/-- **The first three words** (253 to 266): the cycles, the memory's length, the number of the reads. -/
theorem Now.header (S : Start c σ1 m1 all (Xw c)) (hp : Placed ec k) {len nr cyc : Nat} (hout : wordOf m1.dmem (reg c.m .rsi + BitVec.ofNat 64 0) 8 = c.buf.toNat) (hcyc : wordOf m1.dmem (c.base + BitVec.ofNat 64 640) 8 = cyc)
    (hfit : 3 + 3 * len + nr ≤ c.cap) (N : Now c σ1 m1 all (Xw c) d σ st.data) (hpc : st.pc = Host.addrOf (k + 253)) (hax : st.data.regs.get64 .rax = BitVec.ofNat 64 len) (hcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (3 + 3 * len + nr))
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 nr) (hsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (3 * len)) (hdi : st.data.regs.get64 .rdi = reg c.m .rsi) {w : Nat → Nat} (w0 : w 0 = cyc) (w1 : w 1 = len) (w2 : w 2 = nr)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 266) → Now c σ1 m1 all (Xw c) d σ st'.data → wordOf st'.data.dmem (c.base + BitVec.ofNat 64 8) 8 = c.buf.toNat → wordOf st'.data.dmem (c.base + BitVec.ofNat 64 24) 8 = nr → Bw c st'.data.dmem w 3 →
      st'.data.regs.get64 .rsi = BitVec.ofNat 64 (3 * len) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have hcap := hc.width
  refine N.run S hp v253 rfl (by decide) noWrites (N.wf0 S) N.start0 hpc fun st1 S' x ⟨e', hk⟩ N1 hm1 hpc1 ↦ ?_
  subst e'
  have hks := keepB_reg hk N.start0 hm1
  have hb : (SBool.cmp .ult .W64 (.reg .rcx) (.lit 3)).eval (En c st.data []) = false := by
    show CmpOp.apply .ult .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 3) = _
    rw [hcx, ult64, toNat_ofNat64 (by omega), toNat_ofNat64 (by decide)]
    exact decide_eq_false (by omega)
  simp only [PcOk, hb, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hA : Area c st1.data (reg c.m .rsi, 32) := N1.ioArea S hc.outWrap (by decide) fun i hi ↦ .inl (ProverAsm.Runtime.inRange_add hi)
  have hW : Area c st1.data (c.buf, 24) := by
    have := N1.win S (a := 0) (b := 3) (by omega) (by decide)
    rwa [Nat.mul_zero, BitVec.add_zero] at this
  have hap : Apart (reg c.m .rsi) 32 c.buf 24 := Drop.apart_of_off hc.outWrap hW.wrap (by decide) (by decide) fun i hi h ↦ (hc.out _ (ProverAsm.Runtime.inRange_add hi)).1 (by
    obtain ⟨j, hj, e⟩ := ProverAsm.Runtime.range_exists h
    rw [e]
    exact buf_io (by omega))
  have hwf : (En c st1.data [(reg c.m .rsi, 32), (c.buf, 24)]).WF := N1.pt.wf hc (fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hA
    · exact hW) (List.pairwise_pair.mpr hap)
  have hob : wordOf st1.data.dmem (reg c.m .rsi + BitVec.ofNat 64 0) 8 = c.buf.toNat := by
    refine Eq.trans (wordOf_eq_of fun i hi ↦ ?_) hout
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h := ProverAsm.Runtime.inRange_add (a := reg c.m .rsi) (n := 32) (i := 0 + i) (by omega)
    refine N1.out S (.inl h) ?_
    rintro (h' | h')
    · refine io_stk hc (.inl h) ?_
      have := rsp_facts hc
      rw [loc_iff hc] at h'
      rw [stk_iff hc]
      omega
    · exact (hc.out _ h).1 h'
  have hl : (En c st1.data [(reg c.m .rsi, 32), (c.buf, 24)]).load 1 0 8 = c.buf := by rw [load_area st1.data (rest := [(reg c.m .rsi, 32), (c.buf, 24)]) (r := 0) rfl, hob, ofNat_toNat']
  have hdi1 : st1.data.regs.get64 .rdi = reg c.m .rsi := (hks .rdi (by simp)).trans hdi
  have hm : Match (En c st1.data [(reg c.m .rsi, 32), (c.buf, 24)]) sH st1.data :=
    N1.start (rest := [(reg c.m .rsi, 32), (c.buf, 24)]) (sz := [32, 24]) (kr := [(.rdi, .ptr 1 0)]) (al := [(.load 1 0 8, 2, 0)]) rfl ⟨hdi1.trans (BitVec.add_zero _).symm, trivial⟩ ⟨hl.trans (BitVec.add_zero _).symm, trivial⟩
  have hlim : ∀ p ∈ [(0, 8, 32), (2, 0, 24)], ∀ b sz, ((c.base, 976) :: [(reg c.m .rsi, 32), (c.buf, 24)])[p.1]? = some (b, sz) → ∀ q : BitVec 64, b.toNat + p.2.1 ≤ q.toNat → q.toNat < b.toNat + p.2.2 →
      (Loc c q ∧ ¬ InRange c.buf (8 * c.cap) q) ∨ (InRange c.buf (8 * c.cap) q ∧ c.buf.toNat + 8 * 0 ≤ q.toNat ∧ q.toNat < c.buf.toNat + 8 * 0 + 8 * 3) := fun p hp b sz hb q h1 h2 ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only at h1 h2
    · cases hb
      have h0 := rsp_facts hc
      have hbt := base_toNat hc
      refine .inl ⟨by rw [loc_iff hc]; omega, fun h ↦ io_stk hc (.inr h) (by rw [stk_iff hc]; omega)⟩
    · cases hb
      refine .inr (win_bw hc (a := 0) (b := 3) (by omega) (by decide) ?_ ?_) <;> rw [Nat.mul_zero, BitVec.add_zero] <;> omega
  refine N1.runW S hp v256 rfl (by decide) (fun p hp b sz hb q h1 h2 ↦ .inr ((hlim p hp b sz hb q h1 h2).imp And.left And.left)) hwf hm hpc1 fun st2 S2 x ⟨e', hmem, hk2⟩ N2 hsm hm2 hpc2 ↦ ?_
  subst e'
  have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (3 * len) := (hks .rsi (by simp)).trans hsi
  have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 nr := (hks .rdx (by simp)).trans hdx
  have hax1 : st1.data.regs.get64 .rax = BitVec.ofNat 64 len := (hks .rax (by simp)).trans hax
  have hnc : (SBool.cmp .addC .W64 (.reg .rdx) (.reg .rsi)).eval (En c st1.data [(reg c.m .rsi, 32), (c.buf, 24)]) = false := by
    show CmpOp.apply .addC .W64 (st1.data.regs.get64 .rdx) (st1.data.regs.get64 .rsi) = _
    rw [hdx1, hsi1]
    exact addC_false (by omega)
  simp only [PcOk, hnc, Bool.false_eq_true, ↓reduceIte] at hpc2
  refine cont st2 hpc2 N2 ?_ ?_ ?_ ((keepB_reg hk2 hm hm2 .rsi (by simp)).trans hsi1)
  · refine (word_written hm2 (r := 0) (o := 8) (b := c.base) rfl (by decide) (v := .load 1 0 8) (by rw [hmem]; decide)).trans ?_
    rw [show (Sym.load 1 0 8).eval (En c st1.data [(reg c.m .rsi, 32), (c.buf, 24)]) = c.buf from hl]
  · refine (word_written hm2 (r := 0) (o := 24) (b := c.base) rfl (by decide) (v := .reg .rdx) (by rw [hmem]; decide)).trans ?_
    rw [show (Sym.reg .rdx).eval (En c st1.data [(reg c.m .rsi, 32), (c.buf, 24)]) = BitVec.ofNat 64 nr from hdx1, toNat_ofNat64 (by omega)]
  · have h3 : ∀ i < 3, wordOf st2.data.dmem (c.buf + BitVec.ofNat 64 (8 * i)) 8 = w i := fun i hi ↦ by
      have hr : (En c st1.data [(reg c.m .rsi, 32), (c.buf, 24)]).regions[2]? = some (c.buf, 24) := rfl
      match i, hi with
      | 0, _ =>
        refine (word_written hm2 (r := 2) (o := 0) hr (by decide) (v := .load 0 640 8) (by rw [hmem]; decide)).trans ?_
        rw [show (Sym.load 0 640 8).eval (En c st1.data [(reg c.m .rsi, 32), (c.buf, 24)]) = _ from N1.xwLoad S _ (by omega), ofNat_word, hcyc, w0]
      | 1, _ =>
        refine (word_written hm2 (r := 2) (o := 8) hr (by decide) (v := .reg .rax) (by rw [hmem]; decide)).trans ?_
        rw [show (Sym.reg .rax).eval (En c st1.data [(reg c.m .rsi, 32), (c.buf, 24)]) = BitVec.ofNat 64 len from hax1, toNat_ofNat64 (by omega), w1]
      | 2, _ =>
        refine (word_written hm2 (r := 2) (o := 16) hr (by decide) (v := .reg .rdx) (by rw [hmem]; decide)).trans ?_
        rw [show (Sym.reg .rdx).eval (En c st1.data [(reg c.m .rsi, 32), (c.buf, 24)]) = BitVec.ofNat 64 nr from hdx1, toNat_ofNat64 (by omega), w2]
    exact h3


/-! ## The cells of the memory -/

/-- **The words of the cells in the pages**: `cv i t` is the word `t` of cell `i`, and 0 beyond the pages. -/
structure CellsIn (d : DataMem) (P : Nat) (pg : Nat → BitVec 64) (len : Nat) (cv : Nat → Nat → Nat) : Prop where
  ne : ∀ p < P, pg p ≠ 0
  inside : ∀ i < len, i / 65536 < P → ∀ t < 3, wordOf d (pg (i / 65536) + BitVec.ofNat 64 (32 * (i % 65536)) + BitVec.ofNat 64 (8 * t)) 8 = cv i t
  beyond : ∀ i < len, ¬ i / 65536 < P → ∀ t < 3, cv i t = 0

/-- `Now.start` with facts that bound values. -/
theorem Now.startB {all d : List Blk} {X : BitVec 64 → Prop} (N : Now c σ1 m1 all X d σ m) {rest : List Blk} {sz : List Nat} {kr : List (Reg64 × Sym)} {bd : List (Sym × Nat)} (hs : sz = rest.map (·.2)) (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (En c m rest)) kr)
    (hb : AllOf (fun p ↦ (p.1.eval (En c m rest)).toNat < p.2) bd) : Match (En c m rest) (init (976 :: sz) ((.rsp, .ptr 0 0) :: kr) [] bd []) m := by
  subst hs
  have hr : ∀ l : List Blk, RegionsOk (l.map (·.2)) l := fun l ↦ by
    induction l with
    | nil => trivial
    | cons _ _ ih => exact ⟨rfl, ih⟩
  exact match_ofMachine (regions := (c.base, 976) :: rest) (sregions := 976 :: rest.map (·.2)) (known := (.rsp, .ptr 0 0) :: kr) (labels := []) (bounds := bd) (aliases := []) ⟨rfl, hr rest⟩ ⟨N.pt.sp, hk⟩ trivial hb trivial

section
variable {kt kd kh kw : Nat} {pb : BitVec 64} {P pcap len nr : Nat} {pg : Nat → BitVec 64} {cv : Nat → Nat → Nat} {w : Nat → Nat}

/-- **What `Memory::word` reads for cell `i`.** -/
theorem cellOk (S : Start c σ1 m1 all (Xw c)) (G : Pages c m1.dmem pb P pcap pg) (C : CellsIn m1.dmem P pg len cv) (hB : P ≠ 0 → (pb, 8 * pcap) ∈ all) (hpgs : ∀ p < P, (pg p, 32 * 2 ^ 16) ∈ all) (N : Now c σ1 m1 all (Xw c) [] σ m) {i : Nat} (hi : i < 2 ^ 64)
    (hsi : reg m .rsi = pb) (hcx : reg m .rcx = BitVec.ofNat 64 i) (h : i / 65536 < P) : CellOk c (pg (i / 65536)) m := by
  have ep : pageOf m = i / 65536 := by unfold pageOf; rw [hcx, toNat_ofNat64 hi]
  have ee : entryOf m = pb + BitVec.ofNat 64 (8 * (i / 65536)) := by unfold entryOf; rw [hsi, ep]
  have ec' : cellOf (pg (i / 65536)) m = pg (i / 65536) + BitVec.ofNat 64 (32 * (i % 65536)) := by unfold cellOf; rw [hcx, toNat_ofNat64 hi]
  have hle := G.le
  have b1 := hB (by omega)
  have b2 := hpgs _ h
  have w1 : Within (pb + BitVec.ofNat 64 (8 * (i / 65536))) 8 pb (8 * pcap) := within_add (S.pt.rt.2.1.2.2 _ (S.live _ b1)).2.1 (by omega) (by decide)
  have w2 : Within (pg (i / 65536) + BitVec.ofNat 64 (32 * (i % 65536))) 24 (pg (i / 65536)) (32 * 2 ^ 16) := within_add (S.pt.rt.2.1.2.2 _ (S.live _ b2)).2.1 (by omega) (by decide)
  have a1 := N.blkArea S b1 List.not_mem_nil w1 (by decide)
  have a2 := N.blkArea S b2 List.not_mem_nil w2 (by decide)
  refine ⟨⟨by rw [ee]; exact a1.mapped, ?_⟩, by rw [ee]; exact a1.wrap, C.ne _ h, by rw [ec']; exact a2.mapped, by rw [ec']; exact a2.wrap, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [ee, N.blkWord S b1 List.not_mem_nil w1, G.page _ h]
  · rw [ee]
    exact S.off _ b1 _ (w1.inRange (S.pt.rt.2.1.2.2 _ (S.live _ b1)).2.1 hj)
  · rw [ec']
    exact S.off _ b2 _ (w2.inRange (S.pt.rt.2.1.2.2 _ (S.live _ b2)).2.1 hj)

/-- The words that `Memory::word` gives for cell `i`. -/
theorem wordBytes_cell (S : Start c σ1 m1 all (Xw c)) (C : CellsIn m1.dmem P pg len cv) (hpgs : ∀ p < P, (pg p, 32 * 2 ^ 16) ∈ all) (N : Now c σ1 m1 all (Xw c) [] σ m) {i : Nat} (hi : i < len) (hlt : i < 2 ^ 64) (hPlt : P < 2 ^ 64)
    (hdx : reg m .rdx = BitVec.ofNat 64 P) (hcx : reg m .rcx = BitVec.ofNat 64 i) {d' : DataMem} {a : BitVec 64} (h : BytesAt d' a (wordBytes (pg (i / 65536)) m)) {t : Nat} (ht : t < 3) : wordOf d' (a + BitVec.ofNat 64 (8 * t)) 8 = cv i t := by
  have ep : pageOf m = i / 65536 := by unfold pageOf; rw [hcx, toNat_ofNat64 hlt]
  have ec' : cellOf (pg (i / 65536)) m = pg (i / 65536) + BitVec.ofNat 64 (32 * (i % 65536)) := by unfold cellOf; rw [hcx, toNat_ofNat64 hlt]
  unfold wordBytes at h
  rw [ep, hdx, toNat_ofNat64 hPlt] at h
  by_cases h1 : i / 65536 < P
  · rw [ite_eq_left h1, ec'] at h
    have b2 := hpgs _ h1
    have hl := (S.pt.rt.2.1.2.2 _ (S.live _ b2)).2.1
    have w2 : Within (pg (i / 65536) + BitVec.ofNat 64 (32 * (i % 65536))) 24 (pg (i / 65536)) (32 * 2 ^ 16) := within_add hl (by omega) (by decide)
    have hmp := (N.blkArea S b2 List.not_mem_nil w2 (by decide)).mapped
    rw [← C.inside i hi h1 t ht]
    unfold wordOf
    refine congrArg List.sum (List.map_congr_left fun j hj ↦ ?_)
    rw [List.mem_range] at hj
    congr 3
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc (pg _ + _), ← BitVec.ofNat_add]
    have hj' : 8 * t + j < (NativeRustcX64.bytesOf m.dmem (pg (i / 65536) + BitVec.ofNat 64 (32 * (i % 65536))) 24).length := by simp [NativeRustcX64.bytesOf]; omega
    rw [h _ hj', ← N.blk S b2 List.not_mem_nil (w2.inRange hl (by omega : 8 * t + j < 24))]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hmp (8 * t + j) (by omega))
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    dsimp only at hb
    rw [hb, Option.getD_some]
  · rw [ite_eq_right h1] at h
    rw [C.beyond i hi h1 t ht]
    unfold wordOf
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (8 * t + j) (by rw [List.length_replicate]; omega), List.getElem_replicate]
    simp

/-- **The loop over the cells**, from cell `i` at 283 to 297. -/
theorem Now.cellLoop (S : Start c σ1 m1 all (Xw c)) (K : Codes k kt kd kh kw) (Z : Consts c σ1 m1 all) (G : Pages c m1.dmem pb P pcap pg) (C : CellsIn m1.dmem P pg len cv) (hB : P ≠ 0 → (pb, 8 * pcap) ∈ all) (hpgs : ∀ p < P, (pg p, 32 * 2 ^ 16) ∈ all)
    (hfit : 3 + 3 * len + nr ≤ c.cap) (hw : ∀ i < len, ∀ t < 3, w (3 + 3 * i + t) = cv i t) (N0 : Nat) : ∀ (i : Nat) (σ : RtState) (st : MachineState), len - i = N0 → i < len → Now c σ1 m1 all (Xw c) [] σ st.data → st.pc = Host.addrOf (k + 283) →
    Bw c st.data.dmem w (3 + 3 * i) → Own3 c st.data.dmem (3 * len) nr → st.data.regs.get64 .rbx = c.buf + BitVec.ofNat 64 (8 * (3 + 3 * i)) → st.data.regs.get64 .rbp = c.buf + BitVec.ofNat 64 (8 * (3 + 3 * len)) →
    st.data.regs.get64 .r12 = BitVec.ofNat 64 i → st.data.regs.get64 .r13 = c.base + BitVec.ofNat 64 64 → st.data.regs.get64 .r14 = pb → st.data.regs.get64 .r15 = BitVec.ofNat 64 P →
    (∀ st' σ', st'.pc = Host.addrOf (k + 297) → Now c σ1 m1 all (Xw c) [] σ' st'.data → Bw c st'.data.dmem w (3 + 3 * len) → Own3 c st'.data.dmem (3 * len) nr → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st := by
  induction N0 with
  | zero => intro i σ st h1 h2; omega
  | succ N0 ih =>
  intro i σ st hN hi N hpc hbw hown hbx hbp h12 h13 h14 h15 cont
  have hc := S.legal
  have hcap := hc.width
  have hp := K.entry
  have hPlt : P < 2 ^ 64 := by rw [← G.num]; exact Drop.wordOf8_lt _ _
  refine N.runW S hp v283 rfl (by decide) noWrites (N.wf0 S) N.start0 hpc fun st1 S' x ⟨e', hdi, hsi, hdx, hcx, hk⟩ N1 hs1 hm1 hpc1 ↦ ?_
  subst e'
  have hs1 := noWrite_same hs1
  have hks := keepB_reg hk N.start0 hm1
  have hsi1 : reg st1.data .rsi = pb := (hm1.regs _ _ hsi).trans h14
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 P := (hm1.regs _ _ hdx).trans h15
  have hcx1 : reg st1.data .rcx = BitVec.ofNat 64 i := (hm1.regs _ _ hcx).trans h12
  refine N1.word S K.word hp hpc1 ((hm1.regs _ _ hdi).trans h13) (fun q hq ↦ ?_) Z.zero Z.zeroWrap Z.zeroOff (pg := pg (i / 65536)) (fun h ↦ ?_) fun st2 hpc2 hr2 N2 hs2 hb2 ↦ ?_
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Runtime.range_exists hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frm_loc hc (by omega)
  · refine cellOk S G C hB hpgs N1 (by omega) hsi1 hcx1 ?_
    rwa [hdx1, toNat_ofNat64 hPlt, show pageOf st1.data = i / 65536 by unfold pageOf; rw [hcx1, toNat_ofNat64 (by omega)]] at h
  have hcell : ∀ t < 3, wordOf st2.data.dmem (c.base + BitVec.ofNat 64 (64 + 8 * t)) 8 = cv i t := fun t ht ↦ by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact wordBytes_cell S C hpgs N1 hi (by omega) hPlt hdx1 hcx1 hb2 ht
  have hown2 : Own3 c st2.data.dmem (3 * len) nr := (hown.keep hs1 fun _ _ _ h ↦ h).keep hs2 fun o h1 h2 h ↦ by
    rcases h with h | h
    · exact frm_low hc (by omega) h
    · obtain ⟨j, hj, e⟩ := ProverAsm.Runtime.range_exists h
      have h0 := rsp_facts hc
      have e := congrArg BitVec.toNat e
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, frm_toNat hc (by omega) (.inl (by omega)), frm_toNat hc (by omega) (.inl (by omega))] at e
      omega
  have hbw2 : Bw c st2.data.dmem w (3 + 3 * i) := (hbw.keep (by omega) fun q _ ↦ hs1 q fun h ↦ h).keep (by omega) fun q hq ↦ hs2 q fun h ↦ by
    rcases h with h | h
    · refine io_stk hc (.inr hq) ?_
      have h0 := rsp_facts hc
      rw [low_iff hc] at h
      rw [stk_iff hc]
      omega
    · obtain ⟨j, hj, rfl⟩ := ProverAsm.Runtime.range_exists h
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
      exact frm_buf hc (by omega) hq
  have hsv : ∀ r ∈ cellRegs, st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (saved_sub (by decide) hr2 r hr).trans (hks r hr)
  -- The three words.
  have hW := N2.win S (a := 3 + 3 * i) (b := 3) (by omega) (by decide)
  have hwf : (En c st2.data [(c.buf + BitVec.ofNat 64 (8 * (3 + 3 * i)), 24)]).WF := N2.pt.wf hc (fun _ hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hW) (List.pairwise_singleton _ _)
  have hal : (c.base).toNat % 16 = 0 := by rw [← N2.pt.rsp]; exact N2.pt.align hc
  have hm : Match (En c st2.data [(c.buf + BitVec.ofNat 64 (8 * (3 + 3 * i)), 24)]) sW st2.data :=
    N2.startB (rest := [(c.buf + BitVec.ofNat 64 (8 * (3 + 3 * i)), 24)]) (sz := [24]) (kr := [(.rbx, .ptr 1 0)]) (bd := [alignFact 0 16]) rfl ⟨((hsv .rbx (by simp)).trans hbx).trans (BitVec.add_zero _).symm, trivial⟩ ⟨Drop.align16 hal, trivial⟩
  refine N2.runW S hp v289 rfl (by decide) (fun p hp b sz hb q h1 h2 ↦ ?_) hwf hm hpc2 fun st3 S3 x ⟨e', hmem, hbx3, h123, hk3⟩ N3 hs3 hm3 hpc3 ↦ ?_
  · rw [List.mem_singleton] at hp
    subst hp
    cases hb
    exact .inr (.inr (win_bw hc (a := 3 + 3 * i) (b := 3) (by omega) (by decide) h1 h2).1)
  subst e'
  have hks3 := keepB_reg hk3 hm hm3
  have hown3 : Own3 c st3.data.dmem (3 * len) nr := hown2.keep hs3 fun o h1 h2 ⟨p, hp, b, sz, hb, h3, h4⟩ ↦ by
    rw [List.mem_singleton] at hp
    subst hp
    cases hb
    exact frm_buf hc (by omega) (win_bw hc (a := 3 + 3 * i) (b := 3) (by omega) (by decide) h3 h4).1
  have hr : (En c st2.data [(c.buf + BitVec.ofNat 64 (8 * (3 + 3 * i)), 24)]).regions[1]? = some (c.buf + BitVec.ofNat 64 (8 * (3 + 3 * i)), 24) := rfl
  have hl : ∀ t < 3, (En c st2.data [(c.buf + BitVec.ofNat 64 (8 * (3 + 3 * i)), 24)]).load 0 (64 + 8 * t) 8 = BitVec.ofNat 64 (cv i t) := fun t ht ↦ by rw [load_frm, hcell t ht]
  have hlt : ∀ t < 3, cv i t < 2 ^ 64 := fun t ht ↦ by rw [← hcell t ht]; exact Drop.wordOf8_lt _ _
  have hbw3 : Bw c st3.data.dmem w (3 + 3 * i + 3) := by
    refine hbw2.ext hc (by omega) (hs3.mono fun q ⟨p, hp, b, sz, hb, h3, h4⟩ ↦ ?_) fun t ht ↦ ?_
    · rw [List.mem_singleton] at hp
      subst hp
      cases hb
      exact .inr (win_bw hc (a := 3 + 3 * i) (b := 3) (by omega) (by decide) h3 h4).2
    · rw [hw i hi t ht]
      match t, ht with
      | 0, _ => exact (word_written hm3 (r := 1) (o := 0) hr (by decide) (v := .load 0 64 8) (by rw [hmem]; decide)).trans (by rw [show (Sym.load 0 64 8).eval _ = _ from hl 0 (by decide), toNat_ofNat64 (hlt 0 (by decide))])
      | 1, _ => exact (word_written hm3 (r := 1) (o := 8) hr (by decide) (v := .load 0 72 8) (by rw [hmem]; decide)).trans (by rw [show (Sym.load 0 72 8).eval _ = _ from hl 1 (by decide), toNat_ofNat64 (hlt 1 (by decide))])
      | 2, _ => exact (word_written hm3 (r := 1) (o := 16) hr (by decide) (v := .load 0 80 8) (by rw [hmem]; decide)).trans (by rw [show (Sym.load 0 80 8).eval _ = _ from hl 2 (by decide), toNat_ofNat64 (hlt 2 (by decide))])
  rw [show 3 + 3 * i + 3 = 3 + 3 * (i + 1) by omega] at hbw3
  have hnext : c.buf + BitVec.ofNat 64 (8 * (3 + 3 * i)) + BitVec.ofInt 64 24 = c.buf + BitVec.ofNat 64 (8 * (3 + 3 * (i + 1))) := by
    rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have hbuf := buf_wrap hc (by omega)
  have hcond : (SBool.not (.cmp .eq .W64 (.ptr 1 24) (.reg .rbp))).eval (En c st2.data [(c.buf + BitVec.ofNat 64 (8 * (3 + 3 * i)), 24)]) = !decide (i + 1 = len) := by
    show (!CmpOp.apply .eq .W64 (c.buf + BitVec.ofNat 64 (8 * (3 + 3 * i)) + BitVec.ofInt 64 24) (st2.data.regs.get64 .rbp)) = _
    rw [hnext, hsv .rbp (by simp), hbp, eq64]
    congr 1
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have h := (ofNat64_inj (by omega) (by omega)).1 ((BitVec.add_right_inj c.buf).1 h)
    omega
  simp only [PcOk, hcond] at hpc3
  by_cases h1 : i + 1 = len
  · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
    exact cont st3 σ hpc3 N3 (h1 ▸ hbw3) hown3
  · simp only [h1, decide_false, Bool.not_false, ↓reduceIte] at hpc3
    refine ih (i + 1) σ st3 (by omega) (by omega) N3 (hpc3.trans (ec_label hp vLabels.2.1)) hbw3 hown3 ((hm3.regs _ _ hbx3).trans hnext) ((hks3 .rbp (by simp)).trans ((hsv .rbp (by simp)).trans hbp)) ?_ ((hks3 .r13 (by simp)).trans ((hsv .r13 (by simp)).trans h13))
      ((hks3 .r14 (by simp)).trans ((hsv .r14 (by simp)).trans h14)) ((hks3 .r15 (by simp)).trans ((hsv .r15 (by simp)).trans h15)) cont
    rw [hm3.regs _ _ h123]
    show BinOp.apply .add .W64 (st2.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
    rw [hsv .r12 (by simp), h12, add64n]

/-- **The words of the cells** (266 to 297). -/
theorem Now.cells (S : Start c σ1 m1 all (Xw c)) (K : Codes k kt kd kh kw) (Z : Consts c σ1 m1 all) (G : Pages c m1.dmem pb P pcap pg) (C : CellsIn m1.dmem P pg len cv) (hB : P ≠ 0 → (pb, 8 * pcap) ∈ all) (hpgs : ∀ p < P, (pg p, 32 * 2 ^ 16) ∈ all)
    (hfit : 3 + 3 * len + nr ≤ c.cap) (hw : ∀ i < len, ∀ t < 3, w (3 + 3 * i + t) = cv i t) (N : Now c σ1 m1 all (Xw c) [] σ st.data) (hpc : st.pc = Host.addrOf (k + 266)) (h8 : wordOf st.data.dmem (c.base + BitVec.ofNat 64 8) 8 = c.buf.toNat)
    (h24 : wordOf st.data.dmem (c.base + BitVec.ofNat 64 24) 8 = nr) (hbw : Bw c st.data.dmem w 3) (hsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (3 * len))
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + 297) → Now c σ1 m1 all (Xw c) [] σ' st'.data → Bw c st'.data.dmem w (3 + 3 * len) → Own3 c st'.data.dmem (3 * len) nr → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have hcap := hc.width
  have hp := K.entry
  refine N.runW S hp v266 rfl (by decide) (fun p hp b sz hb q h1 h2 ↦ ?_) (N.wf0 S) N.start0 hpc fun st1 S' x ⟨e', hmem, hdx⟩ N1 hs1 hm1 hpc1 ↦ ?_
  · rw [List.mem_singleton] at hp
    subst hp
    cases hb
    have h0 := rsp_facts hc
    have hbt := base_toNat hc
    dsimp only at h1 h2
    exact .inr (.inl (by rw [loc_iff hc]; omega))
  subst e'
  have off16 : ∀ q : BitVec 64, (∃ p ∈ [(0, 16, 24)], ∃ b sz, ((c.base, 976) :: ([] : List Blk))[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) → c.base.toNat + 16 ≤ q.toNat ∧ q.toNat < c.base.toNat + 24 := fun q ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ by
    rw [List.mem_singleton] at hp
    subst hp
    cases hb
    exact ⟨h1, h2⟩
  have h0 := rsp_facts hc
  have hbt := base_toNat hc
  have hown : Own3 c st1.data.dmem (3 * len) nr := by
    refine ⟨(frm_keep hs1 fun i hi h ↦ ?_).trans h8, ?_, (frm_keep hs1 fun i hi h ↦ ?_).trans h24⟩
    · have h := off16 _ h
      rw [frm_toNat hc (by omega) (.inl (by omega))] at h
      omega
    · refine (word_written hm1 (r := 0) (o := 16) (b := c.base) rfl (by decide) (v := .reg .rsi) (by rw [hmem]; decide)).trans ?_
      rw [show (Sym.reg .rsi).eval (En c st.data []) = BitVec.ofNat 64 (3 * len) from hsi, toNat_ofNat64 (by omega)]
    · have h := off16 _ h
      rw [frm_toNat hc (by omega) (.inl (by omega))] at h
      omega
  have hbw1 : Bw c st1.data.dmem w 3 := hbw.keep (by omega) fun q hq ↦ hs1 q fun h ↦ io_stk hc (.inr hq) (by
    have h := off16 _ h
    rw [stk_iff hc]
    omega)
  have hcond : (SBool.cmp .ult .W64 (.reg .rsi) (.lit 3)).eval (En c st.data []) = decide (len = 0) := by
    show CmpOp.apply .ult .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 3) = _
    rw [hsi, ult64, toNat_ofNat64 (by omega), toNat_ofNat64 (by decide)]
    exact decide_eq_decide.mpr (by omega)
  simp only [PcOk, hcond] at hpc1
  by_cases hz : len = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    exact cont st1 σ (hpc1.trans (ec_label hp vLabels.2.2.1)) N1 (by rw [hz]; exact hbw1) hown
  simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hdx1 : BinOp.apply .shr .W64 (st1.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = BitVec.ofNat 64 len := by
    rw [hm1.regs _ _ hdx]
    show BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 12297829382473034411)) _ = _
    rw [hsi, third (by omega)]
  have l8 : (En c st1.data []).load 0 8 8 = c.buf := by rw [load_frm, hown.buf, ofNat_toNat']
  refine N1.runW S hp v272 rfl (by decide) noWrites (N1.wf0 S) N1.start0 hpc1 fun st2 S2 x ⟨e', hbx, hbp, h12, h13, h14, h15⟩ N2 hs2 hm2 hpc2 ↦ ?_
  subst e'
  have hs2 := noWrite_same hs2
  refine Now.cellLoop S K Z G C hB hpgs hfit hw _ 0 σ st2 rfl (by omega) N2 hpc2 (hbw1.keep (by omega) fun q _ ↦ hs2 q fun h ↦ h) (hown.keep hs2 fun _ _ _ h ↦ h) ?_ ?_ (hm2.regs _ _ h12) ((hm2.regs _ _ h13).trans (ptr_frm _ 64)) ?_ ?_ cont
  · rw [hm2.regs _ _ hbx]
    show BinOp.apply .add .W64 ((En c st1.data []).load 0 8 8) (BitVec.ofNat 64 24) = _
    rw [l8, add64]
  · rw [hm2.regs _ _ hbp]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64 ((En c st1.data []).load 0 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (st1.data.regs.get64 .rdx) (BitVec.ofNat 64 1))
      (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (st1.data.regs.get64 .rdx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))) = _
    rw [l8, hdx1, mul64, add64n, mul64, add64, add64, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  · rw [hm2.regs _ _ h14]
    show (En c st1.data []).load 0 368 8 = _
    rw [N1.xwLoad S _ (by omega), G.ptr, ofNat_toNat']
  · rw [hm2.regs _ _ h15]
    show (En c st1.data []).load 0 376 8 = _
    rw [N1.xwLoad S _ (by omega), G.num]

end

end

#guard_axioms Now.length
#guard_axioms Now.header
#guard_axioms Now.cells

end ProverX64V3Clmul.Shim.ExecuteExit
