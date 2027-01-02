import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.WitnessRuns
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: the witness freed (x86-64)

- `Now.columns`: the columns of one element, by the loop at 99;
- `Now.element`: one element: its name's buffer, its columns, the columns' array (77 to 73);
- `Now.witness`: all elements, then the witness's buffer (68 to 120).
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Blk Within notin_of_pfx within_self within_add sub1_eq0 sub1_ofNat and_self_eq0)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call entryFrame)
open ProverAsm.Model.End (fieldOf vecBlock innerBlocks elemBlocks elemsBlocks wBlocks WitnessShape)

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp only [BinOp.apply, low_W64, ext_W64]

theorem two_sub {r a b : Reg64} (l : List Reg64) (h : r ∈ [a, b]) : r ∈ a :: b :: l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  exact h.elim .inl fun h ↦ .inr (.inl h)

/-- The comparison of a field with zero. -/
theorem field_eq0 (d : DataMem) (a : BitVec 64) (j : Nat) : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (fieldOf d a j)) (BitVec.ofNat 64 0) = decide (fieldOf d a j = 0) := word_eq0 d _

theorem innerBlocks_succ (d : DataMem) (v : BitVec 64) (n : Nat) :
    innerBlocks d v 0 (n + 1) = innerBlocks d v 0 n ++ vecBlock 24 (fieldOf d (v + BitVec.ofNat 64 (24 * n)) 0) (fieldOf d (v + BitVec.ofNat 64 (24 * n)) 1) := by
  simp [innerBlocks, List.range'_concat]

theorem elemsBlocks_succ (d : DataMem) (v : BitVec 64) (n : Nat) : elemsBlocks d v 0 (n + 1) = elemsBlocks d v 0 n ++ elemBlocks d (v + BitVec.ofNat 64 (48 * n)) := by
  simp [elemsBlocks, List.range'_concat]

theorem innerBlocks_prefix (d : DataMem) (v : BitVec 64) {i n : Nat} (h : i ≤ n) : innerBlocks d v 0 i <+: innerBlocks d v 0 n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge n i with h' | h'
    · rw [show i = n + 1 by omega]
    · rw [innerBlocks_succ]
      exact (ih h').trans (List.prefix_append _ _)

theorem elemsBlocks_prefix (d : DataMem) (v : BitVec 64) {i n : Nat} (h : i ≤ n) : elemsBlocks d v 0 i <+: elemsBlocks d v 0 n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge n i with h' | h'
    · rw [show i = n + 1 by omega]
    · rw [elemsBlocks_succ]
      exact (ih h').trans (List.prefix_append _ _)

section
variable [Host] {c : Call} {σ1 : RtState} {m1 : MachineData} {all : List Blk} {X : BitVec 64 → Prop} {k : Nat} {L : Loop}

/-- The registers that the code keeps in the loop over the columns. -/
abbrev colRegs (L : Loop) : List Reg64 := [.rbp, .r13, L.e, .r15]

/-- **After column `i`** (95): the next column, or the end. -/
theorem Now.colNext (S : Start c σ1 m1 all X) (hp : Placed ec k) {d : List Blk} {σ : RtState} {st : MachineState} (N : Now c σ1 m1 all X d σ st.data) {cp : BitVec 64} {i n : Nat} (hi : i < n) (hn : n < 2 ^ 64)
    (hpc : st.pc = Host.addrOf (k + L.i 95)) (hbx : st.data.regs.get64 L.v = cp + BitVec.ofNat 64 (24 * i) + 8#64) (h14 : st.data.regs.get64 L.n = BitVec.ofNat 64 (n - i)) {R : MachineState → Prop}
    (next : ∀ st', i + 1 < n → st'.pc = Host.addrOf (k + L.i 99) → Now c σ1 m1 all X d σ st'.data → (∀ r ∈ (colRegs L), st'.data.regs.get64 r = st.data.regs.get64 r) →
      st'.data.regs.get64 L.v = cp + BitVec.ofNat 64 (24 * (i + 1)) + 8#64 → st'.data.regs.get64 L.n = BitVec.ofNat 64 (n - (i + 1)) → Eventually (step1 Host.exe) R st')
    (done : ∀ st', i + 1 = n → st'.pc = Host.addrOf (k + L.i 106) → Now c σ1 m1 all X d σ st'.data → (∀ r ∈ (colRegs L), st'.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hm := N.start (rest := []) (sz := []) (kr := []) (al := []) rfl trivial trivial
  refine N.run S hp (w95 L) (show L.i 95 + 4 = L.i 99 by cases L <;> rfl) (show 0 < 4 ∧ L.i 95 + 4 ≤ 457 by cases L <;> decide) (fun _ h ↦ absurd h List.not_mem_nil) (N.pt.wf S.legal (fun _ h ↦ absurd h List.not_mem_nil) .nil) hm hpc fun st' S' x ⟨e, _, hb', h14', hk⟩ N' hm' hpc' ↦ ?_
  subst e
  have hc : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg L.n) (.lit 1)) (.lit 0)).eval (En c st.data []) = decide (n - i = 1) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 L.n) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
    rw [h14, sub1_eq0 (by omega) (by omega)]
  simp only [PcOk, hc] at hpc'
  have hks := keepB_reg hk hm hm'
  by_cases h1 : n - i = 1
  · simp only [h1, decide_true, ↓reduceIte] at hpc'
    exact done st' (by omega) (hpc'.trans (ec_label hp (wLabels L (106, 17) (by simp)))) N' hks
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc'
    refine next st' (by omega) hpc' N' hks ?_ ?_
    · rw [hm'.regs _ _ hb']
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 L.v) = _
      rw [hbx, add64, show 24 * (i + 1) = 24 + 24 * i by omega, BitVec.ofNat_add]
      show 24#64 + _ = cp + (24#64 + _) + _
      ac_rfl
    · rw [hm'.regs _ _ h14']
      show BinOp.apply .sub .W64 (st.data.regs.get64 L.n) (BitVec.ofNat 64 1) = _
      rw [h14, sub1_ofNat (by omega) (by omega), Nat.sub_sub]

/-- **The columns of an element**, from column `i` at 99 to 106. The `n` columns' headers lie in the block `B`, which is given back later. -/
theorem Now.columns (S : Start c σ1 m1 all X) (hp : Placed ec k) {cp : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) {d0 : List Blk} (hpf : d0 ++ innerBlocks m1.dmem cp 0 n <+: all) {B : Blk} (hB : B ∈ all) (hBd : B ∉ d0 ++ innerBlocks m1.dmem cp 0 n)
    (hw : Within cp (24 * n) B.1 B.2) {R : MachineState → Prop} (N0 : Nat) : ∀ (i : Nat) (σ : RtState) (st : MachineState), n - i = N0 → i < n → Now c σ1 m1 all X (d0 ++ innerBlocks m1.dmem cp 0 i) σ st.data →
    st.pc = Host.addrOf (k + L.i 99) → st.data.regs.get64 .rbp = addrOf "free" → st.data.regs.get64 L.v = cp + BitVec.ofNat 64 (24 * i) + 8#64 → st.data.regs.get64 L.n = BitVec.ofNat 64 (n - i) →
    (∀ st' σ', st'.pc = Host.addrOf (k + L.i 106) → Now c σ1 m1 all X (d0 ++ innerBlocks m1.dmem cp 0 n) σ' st'.data → (∀ r ∈ (colRegs L), st'.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st') →
    Eventually (step1 Host.exe) R st := by
  induction N0 with
  | zero => intro i σ st h1 h2; omega
  | succ N0 ih =>
  intro i σ st hN hi N hpc hbp hbx h14 cont
  have hpi : d0 ++ innerBlocks m1.dmem cp 0 (i + 1) <+: all := ((List.prefix_append_right_inj d0).mpr (innerBlocks_prefix _ _ hi)).trans hpf
  have hBi : B ∉ d0 ++ innerBlocks m1.dmem cp 0 i := fun h ↦ hBd (((List.prefix_append_right_inj d0).mpr (innerBlocks_prefix _ _ hi.le)).subset h)
  have hBl := N.pt.rt.2.1.2.2 B (N.mem S hB hBi)
  have hwi : Within (cp + BitVec.ofNat 64 (24 * i)) 24 B.1 B.2 := (within_add (hw.noWrap hBl.2.1) (o := 24 * i) (n := 24) (by omega) (by decide)).trans hw
  have hnw : NoWrap (cp + BitVec.ofNat 64 (24 * i)) 24 := hwi.noWrap hBl.2.1
  set a := cp + BitVec.ofNat 64 (24 * i) with ha
  have word : ∀ {σ : RtState} {m : MachineData}, Now c σ1 m1 all X (d0 ++ innerBlocks m1.dmem cp 0 i) σ m → ∀ o, o + 8 ≤ 24 → wordOf m.dmem (a + BitVec.ofNat 64 o) 8 = wordOf m1.dmem (a + BitVec.ofNat 64 o) 8 := fun N o ho ↦
    N.blkWord S hB hBi ((within_add hnw (o := o) (n := 8) ho (by decide)).trans hwi)
  have wf : ∀ {σ : RtState} {m : MachineData}, Now c σ1 m1 all X (d0 ++ innerBlocks m1.dmem cp 0 i) σ m → (En c m [(a, 24)]).WF := fun N ↦
    N.pt.wf S.legal (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact N.blkArea S hB hBi hwi (by decide)) (List.pairwise_singleton _ _)
  have mt : ∀ {σ : RtState} {m : MachineData}, Now c σ1 m1 all X (d0 ++ innerBlocks m1.dmem cp 0 i) σ m → m.regs.get64 L.v = a + 8#64 → Match (En c m [(a, 24)]) (sC L) m := fun N hb ↦
    N.start (rest := [(a, 24)]) (sz := [24]) (kr := [(L.v, .ptr 1 8)]) (al := []) rfl ⟨hb, trivial⟩ trivial
  -- The step to the next column.
  have go : ∀ (st2 : MachineState) (σ2 : RtState), st2.pc = Host.addrOf (k + L.i 95) → Now c σ1 m1 all X (d0 ++ innerBlocks m1.dmem cp 0 (i + 1)) σ2 st2.data →
      (∀ r ∈ [Reg64.rbp, .r13, L.e, .r15, L.n, L.v], st2.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st2 := fun st2 σ2 hpc2 N2 hk2 ↦ by
    have hs : ∀ r ∈ (colRegs L), st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ hk2 r (by
      simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp)
    refine N2.colNext S hp (cp := cp) hi hn hpc2 ((hk2 L.v (by simp)).trans hbx) ((hk2 L.n (by simp)).trans h14) (fun st' h1 hpc' N' hk' hb' h14' ↦ ?_) fun st' h1 hpc' N' hk' ↦ ?_
    · exact ih (i + 1) σ2 st' (by omega) h1 N' hpc' ((hk' .rbp (by simp)).trans ((hs .rbp (by simp)).trans hbp)) hb' h14' fun st'' σ'' h1 h2 h3 ↦ cont st'' σ'' h1 h2 fun r hr ↦ (h3 r hr).trans ((hk' r hr).trans (hs r hr))
    · rw [h1] at N'
      exact cont st' σ2 hpc' N' fun r hr ↦ (hk' r hr).trans (hs r hr)
  refine N.run S hp (w99 L) (show L.i 99 + 3 = L.i 102 by cases L <;> rfl) (show 0 < 3 ∧ L.i 99 + 3 ≤ 457 by cases L <;> decide) (fun _ h ↦ absurd h List.not_mem_nil) (wf N) (mt N hbx) hpc fun st1 S' x ⟨e, _, hk⟩ N1 hm1 hpc1 ↦ ?_
  subst e
  have hks := keepB_reg hk (mt N hbx) hm1
  have hc : (zr 1 0).eval (En c st.data [(a, 24)]) = decide (fieldOf m1.dmem a 0 = 0) := by
    show CmpOp.apply .eq .W64 ((En c st.data [(a, 24)]).load 1 0 8) (BitVec.ofNat 64 0) = _
    rw [load_area st.data (rest := [(a, 24)]) (r := 0) rfl, word_eq0, word N 0 (by omega)]
    rfl
  simp only [PcOk, hc] at hpc1
  by_cases h0 : fieldOf m1.dmem a 0 = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1
    refine go st1 σ (hpc1.trans (ec_label hp (wLabels L (95, 14) (by simp)))) ?_ hks
    rw [innerBlocks_succ, ← ha, vecBlock, ite_eq_left h0, List.append_nil]
    exact N1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hbx1 : st1.data.regs.get64 L.v = a + 8#64 := (hks L.v (by simp)).trans hbx
  refine N1.run S hp (w102 L) (show L.i 102 + L.z = L.i 103 by cases L <;> rfl) (show 0 < L.z ∧ L.i 102 + L.z ≤ 457 by cases L <;> decide) (fun _ h ↦ absurd h List.not_mem_nil) (wf N1) (mt N1 hbx1) hpc1 fun st2 S2 x ⟨e, _, hdi, hk2⟩ N2 hm2 hpc2 ↦ ?_
  subst e
  have hks2 := keepB_reg hk2 (mt N1 hbx1) hm2
  have hbl : innerBlocks m1.dmem cp 0 (i + 1) = innerBlocks m1.dmem cp 0 i ++ [(BitVec.ofNat 64 (fieldOf m1.dmem a 1), 24 * fieldOf m1.dmem a 0)] := by rw [innerBlocks_succ, ← ha, vecBlock, ite_eq_right h0]
  have hrdi : reg st2.data .rdi = BitVec.ofNat 64 (fieldOf m1.dmem a 1) := by
    refine (hm2.regs _ _ hdi).trans ?_
    show (En c st1.data [(a, 24)]).load 1 8 8 = _
    rw [load_area st1.data (rest := [(a, 24)]) (r := 0) rfl, word N1 8 (by omega)]
    rfl
  refine N2.free S (b := (BitVec.ofNat 64 (fieldOf m1.dmem a 1), 24 * fieldOf m1.dmem a 0)) (N2.freeReg S hp (r := .rbp) ((wCalls L).1 103 (by simp)) ((hks2 .rbp (by simp)).trans ((hks .rbp (by simp)).trans hbp)) hpc2) hrdi
    (by rw [List.append_assoc, ← hbl]; exact hpi) fun st3 σ3 hpc3 hr3 N3 ↦ ?_
  rw [List.append_assoc, ← hbl] at N3
  have hm3 := N3.start (rest := []) (sz := []) (kr := []) (al := []) rfl trivial trivial
  refine N3.run S hp (w104 L) rfl (show 0 < 1 ∧ L.i 104 + 1 ≤ 457 by cases L <;> decide) (fun _ h ↦ absurd h List.not_mem_nil) (N3.pt.wf S.legal (fun _ h ↦ absurd h List.not_mem_nil) .nil) hm3 (hpc3.trans (L.after _ (by simp))) fun st4 S4 x ⟨e, _, hk4⟩ N4 hm4 hpc4 ↦ ?_
  subst e
  exact go st4 σ3 (hpc4.trans (ec_label hp (wLabels L (95, 14) (by simp)))) N4 fun r hr ↦ (keepB_reg hk4 hm3 hm4 r hr).trans ((saved_sub (by cases L <;> decide) hr3 r hr).trans ((hks2 r hr).trans (hks r hr)))

omit [Host] in
/-- The address of element `j` of the witness, as the code computes it. -/
theorem elem_addr (w : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 w (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = w + BitVec.ofNat 64 (48 * j) := by
  rw [add64]
  congr 1
  have key : ∀ x : BitVec 64, BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = x <<< 4 := fun x ↦ by
    show ext .W64 (low .W64 x <<< shiftCount .W64 (BitVec.ofNat 64 4)) = _
    rw [low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 by decide]
  rw [key]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  norm_num
  omega

/-! ## One element -/

/-- **An element of the witness** at `e`: its 48 bytes lie in the block `B`, and it has no more columns than their array's capacity. -/
structure Elem (m1 : MachineData) (all : List Blk) (e : BitVec 64) (B : Blk) : Prop where
  mem : B ∈ all
  within : Within e 48 B.1 B.2
  le : fieldOf m1.dmem e 5 ≤ fieldOf m1.dmem e 3

section
variable {d : List Blk} {σ : RtState} {m : MachineData} {e : BitVec 64} {B : Blk}

theorem Elem.wf (E : Elem m1 all e B) (S : Start c σ1 m1 all X) (N : Now c σ1 m1 all X d σ m) (hd : B ∉ d) : (En c m [(e, 48)]).WF :=
  N.pt.wf S.legal (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact N.blkArea S E.mem hd E.within (by decide)) (List.pairwise_singleton _ _)

/-- The word `j` of the element, read by a block. -/
theorem Elem.ld (E : Elem m1 all e B) (S : Start c σ1 m1 all X) (N : Now c σ1 m1 all X d σ m) (hd : B ∉ d) {j : Nat} (hj : j < 6) : (En c m [(e, 48)]).load 1 (8 * j) 8 = BitVec.ofNat 64 (fieldOf m1.dmem e j) := by
  have hnw : NoWrap e 48 := E.within.noWrap (N.pt.rt.2.1.2.2 B (N.mem S E.mem hd)).2.1
  rw [load_area m (rest := [(e, 48)]) (r := 0) rfl, N.blkWord S E.mem hd ((within_add hnw (o := 8 * j) (n := 8) (by omega) (by decide)).trans E.within)]
  rfl

theorem Now.startE (N : Now c σ1 m1 all X d σ m) (h : m.regs.get64 L.e = e) : Match (En c m [(e, 48)]) (sE L) m :=
  N.start (rest := [(e, 48)]) (sz := [48]) (kr := [(L.e, .ptr 1 0)]) (al := []) rfl ⟨h.trans (BitVec.add_zero _).symm, trivial⟩ trivial

theorem Now.start0 (N : Now c σ1 m1 all X d σ m) : Match (En c m []) s0 m := N.start (rest := []) (sz := []) (kr := []) (al := []) rfl trivial trivial

theorem Now.wf0 (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) : (En c m []).WF := N.pt.wf S.legal (fun _ h ↦ absurd h List.not_mem_nil) .nil

omit [Host] in
/-- No write. -/
theorem noWrites {rest : List Blk} : ∀ p ∈ ([] : List (Nat × Nat × Nat)), ∀ b sz, ((c.base, 976) :: rest)[p.1]? = some (b, sz) → ∀ q : BitVec 64, b.toNat + p.2.1 ≤ q.toNat → q.toNat < b.toNat + p.2.2 → Wr c X q := fun _ h ↦ absurd h List.not_mem_nil

end

section
variable {d0 : List Blk} {σ : RtState} {st : MachineState} {R : MachineState → Prop} {e : BitVec 64} {B : Blk}

/-- **The array of the columns** (106 to 73). -/
theorem Now.elemArray (S : Start c σ1 m1 all X) (hp : Placed ec k) (E : Elem m1 all e B) (hpf : d0 ++ vecBlock 24 (fieldOf m1.dmem e 3) (fieldOf m1.dmem e 4) <+: all) (hBd : B ∉ d0) (N : Now c σ1 m1 all X d0 σ st.data) (hpc : st.pc = Host.addrOf (k + L.i 106))
    (hbp : st.data.regs.get64 .rbp = addrOf "free") (h12 : st.data.regs.get64 L.e = e) (h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (fieldOf m1.dmem e 4))
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + L.i 73) → Now c σ1 m1 all X (d0 ++ vecBlock 24 (fieldOf m1.dmem e 3) (fieldOf m1.dmem e 4)) σ' st'.data → (∀ r ∈ [Reg64.rbp, .r13], st'.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine N.run S hp (w106 L) (show L.i 106 + 3 = L.i 109 by cases L <;> rfl) (show 0 < 3 ∧ L.i 106 + 3 ≤ 457 by cases L <;> decide) noWrites (E.wf S N hBd) (N.startE h12) hpc fun st4 S' x ⟨e', _, hk⟩ N4 hm4 hpc4 ↦ ?_
  subst e'
  have hks := keepB_reg hk (N.startE h12) hm4
  have hc : (zr 1 24).eval (En c st.data [(e, 48)]) = decide (fieldOf m1.dmem e 3 = 0) := by
    show CmpOp.apply .eq .W64 ((En c st.data [(e, 48)]).load 1 (8 * 3) 8) (BitVec.ofNat 64 0) = _
    rw [E.ld S N hBd (by decide), field_eq0]
  simp only [PcOk, hc] at hpc4
  by_cases h0 : fieldOf m1.dmem e 3 = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc4
    refine cont st4 σ (hpc4.trans (ec_label hp (wLabels L (73, 9) (by simp)))) ?_ fun r hr ↦ hks r ?_
    · rw [vecBlock, ite_eq_left h0, List.append_nil]
      exact N4
    · exact two_sub _ hr
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
  have hbl : vecBlock 24 (fieldOf m1.dmem e 3) (fieldOf m1.dmem e 4) = [(BitVec.ofNat 64 (fieldOf m1.dmem e 4), 24 * fieldOf m1.dmem e 3)] := by rw [vecBlock, ite_eq_right h0]
  rw [hbl] at hpf cont
  refine N4.run S hp (w109 L) (show L.i 109 + L.z = L.i 110 by cases L <;> rfl) (show 0 < L.z ∧ L.i 109 + L.z ≤ 457 by cases L <;> decide) noWrites (N4.wf0 S) N4.start0 hpc4 fun st5 S5 x ⟨e', _, hdi, hk5⟩ N5 hm5 hpc5 ↦ ?_
  subst e'
  have hks5 := keepB_reg hk5 N4.start0 hm5
  refine N5.free S (b := (BitVec.ofNat 64 (fieldOf m1.dmem e 4), 24 * fieldOf m1.dmem e 3)) (N5.freeReg S hp (r := .rbp) ((wCalls L).1 110 (by simp)) ((hks5 .rbp (by simp)).trans ((hks .rbp (by simp)).trans hbp)) hpc5)
    ((hm5.regs _ _ hdi).trans ((hks .r15 (by simp)).trans h15)) hpf fun st6 σ6 hpc6 hr6 N6 ↦ ?_
  refine N6.run S hp (w111 L) rfl (show 0 < 1 ∧ L.i 111 + 1 ≤ 457 by cases L <;> decide) noWrites (N6.wf0 S) N6.start0 (hpc6.trans (L.after _ (by simp))) fun st7 S7 x ⟨e', _, hk7⟩ N7 hm7 hpc7 ↦ ?_
  subst e'
  refine cont st7 σ6 (hpc7.trans (ec_label hp (wLabels L (73, 9) (by simp)))) N7 fun r hr ↦ (keepB_reg hk7 N6.start0 hm7 r hr).trans ((saved_sub (by cases L <;> decide) hr6 r hr).trans ((hks5 r hr).trans (hks r (two_sub _ hr))))

/-- **The columns and their array** (87 to 73). -/
theorem Now.elemColumns (S : Start c σ1 m1 all X) (hp : Placed ec k) (E : Elem m1 all e B)
    (hpf : d0 ++ innerBlocks m1.dmem (BitVec.ofNat 64 (fieldOf m1.dmem e 4)) 0 (fieldOf m1.dmem e 5) ++ vecBlock 24 (fieldOf m1.dmem e 3) (fieldOf m1.dmem e 4) <+: all)
    (hBd : B ∉ d0 ++ innerBlocks m1.dmem (BitVec.ofNat 64 (fieldOf m1.dmem e 4)) 0 (fieldOf m1.dmem e 5)) (N : Now c σ1 m1 all X d0 σ st.data) (hpc : st.pc = Host.addrOf (k + L.i 87))
    (hbp : st.data.regs.get64 .rbp = addrOf "free") (h12 : st.data.regs.get64 L.e = e)
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + L.i 73) → Now c σ1 m1 all X (d0 ++ innerBlocks m1.dmem (BitVec.ofNat 64 (fieldOf m1.dmem e 4)) 0 (fieldOf m1.dmem e 5) ++ vecBlock 24 (fieldOf m1.dmem e 3) (fieldOf m1.dmem e 4)) σ' st'.data →
      (∀ r ∈ [Reg64.rbp, .r13], st'.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hB1 : B ∉ d0 := fun h ↦ hBd (List.mem_append_left _ h)
  have hlt : fieldOf m1.dmem e 5 < 2 ^ 64 := Drop.fieldOf_lt _ _ _
  refine N.run S hp (w87 L) (show L.i 87 + 5 = L.i 92 by cases L <;> rfl) (show 0 < 5 ∧ L.i 87 + 5 ≤ 457 by cases L <;> decide) noWrites (E.wf S N hB1) (N.startE h12) hpc fun st4 S' x ⟨e', _, h15, h14, hk⟩ N4 hm4 hpc4 ↦ ?_
  subst e'
  have hks := keepB_reg hk (N.startE h12) hm4
  have h15' : st4.data.regs.get64 .r15 = BitVec.ofNat 64 (fieldOf m1.dmem e 4) := (hm4.regs _ _ h15).trans (E.ld S N hB1 (j := 4) (by decide))
  have h14' : st4.data.regs.get64 L.n = BitVec.ofNat 64 (fieldOf m1.dmem e 5) := (hm4.regs _ _ h14).trans (E.ld S N hB1 (j := 5) (by decide))
  have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 40 8) (.load 1 40 8)) (.lit 0)).eval (En c st.data [(e, 48)]) = decide (fieldOf m1.dmem e 5 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((En c st.data [(e, 48)]).load 1 (8 * 5) 8) ((En c st.data [(e, 48)]).load 1 (8 * 5) 8)) (BitVec.ofNat 64 0) = _
    rw [E.ld S N hB1 (j := 5) (by decide), and_self_eq0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [PcOk, hc] at hpc4
  by_cases h0 : fieldOf m1.dmem e 5 = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc4
    have hnil : d0 ++ innerBlocks m1.dmem (BitVec.ofNat 64 (fieldOf m1.dmem e 4)) 0 (fieldOf m1.dmem e 5) = d0 := by rw [h0]; exact List.append_nil d0
    rw [hnil] at hpf cont
    refine N4.elemArray S hp E hpf hB1 (hpc4.trans (ec_label hp (wLabels L (106, 17) (by simp)))) ((hks .rbp (by simp)).trans hbp) ((hks L.e (by simp)).trans h12) h15' fun st' σ' h1 h2 h3 ↦ cont st' σ' h1 h2 fun r hr ↦ (h3 r hr).trans (hks r (two_sub _ hr))
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
  refine N4.run S hp (w92 L) rfl (show 0 < 2 ∧ L.i 92 + 2 ≤ 457 by cases L <;> decide) noWrites (N4.wf0 S) N4.start0 hpc4 fun st5 S5 x ⟨e', _, hb5, hk5⟩ N5 hm5 hpc5 ↦ ?_
  subst e'
  have hks5 := keepB_reg hk5 N4.start0 hm5
  have hle := E.le
  have hcol : (BitVec.ofNat 64 (fieldOf m1.dmem e 4), 24 * fieldOf m1.dmem e 3) ∈ vecBlock 24 (fieldOf m1.dmem e 3) (fieldOf m1.dmem e 4) := by
    rw [vecBlock, ite_eq_right (by omega)]
    exact List.mem_singleton_self _
  refine Now.columns S hp hlt ((List.prefix_append _ _).trans hpf) (hpf.subset (List.mem_append_right _ hcol)) (notin_of_pfx hpf S.nodup hcol) ⟨Nat.le_refl _, by dsimp only; omega⟩ _ 0 σ st5 rfl (by omega)
    (by rw [show ∀ v, innerBlocks m1.dmem v 0 0 = [] from fun _ ↦ rfl, List.append_nil]; exact N5) (hpc5.trans (ec_label hp (wLabels L (99, 15) (by simp)))) ((hks5 .rbp (by simp)).trans ((hks .rbp (by simp)).trans hbp)) ?_
    ((hks5 L.n (by simp)).trans h14') fun st6 σ6 hpc6 N6 hk6 ↦ ?_
  · rw [hm5.regs _ _ hb5]
    show BinOp.apply .add .W64 (st4.data.regs.get64 .r15) (BitVec.ofNat 64 8) = _
    rw [h15', add64, Nat.mul_zero, BitVec.add_zero]
  · refine N6.elemArray S hp E hpf hBd hpc6 ((hk6 .rbp (by simp)).trans ((hks5 .rbp (by simp)).trans ((hks .rbp (by simp)).trans hbp))) ((hk6 L.e (by simp)).trans ((hks5 L.e (by simp)).trans ((hks L.e (by simp)).trans h12)))
      ((hk6 .r15 (by simp)).trans ((hks5 .r15 (by simp)).trans h15')) fun st' σ' h1 h2 h3 ↦ cont st' σ' h1 h2 fun r hr ↦ (h3 r hr).trans ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hk6 _ (by simp)).trans ((hks5 _ (by simp)).trans (hks _ (by simp)))
    · exact (hk6 _ (by simp)).trans ((hks5 _ (by simp)).trans (hks _ (by simp)))

/-- **One element of the witness**, from its address in R12 and the test of its name (83) to 73. -/
theorem Now.element (S : Start c σ1 m1 all X) (hp : Placed ec k) (E : Elem m1 all e B) (hpf : d0 ++ elemBlocks m1.dmem e <+: all) (hBd : B ∉ d0 ++ elemBlocks m1.dmem e) (N : Now c σ1 m1 all X d0 σ st.data) (hpc : st.pc = Host.addrOf (k + L.i 83))
    (hbp : st.data.regs.get64 .rbp = addrOf "free") (h12 : st.data.regs.get64 L.e = e) (hcx : BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .rax) = e)
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + L.i 73) → Now c σ1 m1 all X (d0 ++ elemBlocks m1.dmem e) σ' st'.data → (∀ r ∈ [Reg64.rbp, .r13], st'.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hall : d0 ++ elemBlocks m1.dmem e = d0 ++ vecBlock 1 (fieldOf m1.dmem e 0) (fieldOf m1.dmem e 1) ++ innerBlocks m1.dmem (BitVec.ofNat 64 (fieldOf m1.dmem e 4)) 0 (fieldOf m1.dmem e 5) ++ vecBlock 24 (fieldOf m1.dmem e 3) (fieldOf m1.dmem e 4) := by
    rw [elemBlocks]
    simp only [List.append_assoc]
  rw [hall] at hpf hBd cont
  have hB2 := fun h ↦ hBd (List.mem_append_left _ h)
  have hB0 : B ∉ d0 := fun h ↦ hB2 (List.mem_append_left _ (List.mem_append_left _ h))
  have hmN : Match (En c st.data [(e, 48)]) (sN L) st.data := N.start (rest := [(e, 48)]) (sz := [48]) (kr := [(L.e, .ptr 1 0)]) (al := [(.bin .add .W64 (.reg .rcx) (.reg .rax), 1, 0)]) rfl ⟨h12.trans (BitVec.add_zero _).symm, trivial⟩
    ⟨hcx.trans (BitVec.add_zero _).symm, trivial⟩
  refine N.run S hp (w83 L) (show L.i 83 + 2 = L.i 85 by cases L <;> rfl) (show 0 < 2 ∧ L.i 83 + 2 ≤ 457 by cases L <;> decide) noWrites (E.wf S N hB0) hmN hpc fun st1 S' x ⟨e', _, hk⟩ N1 hm1 hpc1 ↦ ?_
  subst e'
  have hks := keepB_reg hk hmN hm1
  have hc : (zr 1 0).eval (En c st.data [(e, 48)]) = decide (fieldOf m1.dmem e 0 = 0) := by
    show CmpOp.apply .eq .W64 ((En c st.data [(e, 48)]).load 1 (8 * 0) 8) (BitVec.ofNat 64 0) = _
    rw [E.ld S N hB0 (by decide), field_eq0]
  have h121 := (hks L.e (by simp)).trans h12
  have hbp1 := (hks .rbp (by simp)).trans hbp
  simp only [PcOk, hc] at hpc1
  by_cases h0 : fieldOf m1.dmem e 0 = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1
    have hnil : d0 ++ vecBlock 1 (fieldOf m1.dmem e 0) (fieldOf m1.dmem e 1) = d0 := by rw [vecBlock, ite_eq_left h0, List.append_nil]
    rw [hnil] at hpf hB2 cont
    exact N1.elemColumns S hp E hpf hB2 (hpc1.trans (ec_label hp (wLabels L (87, 12) (by simp)))) hbp1 h121 fun st' σ' h1 h2 h3 ↦ cont st' σ' h1 h2 fun r hr ↦ (h3 r hr).trans (hks r (two_sub _ hr))
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  refine N1.run S hp (w85 L) (show L.i 85 + L.z = L.i 86 by cases L <;> rfl) (show 0 < L.z ∧ L.i 85 + L.z ≤ 457 by cases L <;> decide) noWrites (E.wf S N1 hB0) (N1.startE h121) hpc1 fun st2 S2 x ⟨e', _, hdi, hk2⟩ N2 hm2 hpc2 ↦ ?_
  subst e'
  have hks2 := keepB_reg hk2 (N1.startE h121) hm2
  have hbl : d0 ++ vecBlock 1 (fieldOf m1.dmem e 0) (fieldOf m1.dmem e 1) = d0 ++ [(BitVec.ofNat 64 (fieldOf m1.dmem e 1), 1 * fieldOf m1.dmem e 0)] := by rw [vecBlock, ite_eq_right h0]
  rw [hbl] at hpf hB2 cont
  refine N2.free S (b := (BitVec.ofNat 64 (fieldOf m1.dmem e 1), 1 * fieldOf m1.dmem e 0)) (N2.freeReg S hp (r := .rbp) ((wCalls L).1 86 (by simp)) ((hks2 .rbp (by simp)).trans hbp1) hpc2) ((hm2.regs _ _ hdi).trans (E.ld S N1 hB0 (j := 1) (by decide)))
    ((List.prefix_append _ _).trans ((List.prefix_append _ _).trans hpf)) fun st3 σ3 hpc3 hr3 N3 ↦ ?_
  have hk3 : ∀ r ∈ [Reg64.rbp, .r13, L.e], st3.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (saved_sub (by cases L <;> decide) hr3 r hr).trans ((hks2 r hr).trans (hks r hr))
  exact N3.elemColumns S hp E hpf hB2 (hpc3.trans (L.after _ (by simp))) ((hk3 .rbp (by simp)).trans hbp) ((hk3 L.e (by simp)).trans h12) fun st' σ' h1 h2 h3 ↦ cont st' σ' h1 h2 fun r hr ↦ (h3 r hr).trans (hk3 r (two_sub _ hr))

end

end

/-! ## The whole witness -/

/-- **The witness in the frame**: its length at `L.oLen`, its buffer `w` at `L.oPtr`, its capacity at 32(%rsp). -/
structure Wit (L : Loop) (c : Call) (d : DataMem) (w : BitVec 64) (n cap : Nat) : Prop where
  len : wordOf d (c.base + BitVec.ofNat 64 L.oLen) 8 = n
  ptr : wordOf d (c.base + BitVec.ofNat 64 L.oPtr) 8 = w.toNat
  size : wordOf d (c.base + BitVec.ofNat 64 32) 8 = cap
  le : n ≤ cap
  shape : ∀ i < n, fieldOf d (w + BitVec.ofNat 64 (48 * i)) 5 ≤ fieldOf d (w + BitVec.ofNat 64 (48 * i)) 3

theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x = y) := by
  rw [CmpOp.apply, low_W64, low_W64]
  rfl

theorem ofNat64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_toNat' (w : BitVec 64) : BitVec.ofNat 64 w.toNat = w := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host] {c : Call} {σ1 : RtState} {m1 : MachineData} {all : List Blk} {X : BitVec 64 → Prop} {k : Nat} {w : BitVec 64} {n cap : Nat} {R : MachineState → Prop} {L : Loop}

/-- A word of the frame, read by a block that no step has written. -/
theorem Now.frmLoad {d : List Blk} {σ : RtState} {m : MachineData} (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) (hX : ∀ o < 976, ¬ X (c.base + BitVec.ofNat 64 o)) (rest : List Blk) {o : Nat} (ho : o + 8 ≤ 976) :
    (En c m rest).load 0 o 8 = BitVec.ofNat 64 (wordOf m1.dmem (c.base + BitVec.ofNat 64 o) 8) := by
  rw [load_frm, N.frmWord S ho fun i hi ↦ hX _ (by omega)]

/-- **The elements**, from element `i` at 77 to 115. -/
theorem Now.elements (S : Start c σ1 m1 all X) (hp : Placed ec k) (hX : ∀ o < 976, ¬ X (c.base + BitVec.ofNat 64 o)) (W : Wit L c m1.dmem w n cap) (hpf : wBlocks m1.dmem w.toNat n cap <+: all) (N0 : Nat) :
    ∀ (i : Nat) (σ : RtState) (st : MachineState), n - i = N0 → i < n → Now c σ1 m1 all X (elemsBlocks m1.dmem w 0 i) σ st.data → st.pc = Host.addrOf (k + L.i 77) → st.data.regs.get64 .rbp = addrOf "free" → st.data.regs.get64 .r13 = BitVec.ofNat 64 i →
    (∀ st' σ', st'.pc = Host.addrOf (k + L.i 115) → Now c σ1 m1 all X (elemsBlocks m1.dmem w 0 n) σ' st'.data → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st := by
  induction N0 with
  | zero => intro i σ st h1 h2; omega
  | succ N0 ih =>
  intro i σ st hN hi N hpc hbp h13 cont
  have hle := W.le
  have hnlt : n < 2 ^ 64 := by rw [← W.len]; exact Drop.wordOf8_lt _ _
  have hwb : wBlocks m1.dmem w.toNat n cap = elemsBlocks m1.dmem w 0 n ++ [(w, 48 * cap)] := by rw [wBlocks, vecBlock, ite_eq_right (by omega), ofNat_toNat']
  rw [hwb] at hpf
  have hB : (w, 48 * cap) ∈ all := hpf.subset (List.mem_append_right _ (List.mem_singleton_self _))
  have hBd : (w, 48 * cap) ∉ elemsBlocks m1.dmem w 0 n := notin_of_pfx hpf S.nodup (List.mem_singleton_self _)
  have hp1 : elemsBlocks m1.dmem w 0 (i + 1) <+: elemsBlocks m1.dmem w 0 n := elemsBlocks_prefix _ _ hi
  have hwr : NoWrap w (48 * cap) := (S.pt.rt.2.1.2.2 _ (S.live _ hB)).2.1
  have E : Elem m1 all (w + BitVec.ofNat 64 (48 * i)) (w, 48 * cap) := ⟨hB, within_add hwr (by omega) (by decide), W.shape i hi⟩
  have hsucc := elemsBlocks_succ m1.dmem w i
  refine N.run S hp (w77 L) (show L.i 77 + 6 = L.i 83 by cases L <;> rfl) (show 0 < 6 ∧ L.i 77 + 6 ≤ 457 by cases L <;> decide) noWrites (N.wf0 S) N.start0 hpc fun st1 S' x ⟨e', _, hax, hcx, h12, hk⟩ N1 hm1 hpc1 ↦ ?_
  subst e'
  have hks := keepB_reg hk N.start0 hm1
  have hl : (En c st.data []).load 0 L.oPtr 8 = w := by rw [N.frmLoad S hX [] (show L.oPtr + 8 ≤ 976 by cases L <;> decide), W.ptr, ofNat_toNat']
  have hoff : BinOp.apply .add .W64 w (elemOff.eval (En c st.data [])) = w + BitVec.ofNat 64 (48 * i) := by
    rw [← elem_addr]
    show BinOp.apply .add .W64 w (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
    rw [h13]
  refine N1.element S hp E (by rw [← hsucc]; exact hp1.trans ((List.prefix_append _ _).trans hpf)) (by rw [← hsucc]; exact fun h ↦ hBd (hp1.subset h)) hpc1 ((hks .rbp (by simp)).trans hbp) ?_ ?_ fun st2 σ2 hpc2 N2 hk2 ↦ ?_
  · rw [hm1.regs _ _ h12, ← hoff]
    show BinOp.apply .add .W64 ((En c st.data []).load 0 L.oPtr 8) _ = _
    rw [hl]
  · rw [hm1.regs _ _ hcx, hm1.regs _ _ hax, ← hoff]
    show BinOp.apply .add .W64 ((En c st.data []).load 0 L.oPtr 8) _ = _
    rw [hl]
  rw [← hsucc] at N2
  have h132 : st2.data.regs.get64 .r13 = BitVec.ofNat 64 i := (hk2 .r13 (by simp)).trans ((hks .r13 (by simp)).trans h13)
  have hbp2 : st2.data.regs.get64 .rbp = addrOf "free" := (hk2 .rbp (by simp)).trans ((hks .rbp (by simp)).trans hbp)
  refine N2.run S hp (w73 L) (show L.i 73 + 4 = L.i 77 by cases L <;> rfl) (show 0 < 4 ∧ L.i 73 + 4 ≤ 457 by cases L <;> decide) noWrites (N2.wf0 S) N2.start0 hpc2 fun st3 S3 x ⟨e', _, h133, hk3⟩ N3 hm3 hpc3 ↦ ?_
  subst e'
  have hinc : BinOp.apply .add .W64 (st2.data.regs.get64 .r13) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by rw [h132, add64, ← BitVec.ofNat_add]
  have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.load 0 L.oLen 8)).eval (En c st2.data []) = decide (i + 1 = n) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (st2.data.regs.get64 .r13) (BitVec.ofNat 64 1)) ((En c st2.data []).load 0 L.oLen 8) = _
    rw [hinc, N2.frmLoad S hX [] (show L.oLen + 8 ≤ 976 by cases L <;> decide), W.len, eq64]
    exact decide_eq_decide.mpr (ofNat64_inj (by omega) hnlt)
  simp only [PcOk, hc] at hpc3
  by_cases h1 : i + 1 = n
  · simp only [h1, decide_true, ↓reduceIte] at hpc3
    exact cont st3 σ2 (hpc3.trans (ec_label hp (wLabels L (115, 20) (by simp)))) (h1 ▸ N3)
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
    exact ih (i + 1) σ2 st3 (by omega) (by omega) N3 hpc3 ((keepB_reg hk3 N2.start0 hm3 .rbp (by simp)).trans hbp2) ((hm3.regs _ _ h133).trans hinc) cont

/-- **The witness's buffer freed** (115 to 120). -/
theorem Now.buffer (S : Start c σ1 m1 all X) (hp : Placed ec k) (hX : ∀ o < 976, ¬ X (c.base + BitVec.ofNat 64 o)) (W : Wit L c m1.dmem w n cap) (hpf : wBlocks m1.dmem w.toNat n cap <+: all) {σ3 : RtState} {st3 : MachineState}
    (N3 : Now c σ1 m1 all X (elemsBlocks m1.dmem w 0 n) σ3 st3.data) (hpc3 : st3.pc = Host.addrOf (k + L.i 115)) (cont : ∀ st' σ', st'.pc = Host.addrOf (k + L.i 120) → Now c σ1 m1 all X (wBlocks m1.dmem w.toNat n cap) σ' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st3 := by
  have hwb : wBlocks m1.dmem w.toNat n cap = elemsBlocks m1.dmem w 0 n ++ vecBlock 48 cap w.toNat := by rw [wBlocks, ofNat_toNat']
  rw [hwb] at hpf cont
  refine N3.run S hp (w115 L) (show L.i 115 + 3 = L.i 118 by cases L <;> rfl) (show 0 < 3 ∧ L.i 115 + 3 ≤ 457 by cases L <;> decide) noWrites (N3.wf0 S) N3.start0 hpc3 fun st4 S' x ⟨e', _⟩ N4 hm4 hpc4 ↦ ?_
  subst e'
  have hc : (zr 0 32).eval (En c st3.data []) = decide (cap = 0) := by
    show CmpOp.apply .eq .W64 ((En c st3.data []).load 0 32 8) (BitVec.ofNat 64 0) = _
    rw [N3.frmLoad S hX [] (show 32 + 8 ≤ 976 by decide), word_eq0, W.size]
  simp only [PcOk, hc] at hpc4
  by_cases h0 : cap = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc4
    refine cont st4 σ3 (hpc4.trans (ec_label hp (wLabels L (120, 22) (by simp)))) ?_
    rw [vecBlock, ite_eq_left h0, List.append_nil]
    exact N4
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
  have hbl : vecBlock 48 cap w.toNat = [(w, 48 * cap)] := by rw [vecBlock, ite_eq_right h0, ofNat_toNat']
  rw [hbl] at hpf cont
  refine N4.run S hp (w118 L) (show L.i 118 + L.z = L.i 119 by cases L <;> rfl) (show 0 < L.z ∧ L.i 118 + L.z ≤ 457 by cases L <;> decide) noWrites (N4.wf0 S) N4.start0 hpc4 fun st5 S5 x ⟨e', _, hdi⟩ N5 hm5 hpc5 ↦ ?_
  subst e'
  refine N5.free S (b := (w, 48 * cap)) (N5.freeGot S hp (wCalls L).2 hpc5) ?_ hpf fun st6 σ6 hpc6 _ N6 ↦ cont st6 σ6 (hpc6.trans (L.after _ (by simp))) N6
  refine (hm5.regs _ _ hdi).trans ?_
  show (En c st4.data []).load 0 L.oPtr 8 = _
  rw [N4.frmLoad S hX [] (show L.oPtr + 8 ≤ 976 by cases L <;> decide), W.ptr, ofNat_toNat']

/-- **The witness freed** (68 to 120): its elements, then its buffer. -/
theorem Now.witness (S : Start c σ1 m1 all X) (hp : Placed ec k) (hX : ∀ o < 976, ¬ X (c.base + BitVec.ofNat 64 o)) (W : Wit .run c m1.dmem w n cap) (hpf : wBlocks m1.dmem w.toNat n cap <+: all) {σ : RtState} {st : MachineState} (N : Now c σ1 m1 all X [] σ st.data)
    (hpc : st.pc = Host.addrOf (k + 68)) (cont : ∀ st' σ', st'.pc = Host.addrOf (k + 120) → Now c σ1 m1 all X (wBlocks m1.dmem w.toNat n cap) σ' st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hnlt : n < 2 ^ 64 := by rw [← W.len]; exact Drop.wordOf8_lt _ _
  refine N.run S hp w68 rfl (by decide) noWrites (N.wf0 S) N.start0 hpc fun st1 S' x ⟨e', _⟩ N1 hm1 hpc1 ↦ ?_
  subst e'
  have hc : (zr 0 8).eval (En c st.data []) = decide (n = 0) := by
    show CmpOp.apply .eq .W64 ((En c st.data []).load 0 8 8) (BitVec.ofNat 64 0) = _
    rw [N.frmLoad S hX [] (by decide), word_eq0, show wordOf m1.dmem (c.base + BitVec.ofNat 64 8) 8 = n from W.len]
  simp only [PcOk, hc] at hpc1
  by_cases h0 : n = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1
    exact Now.buffer S hp hX W hpf (σ3 := σ) (by rw [h0]; exact N1) (hpc1.trans (ec_label hp (wLabels .run (115, 20) (by simp)))) cont
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  obtain ⟨ga, gw⟩ := N1.gotArea S
  have hwf : (En c st1.data [(gotAddr "free", 8)]).WF := N1.pt.wf S.legal (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact ga) (List.pairwise_singleton _ _)
  have hmG : Match (En c st1.data [(gotAddr "free", 8)]) sG st1.data := N1.start (rest := [(gotAddr "free", 8)]) (sz := [8]) (kr := []) (al := [(.label "free@GOTPCREL", 1, 0)]) rfl trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  refine N1.run S hp w70 rfl (by decide) noWrites hwf hmG hpc1 fun st2 S2 x ⟨e', _, h13, hbp⟩ N2 hm2 hpc2 ↦ ?_
  subst e'
  refine Now.elements S hp hX W hpf _ 0 σ st2 rfl (by omega) N2 (hpc2.trans (ec_label hp (wLabels .run (77, 10) (by simp)))) ?_ (hm2.regs _ _ h13) fun st3 σ3 hpc3 N3 ↦ N3.buffer S hp hX W hpf hpc3 cont
  refine (hm2.regs _ _ hbp).trans ?_
  show (En c st1.data [(gotAddr "free", 8)]).load 1 0 8 = _
  rw [load_area st1.data (rest := [(gotAddr "free", 8)]) (r := 0) rfl]
  show BitVec.ofNat 64 (wordOf st1.data.dmem (gotAddr "free" + 0#64) 8) = _
  rw [BitVec.add_zero, gw, ofNat_toNat']

end

#guard_axioms Now.witness

end ProverX64V3Clmul.Shim.ExecuteExit
