import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Witness
import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Drops
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: the run freed (x86-64)

The code has this twice, with other registers: after the run's words (352), and where the buffer is too small (130).

- `PageCode`, `Now.pages`: the loop that frees the pages;
- `OptCode`, `Now.opt`: a `Vec`'s buffer freed, if it has one.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.ProveExec.Sites
open ProverX64V3Clmul.Shim.Drop (Blk Within notin_of_pfx within_add and_self_eq0)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call entryFrame)

/-- The start of the loop's block that reads a page's pointer. -/
abbrev sP (buf idx : Reg64) : SState := init [976, 8] [(.rsp, .ptr 0 0)] [] [] [(.bin .add .W64 (.reg buf) (.bin .mul .W64 (.reg idx) (.lit 8)), 1, 0)]

/-- **The code of a loop that frees the pages**: the test at `iE` (to `lE` if there are none), the counter's start at `i0`, the loop at `iL`, its test at `iC`, and the end at `iN`. It keeps `ks`. -/
structure PageCode (buf cnt idx fr : Reg64) (ks : List Reg64) (iE nE i0 n0 iL nL iC nC iN : Nat) (lE lL : Label) : Prop where
  xE : Runs (sl ec iE nE) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 376 8) (.load 0 376 8)) (.lit 0)) lE ∧ S'.reg buf = some (.load 0 368 8) ∧ S'.reg cnt = some (.load 0 376 8) ∧ keepB s0 ks S' = true
  x0 : Runs (sl ec i0 n0) sG fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.reg idx = some (.lit 0) ∧ S'.reg fr = some (.load 1 0 8) ∧ keepB sG (buf :: cnt :: ks) S' = true
  xL : Runs (sl ec iL nL) (sP buf idx) fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.reg .rdi = some (.load 1 0 8) ∧ S'.reg idx = some (.bin .add .W64 (.reg idx) (.lit 1)) ∧ keepB (sP buf idx) (fr :: buf :: cnt :: ks) S' = true
  call : callOk ec (iL + nL) (regS fr "free") "free" = true
  xC : Runs (sl ec iC nC) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.not (.cmp .eq .W64 (.reg cnt) (.reg idx))) lL ∧ keepB s0 (idx :: fr :: buf :: cnt :: ks) S' = true
  next : iE + nE = i0 ∧ i0 + n0 = iL ∧ iL + nL + 1 = iC ∧ iC + nC = iN ∧ 0 < nE ∧ 0 < n0 ∧ 0 < nL ∧ 0 < nC ∧ iN ≤ 457
  labels : ec[iN]? = some (.label lE) ∧ ec[iL]? = some (.label lL)
  saved : (idx :: fr :: buf :: cnt :: ks).all calleeSaved = true

/-- **The code that frees a `Vec`'s buffer**: the test of its capacity, at the frame's byte `o`, its pointer `v` in RDI, the call. It keeps `ks`. -/
structure OptCode (ks : List Reg64) (i n j m e o : Nat) (v : Sym) (l : Label) : Prop where
  xT : Runs (sl ec i n) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .cond (zr 0 o) l ∧ keepB s0 ks S' = true
  xS : Runs (sl ec j m) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ S'.reg .rdi = some v ∧ keepB s0 ks S' = true
  call : callOk ec (j + m) (gotS "free@GOTPCREL" "free") "free" = true
  next : i + n = j ∧ j + m + 1 = e ∧ 0 < n ∧ 0 < m ∧ e ≤ 457 ∧ o + 8 ≤ 976
  label : ec[e]? = some (.label l)
  saved : ks.all calleeSaved = true

/-! ## The two places -/

theorem pagesSmall : PageCode .rbx .r14 .r15 .r12 [] 130 4 134 3 137 3 141 2 143 ".LLeanvmProverExecute_26" ".LLeanvmProverExecute_25" := by
  constructor <;> decide +kernel

theorem pagesFits : PageCode .rbx .r15 .r12 .r13 [.r14] 352 5 357 3 360 4 365 2 367 ".LLeanvmProverExecute_83" ".LLeanvmProverExecute_82" := by
  constructor <;> decide +kernel

theorem bufSmall : OptCode [.rbx] 143 3 146 1 148 360 (.reg .rbx) ".LLeanvmProverExecute_28" := by
  constructor <;> decide +kernel

theorem readsSmall : OptCode [] 148 3 151 1 153 392 (.load 0 400 8) ".LLeanvmProverExecute_30" := by
  constructor <;> decide +kernel

theorem bufFits : OptCode [.rbx, .r14] 367 3 370 2 373 360 (.reg .rbx) ".LLeanvmProverExecute_85" := by
  constructor <;> decide +kernel

theorem readsFits : OptCode [.r14] 373 3 376 2 379 392 (.reg .r14) ".LLeanvmProverExecute_87" := by
  constructor <;> decide +kernel

section
variable [Host] {c : Call} {σ1 : RtState} {m1 : MachineData} {all : List Blk} {X : BitVec 64 → Prop} {k : Nat} {R : MachineState → Prop} {d0 : List Blk} {σ : RtState} {st : MachineState}

/-- **A `Vec`'s buffer freed**, if it has one. -/
theorem Now.opt (S : Start c σ1 m1 all X) (hp : Placed ec k) (hX : ∀ o < 976, ¬ X (c.base + BitVec.ofNat 64 o)) {ks : List Reg64} {i n j m e o : Nat} {v : Sym} {l : Label} (C : OptCode ks i n j m e o v l) {cap sz : Nat} {p : BitVec 64}
    (hcap : wordOf m1.dmem (c.base + BitVec.ofNat 64 o) 8 = cap) (N : Now c σ1 m1 all X d0 σ st.data) (hpc : st.pc = Host.addrOf (k + i)) (hpf : d0 ++ (if cap = 0 then [] else [(p, sz * cap)]) <+: all)
    (hv : ∀ m, Now c σ1 m1 all X d0 σ m → (∀ r ∈ ks, m.regs.get64 r = st.data.regs.get64 r) → v.eval (En c m []) = p)
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + e) → Now c σ1 m1 all X (d0 ++ (if cap = 0 then [] else [(p, sz * cap)])) σ' st'.data → (∀ r ∈ ks, st'.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨e1, e2, n1, n2, n3, n4⟩ := C.next
  refine N.run S hp C.xT e1 ⟨n1, by omega⟩ noWrites (N.wf0 S) N.start0 hpc fun st1 S' x ⟨e', hk⟩ N1 hm1 hpc1 ↦ ?_
  subst e'
  have hks := keepB_reg hk N.start0 hm1
  have hc : (zr 0 o).eval (En c st.data []) = decide (cap = 0) := by
    show CmpOp.apply .eq .W64 ((En c st.data []).load 0 o 8) (BitVec.ofNat 64 0) = _
    rw [N.frmLoad S hX [] n4, word_eq0, hcap]
  simp only [PcOk, hc] at hpc1
  by_cases h0 : cap = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1
    refine cont st1 σ (hpc1.trans (ec_label hp C.label)) ?_ hks
    rw [ite_eq_left h0, List.append_nil]
    exact N1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  rw [ite_eq_right h0] at hpf cont
  refine N1.run S hp C.xS rfl ⟨n2, by omega⟩ noWrites (N1.wf0 S) N1.start0 hpc1 fun st2 S2 x ⟨e', hdi, hk2⟩ N2 hm2 hpc2 ↦ ?_
  subst e'
  refine N2.free S (b := (p, sz * cap)) (N2.freeGot S hp C.call hpc2) ((hm2.regs _ _ hdi).trans (hv _ N1 hks)) hpf fun st3 σ3 hpc3 hr3 N3 ↦ cont st3 σ3 ?_ N3 fun r hr ↦ ?_
  · rw [hpc3, ← e2, Nat.add_assoc]
  · exact (saved_sub C.saved hr3 r hr).trans ((keepB_reg hk2 N1.start0 hm2 r hr).trans (hks r hr))

/-- **The pages in the frame**: their number `P` at 376(%rsp), the buffer `pb` of their pointers at 368(%rsp). -/
structure Pages (c : Call) (d : DataMem) (pb : BitVec 64) (P cap : Nat) (pg : Nat → BitVec 64) : Prop where
  ptr : wordOf d (c.base + BitVec.ofNat 64 368) 8 = pb.toNat
  num : wordOf d (c.base + BitVec.ofNat 64 376) 8 = P
  le : P ≤ cap
  page : ∀ p < P, wordOf d (pb + BitVec.ofNat 64 (8 * p)) 8 = (pg p).toNat

/-- The blocks of the first `P` pages. -/
abbrev pageBl (pg : Nat → BitVec 64) (P : Nat) : List Blk := (List.range P).map fun p ↦ (pg p, 32 * 2 ^ 16)

omit [Host] in
theorem pageBl_succ (pg : Nat → BitVec 64) (P : Nat) : pageBl pg (P + 1) = pageBl pg P ++ [(pg P, 32 * 2 ^ 16)] := by
  simp [pageBl, List.range_succ]

omit [Host] in
theorem pageBl_prefix (pg : Nat → BitVec 64) {i n : Nat} (h : i ≤ n) : pageBl pg i <+: pageBl pg n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge n i with h' | h'
    · rw [show i = n + 1 by omega]
    · rw [pageBl_succ]
      exact (ih h').trans (List.prefix_append _ _)

section
variable {buf cnt idx fr : Reg64} {ks : List Reg64} {iE nE i0 n0 iL nL iC nC iN : Nat} {lE lL : Label} {pb : BitVec 64} {P cap : Nat} {pg : Nat → BitVec 64}

/-- **The loop over the pages**, from page `i`. -/
theorem Now.pageLoop (S : Start c σ1 m1 all X) (hp : Placed ec k) (C : PageCode buf cnt idx fr ks iE nE i0 n0 iL nL iC nC iN lE lL) (G : Pages c m1.dmem pb P cap pg) (hpf : d0 ++ pageBl pg P <+: all) (hB : (pb, 8 * cap) ∈ all)
    (hBd : (pb, 8 * cap) ∉ d0 ++ pageBl pg P) (N0 : Nat) : ∀ (i : Nat) (σ : RtState) (st : MachineState), P - i = N0 → i < P → Now c σ1 m1 all X (d0 ++ pageBl pg i) σ st.data → st.pc = Host.addrOf (k + iL) →
    st.data.regs.get64 fr = addrOf "free" → st.data.regs.get64 buf = pb → st.data.regs.get64 cnt = BitVec.ofNat 64 P → st.data.regs.get64 idx = BitVec.ofNat 64 i →
    (∀ st' σ', st'.pc = Host.addrOf (k + iN) → Now c σ1 m1 all X (d0 ++ pageBl pg P) σ' st'.data → (∀ r ∈ buf :: ks, st'.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st := by
  induction N0 with
  | zero => intro i σ st h1 h2; omega
  | succ N0 ih =>
  intro i σ st hN hi N hpc hfr hbuf hcnt hidx cont
  obtain ⟨-, -, e3, e4, -, -, n3, n4, n5⟩ := C.next
  have hPlt : P < 2 ^ 64 := by rw [← G.num]; exact Drop.wordOf8_lt _ _
  have hle := G.le
  have hpi : d0 ++ pageBl pg (i + 1) <+: all := ((List.prefix_append_right_inj d0).mpr (pageBl_prefix _ hi)).trans hpf
  have hBi : (pb, 8 * cap) ∉ d0 ++ pageBl pg i := fun h ↦ hBd (((List.prefix_append_right_inj d0).mpr (pageBl_prefix _ hi.le)).subset h)
  have hwr : NoWrap pb (8 * cap) := (S.pt.rt.2.1.2.2 _ (S.live _ hB)).2.1
  have hw : Within (pb + BitVec.ofNat 64 (8 * i)) 8 pb (8 * cap) := within_add hwr (by omega) (by decide)
  have hwf : (En c st.data [(pb + BitVec.ofNat 64 (8 * i), 8)]).WF :=
    N.pt.wf S.legal (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact N.blkArea S hB hBi hw (by decide)) (List.pairwise_singleton _ _)
  have hal : (Sym.bin .add .W64 (.reg buf) (.bin .mul .W64 (.reg idx) (.lit 8))).eval (En c st.data [(pb + BitVec.ofNat 64 (8 * i), 8)]) = pb + BitVec.ofNat 64 (8 * i) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 buf) (BinOp.apply .mul .W64 (st.data.regs.get64 idx) (BitVec.ofNat 64 8)) = _
    rw [hbuf, hidx, add64]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have hm : Match (En c st.data [(pb + BitVec.ofNat 64 (8 * i), 8)]) (sP buf idx) st.data :=
    N.start (rest := [(pb + BitVec.ofNat 64 (8 * i), 8)]) (sz := [8]) (kr := []) (al := [(.bin .add .W64 (.reg buf) (.bin .mul .W64 (.reg idx) (.lit 8)), 1, 0)]) rfl trivial ⟨hal.trans (BitVec.add_zero _).symm, trivial⟩
  refine N.run S hp C.xL rfl ⟨n3, by omega⟩ noWrites hwf hm hpc fun st1 S' x ⟨e', hdi, hix, hk⟩ N1 hm1 hpc1 ↦ ?_
  subst e'
  have hks := keepB_reg hk hm hm1
  have hrdi : reg st1.data .rdi = pg i := by
    refine (hm1.regs _ _ hdi).trans ?_
    show (En c st.data [(pb + BitVec.ofNat 64 (8 * i), 8)]).load 1 0 8 = _
    rw [load_area st.data (rest := [(pb + BitVec.ofNat 64 (8 * i), 8)]) (r := 0) rfl]
    show BitVec.ofNat 64 (wordOf st.data.dmem (pb + BitVec.ofNat 64 (8 * i) + 0#64) 8) = _
    rw [BitVec.add_zero, N.blkWord S hB hBi hw, G.page i hi, ofNat_toNat']
  have hsucc : d0 ++ pageBl pg i ++ [(pg i, 32 * 2 ^ 16)] = d0 ++ pageBl pg (i + 1) := by rw [pageBl_succ, List.append_assoc]
  refine N1.free S (b := (pg i, 32 * 2 ^ 16)) (N1.freeReg S hp C.call ((hks fr (by simp)).trans hfr) hpc1) hrdi (by rw [hsucc]; exact hpi) fun st2 σ2 hpc2 hr2 N2 ↦ ?_
  rw [hsucc] at N2
  have hsv := saved_sub C.saved hr2
  have hidx2 : st2.data.regs.get64 idx = BitVec.ofNat 64 (i + 1) := by
    rw [hsv idx (by simp), hm1.regs _ _ hix]
    show BinOp.apply .add .W64 (st.data.regs.get64 idx) (BitVec.ofNat 64 1) = _
    rw [hidx, add64, ← BitVec.ofNat_add]
  have hk2 : ∀ r ∈ fr :: buf :: cnt :: ks, st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (hsv r (List.mem_cons_of_mem _ hr)).trans (hks r hr)
  refine N2.run S hp C.xC e4 ⟨n4, by omega⟩ noWrites (N2.wf0 S) N2.start0 (hpc2.trans (by rw [Nat.add_assoc, e3])) fun st3 S3 x ⟨e', hk3⟩ N3 hm3 hpc3 ↦ ?_
  subst e'
  have hks3 := keepB_reg hk3 N2.start0 hm3
  have hk4 : ∀ r ∈ fr :: buf :: cnt :: ks, st3.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (hks3 r (List.mem_cons_of_mem _ hr)).trans (hk2 r hr)
  have hc : (SBool.not (.cmp .eq .W64 (.reg cnt) (.reg idx))).eval (En c st2.data []) = !decide (P = i + 1) := by
    show (!CmpOp.apply .eq .W64 (st2.data.regs.get64 cnt) (st2.data.regs.get64 idx)) = _
    rw [hk2 cnt (by simp), hcnt, hidx2, eq64]
    congr 1
    exact decide_eq_decide.mpr (ofNat64_inj hPlt (by omega))
  simp only [PcOk, hc] at hpc3
  by_cases h1 : P = i + 1
  · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
    exact cont st3 σ2 hpc3 (by rw [h1]; exact N3) fun r hr ↦ hk4 r (by
      rcases List.mem_cons.mp hr with rfl | hr
      · simp
      · simp [hr])
  · simp only [h1, decide_false, Bool.not_false, ↓reduceIte] at hpc3
    refine ih (i + 1) σ2 st3 (by omega) (by omega) N3 (hpc3.trans (ec_label hp C.labels.2)) ((hk4 fr (by simp)).trans hfr) ((hk4 buf (by simp)).trans hbuf) ((hk4 cnt (by simp)).trans hcnt) ((hks3 idx (by simp)).trans hidx2)
      fun st' σ' h1 h2 h3 ↦ cont st' σ' h1 h2 fun r hr ↦ (h3 r hr).trans (hk4 r ?_)
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · simp [hr]

/-- **The pages freed**. -/
theorem Now.pages (S : Start c σ1 m1 all X) (hp : Placed ec k) (hX : ∀ o < 976, ¬ X (c.base + BitVec.ofNat 64 o)) (C : PageCode buf cnt idx fr ks iE nE i0 n0 iL nL iC nC iN lE lL) (G : Pages c m1.dmem pb P cap pg) (hpf : d0 ++ pageBl pg P <+: all)
    (hB : P ≠ 0 → (pb, 8 * cap) ∈ all ∧ (pb, 8 * cap) ∉ d0 ++ pageBl pg P) (N : Now c σ1 m1 all X d0 σ st.data) (hpc : st.pc = Host.addrOf (k + iE))
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + iN) → Now c σ1 m1 all X (d0 ++ pageBl pg P) σ' st'.data → (∀ r ∈ ks, st'.data.regs.get64 r = st.data.regs.get64 r) → st'.data.regs.get64 buf = pb → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨e1, e2, e3, e4, n1, n2, n3, n4, n5⟩ := C.next
  have hPlt : P < 2 ^ 64 := by rw [← G.num]; exact Drop.wordOf8_lt _ _
  refine N.run S hp C.xE e1 ⟨n1, by omega⟩ noWrites (N.wf0 S) N.start0 hpc fun st1 S' x ⟨e', hb, hn, hk⟩ N1 hm1 hpc1 ↦ ?_
  subst e'
  have hks := keepB_reg hk N.start0 hm1
  have hbuf : st1.data.regs.get64 buf = pb := (hm1.regs _ _ hb).trans (by show (En c st.data []).load 0 368 8 = _; rw [N.frmLoad S hX [] (by decide), G.ptr, ofNat_toNat'])
  have hcnt : st1.data.regs.get64 cnt = BitVec.ofNat 64 P := (hm1.regs _ _ hn).trans (by show (En c st.data []).load 0 376 8 = _; rw [N.frmLoad S hX [] (by decide), G.num])
  have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 376 8) (.load 0 376 8)) (.lit 0)).eval (En c st.data []) = decide (P = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((En c st.data []).load 0 376 8) ((En c st.data []).load 0 376 8)) (BitVec.ofNat 64 0) = _
    rw [N.frmLoad S hX [] (by decide), and_self_eq0, ofNat_word, G.num]
  simp only [PcOk, hc] at hpc1
  by_cases h0 : P = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1
    refine cont st1 σ (hpc1.trans (ec_label hp C.labels.1)) ?_ hks hbuf
    rw [h0]
    exact (List.append_nil d0).symm ▸ N1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  obtain ⟨ga, gw⟩ := N1.gotArea S
  have hwf : (En c st1.data [(gotAddr "free", 8)]).WF := N1.pt.wf S.legal (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact ga) (List.pairwise_singleton _ _)
  have hmG : Match (En c st1.data [(gotAddr "free", 8)]) sG st1.data := N1.start (rest := [(gotAddr "free", 8)]) (sz := [8]) (kr := []) (al := [(.label "free@GOTPCREL", 1, 0)]) rfl trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  refine N1.run S hp C.x0 e2 ⟨n2, by omega⟩ noWrites hwf hmG hpc1 fun st2 S2 x ⟨e', hi0, hfr, hk2⟩ N2 hm2 hpc2 ↦ ?_
  subst e'
  have hks2 := keepB_reg hk2 hmG hm2
  refine Now.pageLoop S hp C G hpf (hB h0).1 (hB h0).2 _ 0 σ st2 rfl (by omega) (by rw [show pageBl pg 0 = [] from rfl, List.append_nil]; exact N2) hpc2 ?_ ((hks2 buf (by simp)).trans hbuf) ((hks2 cnt (by simp)).trans hcnt) (hm2.regs _ _ hi0)
    fun st' σ' h1 h2 h3 ↦ cont st' σ' h1 h2 (fun r hr ↦ (h3 r (by simp [hr])).trans ((hks2 r (by simp [hr])).trans (hks r hr))) ((h3 buf (by simp)).trans ((hks2 buf (by simp)).trans hbuf))
  refine (hm2.regs _ _ hfr).trans ?_
  show (En c st1.data [(gotAddr "free", 8)]).load 1 0 8 = _
  rw [load_area st1.data (rest := [(gotAddr "free", 8)]) (r := 0) rfl]
  show BitVec.ofNat 64 (wordOf st1.data.dmem (gotAddr "free" + 0#64) 8) = _
  rw [BitVec.add_zero, gw, ofNat_toNat']

end

end

#guard_axioms Now.pages
#guard_axioms Now.opt
#guard_axioms pagesSmall

end ProverX64V3Clmul.Shim.ExecuteExit
