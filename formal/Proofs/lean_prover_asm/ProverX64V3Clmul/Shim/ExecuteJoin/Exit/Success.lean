import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.First
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute` returned a run, to the return (x86-64)

**`success_returns`**: `SuccessReturns`. From the return of `cpu::execute::execute` with a run the entry's code comes to its own return: it has written the run's words, with status 0, or only their number, with status 3; the run, the witness and the program are given back.

The parts of the way, each from its own start: the copy of the run (61), the witness (68), the number of the words (120), then the words and the drops (253, 266, 297, 352), or only the drops (130), and the return (243). `Since` is what all the parts have done to the process.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes fieldOf wBlocks)
open ProverAsm.Model.End.Repr (callRepr)
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.KeccakGkr (InBlocks eraseAll)
open ProverX64V3Clmul.Shim.Drop (Blk wordOf_eq_of)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call AtExecute AllPlaced RunWritten Returned SuccessReturns resultWords)

/-! ## The words of a run -/

/-- The elements of equal parts put one after the other. -/
theorem getD_flatMap {f : Nat → List Nat} {s : Nat} (hf : ∀ i, (f i).length = s) (n i t : Nat) (hi : i < n) (ht : t < s) : ((List.range n).flatMap f).getD (s * i + t) 0 = (f i).getD t 0 := by
  have hl : ∀ n, ((List.range n).flatMap f).length = s * n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf, Nat.mul_succ]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : i < n
    · rw [List.getD_append _ _ _ _ (by rw [hl]; exact Nat.lt_of_lt_of_le (by omega : s * i + t < s * i + s) (Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)))]
      exact ih h
    · obtain rfl : i = n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]
      simp

/-- **The words of a run, one by one.** -/
theorem resultWords_at (e : RunOf) : (resultWords e).length = 3 + 3 * e.mem.len + e.unconstrainedReads.length ∧ (resultWords e).getD 0 0 = e.cycles ∧ (resultWords e).getD 1 0 = e.mem.len ∧ (resultWords e).getD 2 0 = e.unconstrainedReads.length ∧
    (∀ i < e.mem.len, ∀ t < 3, (resultWords e).getD (3 + 3 * i + t) 0 = (limbWords (e.mem.word i)).getD t 0) ∧
    ∀ x < e.unconstrainedReads.length, (resultWords e).getD (3 + 3 * e.mem.len + x) 0 = e.unconstrainedReads.getD x 0 := by
  have hf : ∀ i, (limbWords (e.mem.word i)).length = 3 := fun i ↦ rfl
  have hl : ((List.range e.mem.len).flatMap fun i ↦ limbWords (e.mem.word i)).length = 3 * e.mem.len := by
    rw [List.length_flatMap]
    simp [hf, Nat.mul_comm]
  unfold resultWords
  refine ⟨by simp only [List.length_append, hl, List.length_cons, List.length_nil], rfl, rfl, rfl, fun i hi t ht ↦ ?_, fun x hx ↦ ?_⟩
  · rw [List.getD_append _ _ _ _ (by simp only [List.length_append, hl, List.length_cons, List.length_nil]; omega), List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rw [show 3 + 3 * i + t - [e.cycles, e.mem.len, e.unconstrainedReads.length].length = 3 * i + t by simp only [List.length_cons, List.length_nil]; omega]
    exact getD_flatMap hf _ _ _ hi ht
  · rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, hl, List.length_cons, List.length_nil]; omega)]
    congr 1
    simp only [List.length_append, hl, List.length_cons, List.length_nil]
    omega

section
variable [Host] {c : Call} {σ0 σ1 σ : RtState} {m0 m1 m out : MachineData} {ds d L : List Blk} {X : BitVec 64 → Prop}

/-! ## What the parts do -/

/-- **What the parts up to `m` have done to the process** since `m0`, the blocks `ds` given back. -/
structure Since (c : Call) (σ0 : RtState) (m0 : MachineData) (ds : List Blk) (σ : RtState) (m : MachineData) : Prop where
  eff : KeccakGkr.Frame c.rt σ0 σ (Out c) (InBlocks ds) m0 m
  live : σ.live = eraseAll ds σ0.live
  hole : HoleKept m0 m

/-- **The next part.** -/
theorem Since.step (F : Since c σ0 m0 ds σ1 m1) (S : Start c σ1 m1 L X) (N : Now c σ1 m1 L X d σ m) (hX : ∀ q, X q → Out c q) : Since c σ0 m0 (ds ++ d) σ m where
  eff := (F.eff.trans N.eff).mono (fun q h ↦ by
    rcases h with h | h | h
    · exact h
    · have h0 := rsp_facts S.legal
      rw [low_iff S.legal] at h
      right
      rw [KeccakGkr.inRange_num (KeccakGkr.toNat_sub_of_le (S := c.n) (by omega)) (by omega)]
      omega
    · exact hX q h) fun q h ↦ by
    rcases h with ⟨b, hb, h⟩ | ⟨b, hb, h⟩
    · exact ⟨b, List.mem_append_left _ hb, h⟩
    · exact ⟨b, List.mem_append_right _ hb, h⟩
  live := by rw [N.live, F.live, KeccakGkr.eraseAll_append]
  hole := F.hole.trans N.hole

/-- A byte of the frame below the return address may be written. -/
theorem frm_out (hc : c.Legal) {q : BitVec 64} (h1 : (rspOf c.m).toNat - 968 ≤ q.toNat) (h2 : q.toNat < (rspOf c.m).toNat) : Out c q := by
  have h0 := rsp_facts hc
  right
  rw [KeccakGkr.inRange_num (KeccakGkr.toNat_sub_of_le (S := c.n) (by omega)) (by omega)]
  omega

theorem xc_out (hc : c.Legal) : ∀ q, Xc c q → Out c q := fun q h ↦ by
  have h0 := rsp_facts hc
  rcases h with h | h
  · rw [KeccakGkr.inRange_num (frm_toNat hc (o := 16) (by omega) (.inl (by omega))) (by omega)] at h
    exact frm_out hc (by omega) (by omega)
  · rw [KeccakGkr.inRange_num (frm_toNat hc (o := 360) (by omega) (.inl (by omega))) (by omega)] at h
    exact frm_out hc (by omega) (by omega)

theorem outLen_out (hc : c.Legal) : ∀ q, OutLen c q → Out c q := fun q h ↦ .inl (.inl (by
  have hw := hc.outWrap
  unfold NoWrap at hw
  rw [outLen_toNat hc] at h
  rw [show ProverAsm.Statement.at' (reg c.m .rsi) 16 = reg c.m .rsi + BitVec.ofNat 64 16 from rfl, KeccakGkr.inRange_num (KeccakGkr.toNat_add_of_lt (by omega)) (by omega)]
  omega))

theorem xw_out (hc : c.Legal) : ∀ q, Xw c q → Out c q := fun q h ↦ by
  rcases h with h | h
  · have h0 := rsp_facts hc
    rw [loc_iff hc] at h
    exact frm_out hc (by omega) (by omega)
  · exact .inl (.inr h)

/-- **A word of the output that a part does not write.** -/
theorem Now.outWord (N : Now c σ1 m1 L X d σ m) (S : Start c σ1 m1 L X) {o : Nat} (ho : o + 8 ≤ 32) (hX : ∀ i < 8, ¬ X (reg c.m .rsi + BitVec.ofNat 64 (o + i))) : wordOf m.dmem (reg c.m .rsi + BitVec.ofNat 64 o) 8 = wordOf m1.dmem (reg c.m .rsi + BitVec.ofNat 64 o) 8 :=
  wordOf_eq_of fun i hi ↦ by
    rw [add_ofNat_add]
    exact N.out S (.inl (ProverAsm.Runtime.inRange_add (by omega))) (hX i hi)

theorem xc_off (hc : c.Legal) {o : Nat} (ho : o < 32) : ¬ Xc c (reg c.m .rsi + BitVec.ofNat 64 o) := fun h ↦ io_stk hc (.inl (ProverAsm.Runtime.inRange_add ho)) (xc_obj hc _ h)

theorem xw_off (hc : c.Legal) {o : Nat} (ho : o < 32) : ¬ Xw c (reg c.m .rsi + BitVec.ofNat 64 o) := by
  have hq : InRange (reg c.m .rsi) 32 (reg c.m .rsi + BitVec.ofNat 64 o) := ProverAsm.Runtime.inRange_add ho
  have h0 := rsp_facts hc
  rintro (h | h)
  · refine io_stk hc (.inl hq) ?_
    rw [loc_iff hc] at h
    rw [stk_iff hc]
    omega
  · exact (hc.out _ hq).1 h

theorem outLen_off (hc : c.Legal) {o : Nat} (ho : 24 ≤ o ∧ o < 32) : ¬ OutLen c (reg c.m .rsi + BitVec.ofNat 64 o) := fun h ↦ by
  have hw := hc.outWrap
  unfold NoWrap at hw
  rw [outLen_toNat hc, KeccakGkr.toNat_add_of_lt (by omega)] at h
  omega

omit [Host] in
/-- A word of the output, as the statement gives it. -/
theorem out_word (P : ∀ q, Obj c q → (m.dmem.get? q).isSome) {o v : Nat} (ho : o + 8 ≤ 32) (h : wordOf m.dmem (reg c.m .rsi + BitVec.ofNat 64 o) 8 = v) (hv : v < 2 ^ 64) : ProverAsm.Statement.WordAt (fun _ ↦ True) m.dmem (ProverAsm.Statement.at' (reg c.m .rsi) o) v :=
  ProverX64V3Clmul.KeccakGkr.Prove.natAt_of_wordAt ⟨fun i hi ↦ by
    rw [ProverAsm.Statement.at', add_ofNat_add]
    exact P _ (.inr (.inl (ProverAsm.Runtime.inRange_add (by omega)))), h⟩ (Nat.lt_of_lt_of_eq hv (by decide))

/-- **The words of the buffer**, as the statement gives them. -/
theorem words_at (hc : c.Legal) (P : ∀ q, Obj c q → (m.dmem.get? q).isSome) {ws : List Nat} (h0 : ws ≠ []) (hl : ws.length ≤ c.cap) (h : Bw c m.dmem (fun i ↦ ws.getD i 0) ws.length) : WordsAt (fun _ ↦ True) m.dmem c.buf ws := by
  have h1 : 0 < ws.length := List.length_pos_of_ne_nil h0
  have hw := buf_wrap hc (by omega)
  unfold NoWrap at hw
  refine ⟨by omega, fun i hi ↦ ?_⟩
  have e : ws.getD i 0 = ws[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hv := h i hi
  dsimp only at hv
  rw [e] at hv
  refine ProverX64V3Clmul.KeccakGkr.Prove.natAt_of_wordAt ⟨fun j hj ↦ ?_, hv⟩ ?_
  · rw [ProverAsm.Statement.at', add_ofNat_add]
    exact P _ (.inr (.inr (buf_io (by omega))))
  · rw [← hv]
    exact Nat.lt_of_lt_of_eq (Drop.wordOf8_lt _ _) (by decide)

/-! ## The return -/

variable {k kt kd kh kw : Nat} {σs σ' : RtState} {M H' : BitVec 64 → Prop} {t : Option GPowHdr} {p : ProverAsm.Model.Shim.Program} {bl ebl : List HeapBlock} {m2 : MachineData} {e : RunOf} {PR : ProverAsm.Model.End.ProgramRepr} {pb ub : BitVec 64} {P pcap ucap : Nat}
  {pg : Nat → BitVec 64} {len nr cyc : Nat} {cv : Nat → Nat → Nat} {rd : Nat → Nat} {sn : MachineState} {R : MachineState → Prop}

/-- **From the epilogue to the return** (243), with the blocks `ds` given back. -/
theorem to_return (B : After c k σs M t p bl m2 σ' H' m0) (hO : Handed c σs M t m2 σ' H' ebl) (hp : Placed ec k) (S : Start c σ1 m1 L X) (hX : ∀ o < 976, ¬ X (c.base + BitVec.ofNat 64 o))
    (hret : wordOf m1.dmem (c.base + BitVec.ofNat 64 968) 8 = wordOf c.m.dmem (rspOf c.m) 8) (hpops : ∀ s ∈ popped, wordOf m1.dmem (c.base + BitVec.ofNat 64 s.2) 8 = (reg c.m s.1).toNat)
    (N : Now c σ1 m1 L X d σ sn.data) {ds : List Blk} (F : Since c σ' m0 ds σ sn.data) (hds : ∀ b ∈ ds, b ∈ witBl c m2 ++ (ebl ++ bl)) (hpc : sn.pc = Host.addrOf (k + 243))
    (cont : ∀ out, BackFrom c.m out → Returned c out.data → out.data.dmem = sn.data.dmem → out.data.regs.get64 .rax = UnOp.apply .trunc .W32 (sn.data.regs.get64 .rbx) → R out) : Eventually (step1 Host.exe) R sn := by
  refine N.ret S hp hX hpc fun out h1 h2 h3 h4 h5 h6 ↦ .done _ (cont out ⟨?_, ?_⟩ ?_ h4 h6)
  · rw [h1, hret]
    have hc := S.legal
    refine (LibcWitness.retOf_word ⟨fun i hi ↦ ?_, ?_⟩).symm
    · have h := mapped_of_scratchRet hc.run.1 (frm_obj hc (o := 968 + i) (by omega))
      rwa [← add_ofNat_add, show c.base + BitVec.ofNat 64 968 = rspOf c.m from BitVec.sub_add_cancel _ _] at h
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Drop.wordOf8_lt _ _)]
  · rw [h2]
    show rspOf c.m - 968#64 + 976#64 = rspOf c.m + 8#64
    bv_omega
  · refine returned B (F.eff.congr h4) F.live (fun q hq hn ↦ by rw [h4]; exact F.hole q hq hn) (fun b hb ↦ B.gone hO b (hds b hb)) h3 fun r hr ↦ ?_
    have h := fun s hs ↦ (h5 s hs).trans (by rw [hpops s hs, BitVec.ofNat_toNat, BitVec.setWidth_eq] : _ = reg c.m s.1)
    cases r <;> first | exact h (.rbx, 920) (by simp) | exact h (.r12, 928) (by simp) | exact h (.r13, 936) (by simp) | exact h (.r14, 944) (by simp) | exact h (.r15, 952) (by simp) | exact h (.rbp, 960) (by simp) | cases hr

/-- The functions that the entry's own code calls are in the program. -/
theorem codes_placed (h : ListPlaced) (hp : Placed ec k) : ∃ kt kd kh kw, Codes k kt kd kh kw := by
  have at_ : ∀ (i j : Nat) {F : List (String × Program)} {l : String} {C : Program}, ProverAsm.Statement.X64.proverDirs[i]? = some F → F[j]? = some (l, C) → ∃ k, Placed C k := fun i j F l C hF hC ↦
    h (l, C) (List.mem_flatten.mpr ⟨F, List.mem_of_getElem? hF, List.mem_of_getElem? hC⟩)
  obtain ⟨kt, h1⟩ : ∃ k, Placed ProverX64V3Clmul.Execute.TraceTraceTrace2.code k := at_ 2 86 rfl rfl
  obtain ⟨kw, h2⟩ : ∃ k, Placed ProverX64V3Clmul.Execute.MemoryWord.code k := at_ 2 56 rfl rfl
  obtain ⟨kd, h3⟩ : ∃ k, Placed ProverX64V3Clmul.Isa.ProgramProgramProgram.code k := at_ 4 31 rfl rfl
  obtain ⟨kh, h4⟩ : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintHashMap.code k := at_ 4 19 rfl rfl
  exact ⟨kt, kd, kh, kw, hp, h1, h3, h4, h2⟩

/-- A part that writes no object. -/
abbrev X0 (_ : BitVec 64) : Prop := False

/-- **From the number of the words to the return where the buffer is too small.** -/
theorem small_end (B : After c k σs M t p bl m2 σ' H' m0) (hO : Handed c σs M t m2 σ' H' ebl) (K : Codes k kt kd kh kw) (S : Start c σ1 sn.data (ebl ++ bl) X0) (D : Data c σ1 sn.data [] (ebl ++ bl) PR p bl pb ub P pcap ucap pg len nr cyc cv rd)
    (F : Since c σ' m0 (witBl c m2) σ1 sn.data) (hpc : sn.pc = Host.addrOf (k + 130))
    (cont : ∀ out, BackFrom c.m out → Returned c out.data → (∀ q, Io c q → out.data.dmem.get? q = sn.data.dmem.get? q) → (∀ q, Obj c q → (out.data.dmem.get? q).isSome) → ProverAsm.Statement.status out.data = 3 → R out) : Eventually (step1 Host.exe) R sn := by
  have hL := D.blocks
  have S' := S
  have Z := D.consts
  rw [List.nil_append, hL] at Z
  rw [hL] at S'
  refine Now.small S' K Z (fun _ _ h ↦ h) D.objs S'.now hpc fun s1 σ2 pc1 N1 hb ↦ ?_
  rw [← hL] at N1
  refine to_return B hO K.entry S (fun _ _ h ↦ h) D.ret D.pops N1 (F.step S N1 fun _ h ↦ h.elim) (fun _ h ↦ h) pc1 fun out h1 h2 h3 h4 ↦ cont out h1 h2 (fun q hq ↦ ?_) (fun q hq ↦ ?_) ?_
  · rw [h3]
    exact N1.out S hq fun h ↦ h
  · rw [h3]
    exact (N1.pt.obj q hq).1
  · show (out.data.regs.get64 .rax).toNat % 2 ^ 32 = 3
    rw [h4, hb]
    decide

/-- **From the end of the words to the return.** -/
theorem fits_end (B : After c k σs M t p bl m2 σ' H' m0) (hO : Handed c σs M t m2 σ' H' ebl) (K : Codes k kt kd kh kw) (S : Start c σ1 sn.data (ebl ++ bl) X0) (D : Data c σ1 sn.data [] (ebl ++ bl) PR p bl pb ub P pcap ucap pg len nr cyc cv rd)
    (F : Since c σ' m0 (witBl c m2) σ1 sn.data) (hpc : sn.pc = Host.addrOf (k + 352)) (h14 : sn.data.regs.get64 .r14 = ub)
    (cont : ∀ out, BackFrom c.m out → Returned c out.data → (∀ q, Io c q → out.data.dmem.get? q = sn.data.dmem.get? q) → (∀ q, Obj c q → (out.data.dmem.get? q).isSome) → ProverAsm.Statement.status out.data = 0 → R out) : Eventually (step1 Host.exe) R sn := by
  have hL := D.blocks
  have S' := S
  have Z := D.consts
  rw [List.nil_append, hL] at Z
  rw [hL] at S'
  refine Now.fits S' K Z (fun _ _ h ↦ h) D.objs S'.now hpc h14 fun s1 σ2 pc1 N1 hb ↦ ?_
  rw [← hL] at N1
  refine to_return B hO K.entry S (fun _ _ h ↦ h) D.ret D.pops N1 (F.step S N1 fun _ h ↦ h.elim) (fun _ h ↦ h) pc1 fun out h1 h2 h3 h4 ↦ cont out h1 h2 (fun q hq ↦ ?_) (fun q hq ↦ ?_) ?_
  · rw [h3]
    exact N1.out S hq fun h ↦ h
  · rw [h3]
    exact (N1.pt.obj q hq).1
  · show (out.data.regs.get64 .rax).toNat % 2 ^ 32 = 0
    rw [h4, hb]
    decide

/-! ## The whole way -/

/-- **The parts from the run's copy to the return.** -/
theorem to_end (B : After c k σs M t p bl m2 σ' H' m0) (hO : Handed c σs M t m2 σ' H' ebl) (K : Codes k kt kd kh kw) (S : Start c σ1 sn.data (ebl ++ bl) (OutLen c))
    (D : Data c σ1 sn.data [] (ebl ++ bl) PR p bl pb ub P pcap ucap pg e.mem.len e.unconstrainedReads.length e.cycles (fun i t ↦ (limbWords (e.mem.word i)).getD t 0) (fun x ↦ e.unconstrainedReads.getD x 0))
    (F : Since c σ' m0 (witBl c m2) σ1 sn.data) (hpc : sn.pc = Host.addrOf (k + 120)) (hptr : wordOf sn.data.dmem (c.base + BitVec.ofNat 64 16) 8 = (reg c.m .rsi).toNat) (hlt : 3 + 3 * e.mem.len + e.unconstrainedReads.length < 2 ^ 64)
    (h24 : wordOf sn.data.dmem (reg c.m .rsi + BitVec.ofNat 64 24) 8 = 0) (hbuf : ∀ q, InRange c.buf (8 * c.cap) q → sn.data.dmem.get? q = c.m.dmem.get? q) :
    Eventually (step1 Host.exe) (fun out ↦ BackFrom c.m out ∧ RunWritten c e out.data ∧ Returned c out.data) sn := by
  have hc := S.legal
  have hp := K.entry
  obtain ⟨wl, w0, w1, w2, wc, wr⟩ := resultWords_at e
  have out8 : ∀ {a : DataMem} {b : DataMem}, (∀ q, Io c q → a.get? q = b.get? q) → ∀ o, o + 8 ≤ 32 → wordOf a (reg c.m .rsi + BitVec.ofNat 64 o) 8 = wordOf b (reg c.m .rsi + BitVec.ofNat 64 o) 8 := fun h o ho ↦ wordOf_eq_of fun i hi ↦ by
    rw [add_ofNat_add]
    exact h _ (.inl (ProverAsm.Runtime.inRange_add (by omega)))
  refine S.now.length S hp ⟨hptr, D.buf, D.cap⟩ D.memLen D.num hlt hpc fun s3 pc3 N3 hlen hax hcx hdx hsi hdi ↦ ?_
  have F3 : Since c σ' m0 (witBl c m2) σ1 s3.data := by simpa using F.step S N3 (outLen_out hc)
  have D3 := D.step (d := []) S N3 fun _ h ↦ .inl h
  have h243 : wordOf s3.data.dmem (reg c.m .rsi + BitVec.ofNat 64 24) 8 = 0 := (N3.outWord S (by omega) fun i hi ↦ outLen_off hc (by omega)).trans h24
  by_cases hfit : 3 + 3 * e.mem.len + e.unconstrainedReads.length ≤ c.cap
  · -- the words are written
    rw [ite_eq_left hfit] at pc3
    have S3 : Start c σ1 s3.data (ebl ++ bl) (Xw c) := N3.next (d := []) S (xw_obj hc)
    have b := runBl_mem (c := c) (d := s3.data.dmem) (bl := bl) (pb := pb) (ub := ub) (P := P) (pcap := pcap) (ucap := ucap) (pg := pg)
    rw [← D3.blocks] at b
    obtain ⟨b1, b2, b3, -, -⟩ := b
    have hpl := D3.objs.pages.le
    have hnl := D3.numLe
    refine S3.now.header S3 hp D3.buf D3.cycles hfit pc3 hax hcx hdx hsi hdi (w := fun i ↦ (resultWords e).getD i 0) w0 w1 w2 fun s4 pc4 N4 h48 h424 hbw4 hsi4 ↦ ?_
    refine N4.cells S3 K D3.consts D3.objs.pages D3.cells (fun h ↦ b2 (by omega)) b1 hfit wc pc4 h48 h424 hbw4 hsi4 fun s5 σ5 pc5 N5 hbw5 own5 ↦ ?_
    refine N5.reads S3 hp ⟨hnl, fun h ↦ b3 (by omega), hfit, fun x hx ↦ (wr x hx).trans (D3.reads x hx).symm⟩ D3.objs.uptr pc5 hbw5 own5 fun s6 pc6 N6 hbw6 h14 ↦ ?_
    have F6 : Since c σ' m0 (witBl c m2) σ5 s6.data := by simpa using F3.step S3 N6 (xw_out hc)
    refine fits_end B hO K (N6.next (d := []) S3 fun _ h ↦ h.elim) (D3.step (d := []) S3 N6 fun _ h ↦ .inr h) F6 pc6 h14 fun out h1 h2 hio hob hst ↦ ⟨h1, ⟨⟨?_, ?_⟩, ?_⟩, h2⟩
    · rw [wl]
      exact out_word hob (by omega) ((out8 hio 16 (by omega)).trans ((N6.outWord S3 (by omega) fun i hi ↦ xw_off hc (by omega)).trans hlen)) hlt
    · exact out_word hob (by omega) ((out8 hio 24 (by omega)).trans ((N6.outWord S3 (by omega) fun i hi ↦ xw_off hc (by omega)).trans h243)) (by decide)
    · rw [ite_eq_right (by rw [wl]; omega)]
      refine ⟨hst, words_at hc hob (fun h ↦ ?_) (by rw [wl]; exact hfit) ?_⟩
      · rw [h] at wl
        simp at wl
        omega
      · rw [wl]
        exact hbw6.keep hfit fun q hq ↦ hio q (.inr hq)
  · -- the buffer is too small
    rw [ite_eq_right hfit] at pc3
    refine small_end B hO K (N3.next (d := []) S fun _ h ↦ h.elim) D3 F3 pc3 fun out h1 h2 hio hob hst ↦ ⟨h1, ⟨⟨?_, ?_⟩, ?_⟩, h2⟩
    · rw [wl]
      exact out_word hob (by omega) ((out8 hio 16 (by omega)).trans hlen) hlt
    · exact out_word hob (by omega) ((out8 hio 24 (by omega)).trans h243) (by decide)
    · rw [ite_eq_left (by rw [wl]; omega)]
      refine ⟨hst, fun q hq ↦ (hio q (.inr hq)).trans ((N3.out S (.inr hq) fun h ↦ ?_).trans (hbuf q hq))⟩
      refine (hc.out q ?_).1 hq
      have hw := hc.outWrap
      unfold NoWrap at hw
      rw [outLen_toNat hc] at h
      rw [out_toNat hc]
      omega

/-- RSP after the call. -/
theorem back_rsp (B : After c k σs M t p bl m2 σ' H' sn.data) (back : BackFrom m2 sn) : rspOf sn.data = c.base := by
  have h1 := back.2
  rw [B.at_.frame.rsp] at h1
  rw [h1]
  unfold Call.base ExecuteJoin.entryFrame
  generalize rspOf c.m = r
  bv_omega

/-- **The run's buffer of reads bounds the number of the words.** -/
theorem words_lt (S : Start c σ1 m L X) (D : Data c σ1 m [] (ebl ++ bl) PR p bl pb ub P pcap ucap pg len nr cyc cv rd) (hL : ∀ b ∈ ebl ++ bl, b ∈ L) (hlen : len < 2 ^ 33) : 3 + 3 * len + nr < 2 ^ 64 := by
  have hcap := D.numLe
  by_cases hu : ucap = 0
  · omega
  have hb : (ub, 4 * ucap) ∈ ebl ++ bl := by
    rw [D.blocks]
    exact runBl_mem.2.2.1 hu
  have hn := (S.pt.rt.2.1.2.2 _ (S.live _ (hL _ hb))).2.2.2.1
  dsimp only at hn
  omega

/-- The next part after one that gave no block back. -/
theorem next_same (N : Now c σ1 m1 L X [] σ m) (S : Start c σ1 m1 L X) {X' : BitVec 64 → Prop} (hX : ∀ q, X' q → Obj c q) : Start c σ m L X' := N.next (d := []) S hX

/-- R15 has the output's address after the call. -/
theorem after_r15 (B : After c k σs M t p bl m2 σ' H' m0) : m0.regs.get64 .r15 = reg c.m .rsi := (B.step.post.1.1 .r15 rfl).trans B.at_.out.1

/-- No part yet. -/
theorem since_refl (S : Start c σ1 m1 L X) : Since c σ1 m1 [] σ1 m1 := ⟨KeccakGkr.Frame.refl (S.pt.rtPre S.legal), rfl, HoleKept.refl _⟩

/-- The output's bytes after the witness is freed are as at the call. -/
theorem io_back (B : After c k σs M t p bl m2 σ' H' m0) {σ2 : RtState} {d1 d2 : List Blk} (S0 : Start c σ' m0 d1 (Xc c)) (N1 : Now c σ' m0 d1 (Xc c) [] σ1 m1) (S1 : Start c σ1 m1 d2 X0) (N2 : Now c σ1 m1 d2 X0 d σ2 m) : ∀ q, Io c q → m.dmem.get? q = m2.dmem.get? q := fun q hq ↦
  (N2.out S1 hq fun h ↦ h).trans ((N1.out S0 hq fun h ↦ io_stk B.legal hq (xc_obj B.legal q h)).trans (B.io hq))

/-- The output's address stays at 16(%rsp). -/
theorem ptr_kept (S : Start c σ1 m1 L X0) (N : Now c σ1 m1 L X0 d σ m) {v : Nat} (h : wordOf m1.dmem (c.base + BitVec.ofNat 64 16) 8 = v) : wordOf m.dmem (c.base + BitVec.ofNat 64 16) 8 = v := by
  refine (wordOf_eq_of fun i hi ↦ ?_).trans h
  rw [add_ofNat_add]
  exact N.frm S (o := 16 + i) (by omega) fun h ↦ h

/-- The output's `fault_pc` stays 0. -/
theorem zero_kept (B : After c k σs M t p bl m2 σ' H' m0) (io : ∀ q, Io c q → m.dmem.get? q = m2.dmem.get? q) : wordOf m.dmem (reg c.m .rsi + BitVec.ofNat 64 24) 8 = 0 := by
  have h := (ProverX64V3Clmul.KeccakGkr.Prove.wordAt_of_natAt B.at_.out.2.2).2
  rw [ProverAsm.Statement.at'] at h
  refine (wordOf_eq_of fun i hi ↦ ?_).trans h
  rw [add_ofNat_add]
  exact io _ (.inl (ProverAsm.Runtime.inRange_add (by omega)))

/-- **The parts from the return of `cpu::execute::execute` to the return**, for a run in its slot. -/
theorem from_back (B : After c k σs M t p bl m2 σ' H' sn.data) (hO : Handed c σs M t m2 σ' H' ebl) (K : Codes k kt kd kh kw) (back : BackFrom m2 sn) (hne : wordOf sn.data.dmem (c.base + BitVec.ofNat 64 64) 8 ≠ 2 ^ 64 - 1) {g : RunPtrs}
    (Rn : RunAt sn.data.dmem (c.base + BitVec.ofNat 64 64) (withPages e P) g) (hE : ebl = runBlocks sn.data.dmem (c.base + BitVec.ofNat 64 64) (withPages e P) g) (hP : e.mem.pages ≤ P) (hlen : e.mem.len < 2 ^ 33)
    (hz : ∀ i, e.mem.pages ≤ i / ProverAsm.Model.Execute.page → (e.mem.cells i).word = 0) : Eventually (step1 Host.exe) (fun out ↦ BackFrom c.m out ∧ RunWritten c e out.data ∧ Returned c out.data) sn := by
  have hc := B.legal
  have hp := K.entry
  have A := B.at_
  have S0 := B.start hO (back_rsp B back)
  refine Now.copy S0 hp (back.1.trans A.frame.ret) hne (after_r15 B) fun s1 pc1 N1 h16 hcp ↦ ?_
  obtain ⟨W, hW⟩ := B.wit S0 N1
  have D1 := B.data S0 N1 hcp Rn hE hP hz
  have F1 : Since c σ' sn.data [] σ' s1.data := (since_refl S0).step S0 N1 (xc_out hc)
  have S1 : Start c σ' s1.data (witBl c m2 ++ (ebl ++ bl)) X0 := next_same N1 S0 fun _ h ↦ h.elim
  refine S1.now.witness S1 hp (fun _ _ h ↦ h) W (by rw [hW]; exact List.prefix_append _ _) pc1 fun s2 σ2 pc2 N2 ↦ ?_
  rw [hW] at N2
  have D2 := D1.step S1 N2 fun _ h ↦ h.elim
  have F2 := F1.step S1 N2 fun _ h ↦ h.elim
  rw [List.nil_append] at F2
  have io := io_back B S0 N1 S1 N2
  have S2 := N2.next S1 (outLen_obj hc)
  have hlt := words_lt S2 D2 (fun _ h ↦ h) hlen
  exact to_end B hO K S2 D2 F2 pc2 (ptr_kept S1 N2 h16) hlt (zero_kept B io) fun q hq ↦ (io q (.inr hq)).trans (A.buffer q hq)

omit [Host] in
/-- The first word of the slot. -/
theorem slot_word {d : DataMem} {v : Nat} (h : fieldOf d (c.base + 64#64) 0 ≠ v) : wordOf d (c.base + BitVec.ofNat 64 64) 8 ≠ v := fun h' ↦ h (by
  unfold fieldOf
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
  exact h')

/-- **`SuccessReturns`.** From `cpu::execute::execute`'s return with a run, the entry's code writes the run's words, or only their number, gives back the run, the witness and the program, and returns with status 0 or 3. -/
theorem success_returns : SuccessReturns := by
  intro c k σ M t p bl m2 e st hl hp hc A hrun back hB
  obtain ⟨σ', H', ebl, SS, HO, hres⟩ := hB
  obtain ⟨kt, kd, kh, kw, K⟩ := codes_placed hl.1 hp
  obtain ⟨hmem, hz⟩ := ran_cells hc.valid A.made hrun
  rw [A.result] at hres
  obtain ⟨hne, P, hPo, g, R, hE, -⟩ := hres
  exact from_back ⟨hc, A, SS⟩ HO K back (slot_word hne) R hE hPo.1 hmem hz

end

end ProverX64V3Clmul.Shim.ExecuteExit

#guard_axioms ProverX64V3Clmul.Shim.ExecuteExit.success_returns
