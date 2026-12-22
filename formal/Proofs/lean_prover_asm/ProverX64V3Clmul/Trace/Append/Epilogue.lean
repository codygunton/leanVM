module

public import ProverX64V3Clmul.Trace.Append.Prologue
public meta import ProverX64V3Clmul.Trace.Append.Between

/-!
# `RowSet::append`'s epilogue (x86-64)

After the `KECCAK` table's join (`.LBB507_634`), `Rows::append` ends as after every table's
(`Between.lean`): `IN_TASK` cleared, the chunks' lengths set, the table's length set to `end`, `dst`
and the tasks' `Vec` freed. The `KECCAK` table's copy differs from the others' in its registers (the
`RowSet` in R10, `end` in R11) and has no next table: after the second `free`, the function returns
(`.LBB507_644`: the frame popped, the callee-saved registers restored, `ret`).

The steps are `Between.lean`'s with these registers (`kb311_spec`, ...; the state between the walks
`KMid`). **`epilogue_spec`**: from `.LBB507_634` with what the step reads (`BHyp`) and the entry's
callee-saved registers and return address in the frame (`PSaved`), under `free`'s contract, the
machine returns to the entry's return address, RSP 8 above the entry's, the callee-saved registers
the entry's, with the step's memory (`BMem`) and the runtime as the two `free`s leave it.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- `.LBB507_634` to the return, blocks `b773` to `b783`. -/
def kecBSeg : List Directive :=
  b773 ++ (b774 ++ (b775 ++ (b776 ++ (b777 ++ (b778 ++ (b779 ++ (b780 ++ (b781 ++ (b782 ++ b783)))))))))

theorem kecBSeg_in_code : kecBSeg.IsInfixAt code b773Offset := by
  have h782 := isInfixAt_append_of' b782_in_code b782_next b783_in_code
  have h781 := isInfixAt_append_of' b781_in_code b781_next h782
  have h780 := isInfixAt_append_of' b780_in_code b780_next h781
  have h779 := isInfixAt_append_of' b779_in_code b779_next h780
  have h778 := isInfixAt_append_of' b778_in_code b778_next h779
  have h777 := isInfixAt_append_of' b777_in_code b777_next h778
  have h776 := isInfixAt_append_of' b776_in_code b776_next h777
  have h775 := isInfixAt_append_of' b775_in_code b775_next h776
  have h774 := isInfixAt_append_of' b774_in_code b774_next h775
  exact isInfixAt_append_of' b773_in_code b773_next h774

/-- `.LBB507_645`, blocks `b784` and `b785`. -/
def kecLSeg : List Directive := b784 ++ b785

theorem kecLSeg_in_code : kecLSeg.IsInfixAt code b784Offset :=
  isInfixAt_append_of' b784_in_code b784_next b785_in_code

/-- The cuts: the loop's first chunk, its next ones, the length's store, the second `free`, the
return. -/
def cutsK : List Nat := [15, 33, 41, 48, 54]

/-- `.LBB507_640`: region 1 the table's length (R10 the `RowSet`), region 2 `free`'s GOT slot. -/
def k317S : SState :=
  (initRo [2] [176, 8, 8] [(.rsp, .ptr 0 8)] [] [] [(.reg .r10, 1, -184), (.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- `.LBB507_644`: the frame from `F - 8` through the return address. -/
def k644S : SState := init [232] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk kecW311 := run kecBSeg (jumpTable kecBSeg) cutsK 0 (b311S 160)
sym_walk kecW403 := run kecLSeg (jumpTable kecLSeg) [] 0 b403S
sym_walk kecW314 := run kecBSeg (jumpTable kecBSeg) cutsK 15 b314S
sym_walk kecW316 := run kecBSeg (jumpTable kecBSeg) cutsK 33 b316S
sym_walk kecW317 := run kecBSeg (jumpTable kecBSeg) cutsK 41 k317S
sym_walk kecW319 := run kecBSeg (jumpTable kecBSeg) cutsK 48 b319S
sym_walk kecW644 := run kecBSeg (jumpTable kecBSeg) cutsK 54 k644S

@[expose] public section

theorem kecL403 : kecLSeg[0]? = some (.label ".LRowSetAppend_645") := rfl
theorem kecL314 : kecBSeg[15]? = some (.label ".LRowSetAppend_637") := rfl
theorem kecL317 : kecBSeg[41]? = some (.label ".LRowSetAppend_640") := rfl

section
variable [Kraken.Labels]

/-- **Before the frees**, the `KECCAK` table's registers: `BMid0` with R10 the `RowSet`, R11 `end`. -/
structure KMid (X : BCtx) (j : Nat) (m d : MachineData) : Prop extends BMid0 .r10 X j m d where
  r11 : reg d .r11 = BitVec.ofNat 64 X.E

end

section
variable [Host]

/-- At the loop's first chunk (`.LBB507_637`), chunk `j0`. -/
def K314 (kb : Nat) (X : BCtx) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (kb + 15) ∧ KMid X X.j0 m st.data ∧ X.j0 < X.C ∧
    reg st.data .r8 = centry X.cp X.j0 ∧ reg st.data .rdi = BitVec.ofNat 64 (16384 * X.j0) ∧
    reg st.data .rax = BitVec.ofNat 64 X.j0 ∧ reg st.data .rcx = X.cp ∧
    reg st.data .rdx = BitVec.ofNat 64 X.C

/-- At the loop's chunk `j` past the first (`.LBB507_639`). -/
def K316 (kb : Nat) (X : BCtx) (m : MachineData) (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (kb + 33) ∧ KMid X j m st.data ∧ X.j0 < j ∧ j < X.C ∧
    reg st.data .rsi = centry X.cp j ∧ reg st.data .rax = BitVec.ofNat 64 (X.E - 16384 * j) ∧
    reg st.data .rdi = BitVec.ofNat 64 (X.E - 16384 * j) ∧ reg st.data .rdx = BitVec.ofNat 64 16384 ∧
    reg st.data .rcx = centry X.cp X.C

/-- At the length's store (`.LBB507_640`), every chunk from `j0` set. -/
def K317 (kb : Nat) (X : BCtx) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (kb + 41) ∧ KMid X X.C m st.data

end

end

/-! ## The steps -/

public section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {X : BCtx} {m : MachineData}

/-- **`.LBB507_403`'s analogue**: chunk `j0` past the chunks, to `.LBB507_317`; else the loop's
first chunk. -/
theorem kb403_spec {kb kl : Nat} (hp : Placed kecBSeg kb) (hpl : Placed kecLSeg kl)
    (h : BHyp rt S σ X m) {st : MachineState} (hpc : st.pc = Kraken.Labels.label! ".LRowSetAppend_645")
    (hb : BMid0 .r10 X X.j0 m st.data) (hrax : reg st.data .rax = BitVec.ofNat 64 X.j0)
    (hrcx : reg st.data .rcx = X.cp) (hrdx : reg st.data .rdx = BitVec.ofNat 64 X.C)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 X.start) :
    Eventually (step1 Host.exe) (fun st' ↦ K314 kb X m st' ∨ K317 kb X m st') st := by
  have hE := h.hE
  have hs := h.hstart
  have hCE : X.C ≤ 2 ^ 48 := by rw [h.hC]; unfold chunksOf; omega
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi ↦ hb.kept _ (h.frameMapped i hi), h.frameNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm0 : Match env b403S st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hb.rsp, fb_add8]
  have hw := kecW403
  have hpc0 : st.pc = Host.addrOf (kl + 0) := hpc.trans (hpl.label kecL403)
  have hdm : ∀ {S' : SState} {d : MachineData}, Match env S' d → S'.mem = [] → d.dmem = st.data.dmem :=
    fun hm' h0 ↦ hm'.dmem_eq hwf h0
  have Lend : env.load 0 24 8 = BitVec.ofNat 64 X.E :=
    frame_load (o := 16) rfl rfl (hb.word h.wend (h.slot_notW (by omega)))
  have Ec : (SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx)).eval env = decide (X.j0 < X.C) := by
    show CmpOp.apply .ult .W64 (reg st.data .rax) (reg st.data .rdx) = _
    rw [hrax, hrdx, ult_apply (by unfold BCtx.j0; omega) (by omega)]
  -- The leaves share registers but RAX..RDI's and R10, R14's.
  have mid : ∀ {S' : SState} {d : MachineData}, Match env S' d → S'.mem = [] →
      S'.reg .rsp = some (.ptr 0 8) → S'.reg .r10 = some (.reg .r10) → S'.reg .r11 = some (.load 0 24 8) →
      ∀ j, (∀ c, X.j0 ≤ c → c < j → False) → KMid X j m d :=
    fun {S' d} hm' h0 hsp hbx h10 j hj ↦ by
      have hd := hdm hm' h0
      exact ⟨⟨(hm'.regs .rsp _ hsp).trans (fb_add8 _), hm'.df.trans hb.df, by rw [hd]; exact hb.kept,
        fun q hq ↦ by rw [hd]; exact hb.same q hq, by rw [hd]; exact hb.tls, fun c h1 h2 ↦ (hj c h1 h2).elim,
        (hm'.regs .r10 _ hbx).trans hb.rs⟩, (hm'.regs .r11 _ h10).trans Lend⟩
  refine walk_then hpl hw hwf.toWFRo ⟨trivial, trivial, trivial⟩ hpc0 hm0 ⟨?_, ?_, trivial⟩
  · -- `j0 ≥ C`: to `.LBB507_317`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ (.inr ⟨?_, ?_⟩)
    · exact (show st'.pc = Kraken.Labels.label! ".LRowSetAppend_640" from hpc').trans (hp.label kecL317)
    · have hc0 : (!decide (X.j0 < X.C)) = true := by rw [← Ec]; exact hc'.1
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hc0
      exact mid hm' rfl rfl rfl rfl rfl X.C fun c h1 h2 ↦ hc0 (by omega)
  · -- The loop from chunk `j0`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ (.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · exact (show st'.pc = Kraken.Labels.label! ".LRowSetAppend_637" from hpc').trans (hp.label kecL314)
    · exact mid hm' rfl rfl rfl rfl rfl X.j0 fun c h1 h2 ↦ by omega
    · have hc0 : (!decide (X.j0 < X.C)) = false := by rw [← Ec]; exact hc'.1
      simpa using hc0
    · refine (hm'.regs .r8 _ rfl).trans ?_
      show BinOp.apply .add .W64 (reg st.data .rcx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (reg st.data .rax) (BinOp.apply .mul .W64 (reg st.data .rax) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [hrax, hrcx, centry_apply]
    · refine (hm'.regs .rdi _ rfl).trans ?_
      show BinOp.apply .and .W64 (reg st.data .rdi) (BitVec.ofNat 64 18446744073709535232) = _
      rw [hrdi, mask_apply (by omega)]
      rfl
    · exact (hm'.regs .rax _ rfl).trans hrax
    · exact (hm'.regs .rcx _ rfl).trans hrcx
    · exact (hm'.regs .rdx _ rfl).trans hrdx


/-- **`.LBB507_311`'s analogue**: the TLS byte cleared; with `j0 ≠ 0`, `.LBB507_403`'s analogue; with
`j0 = 0`, no chunk to `.LBB507_317`, else the loop's first chunk. -/
theorem kb311_spec {kb kl : Nat} (hp : Placed kecBSeg kb) (hpl : Placed kecLSeg kl)
    (hH : X.H = 160) {st : MachineState} (h : BHyp rt S σ X st.data) (hpc : st.pc = Host.addrOf (kb + 0)) :
    Eventually (step1 Host.exe) (fun st' ↦ K314 kb X st.data st' ∨ K317 kb X st.data st') st := by
  obtain ⟨m, pc0⟩ := st
  change BHyp rt S σ X m at h
  change pc0 = _ at hpc
  show Eventually _ (fun st' ↦ K314 kb X m st' ∨ K317 kb X m st') ⟨m, pc0⟩
  have hE := h.hE
  have hs := h.hstart
  have hCE : X.C ≤ 2 ^ 48 := by rw [h.hC]; unfold chunksOf; omega
  have hhn := h.hdrNw
  have hr1 := X.r1_toNat hhn
  have htn := h.tlsNw
  let env : Env := Env.ofMachine m [(X.F - 8#64, 176), (X.r1, 24), (X.tls, 1)]
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨h.frameMapped, h.frameNw⟩, ⟨h.hdrMapped, show X.r1.toNat + 24 ≤ 2 ^ 64 by omega⟩,
      ⟨fun i hi ↦ by rw [show i = 0 by omega, add_ofNat_zero]; exact h.tlsMapped, show X.tls.toNat + 1 ≤ 2 ^ 64 by omega⟩,
      trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact h.apR1
      · exact h.apTls
    · intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact h.r1Tls
  have hb1 : env.regions[1]? = some (X.r1, 24) := rfl
  have hb2 : env.regions[2]? = some (X.tls, 1) := rfl
  have Lsf : env.load 0 88 8 = X.sf := by
    rw [frame_load (o := 80) rfl rfl h.wsf, ofNat_toNat']
  have Ltls : env.load 0 16 8 = X.tls := by
    rw [frame_load (o := 8) rfl rfl h.wtls, ofNat_toNat']
  have Lend : env.load 0 24 8 = BitVec.ofNat 64 X.E := frame_load (o := 16) rfl rfl h.wend
  have Lcp : env.load 1 0 8 = X.cp := by
    rw [eval_load (v := X.cp.toNat) (by rw [show env.base 1 = X.r1 from rfl, add_ofNat_zero]; exact h.wcp),
      ofNat_toNat']
  have LC : env.load 1 8 8 = BitVec.ofNat 64 X.C := eval_load h.wC
  have Ls : env.load 1 16 8 = BitVec.ofNat 64 X.start :=
    eval_load (by rw [show env.base 1 = X.r1 from rfl, ← X.lenA_eq]; exact h.wstart)
  have hsT : X.start < 2 ^ 64 := by omega
  have Ej0 : BinOp.apply .shr .W64 (env.load 1 16 8) (BitVec.ofNat 64 14) = BitVec.ofNat 64 X.j0 := by
    rw [Ls, shr_apply hsT 14 (by decide)]
    rfl
  have hj0 : X.j0 < 2 ^ 64 := by unfold BCtx.j0; omega
  have hm0 : Match env (b311S 160) m := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg m .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [h.rsp, fb_add8]
    · show env.load 0 88 8 = X.r1 + BitVec.ofInt 64 (-((160 + 8 : Nat) : Int))
      rw [Lsf, ← hH]
      exact X.sf_r1
    · show env.load 0 16 8 = X.tls + BitVec.ofInt 64 0
      rw [Ltls, add_ofInt_zero]
  have hw := kecW311
  -- After the walk: the TLS byte cleared, nothing else.
  have mid : ∀ {S' : SState} {d : MachineData}, Match env S' d →
      S'.mem = [{ r := 2, off := 0, n := 1, v := .lit 0 }] → S'.reg .rsp = some (.ptr 0 8) →
      S'.reg .r10 = some (.load 0 88 8) → ∀ j, (∀ c, X.j0 ≤ c → c < j → False) → BMid0 .r10 X j m d :=
    fun {S' d} hm' hmem hsp hbx j hj ↦ by
      refine ⟨(hm'.regs .rsp _ hsp).trans (fb_add8 _), hm'.df.trans h.df, hm'.kept hwf, ?_, ?_,
        fun c h1 h2 ↦ (hj c h1 h2).elim, (hm'.regs .r10 _ hbx).trans Lsf⟩
      · refine get?_of_writes0 hm' hwf.toWFRo (R := X.W) (fun w hw' ↦ ?_)
        rw [hmem, List.mem_singleton] at hw'
        subst hw'
        refine ⟨rfl, fun b sz hb a h1 h2 ↦ ?_⟩
        cases hb
        exact .inl (inRange_of_toNat h1 h2)
      · exact byte_written hm' hb2 (by decide) (by rw [hmem]; rfl)
  refine walk_then hp hw hwf.toWFRo ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- `j0 ≠ 0`: `.LBB507_403`'s analogue.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ kb403_spec hp hpl h hpc' (mid hm' rfl rfl rfl X.j0 fun c h1 h2 ↦ by omega)
      ?_ ?_ ?_ ?_
    · exact (hm'.regs .rax _ rfl).trans Ej0
    · exact (hm'.regs .rcx _ rfl).trans Lcp
    · exact (hm'.regs .rdx _ rfl).trans LC
    · exact (hm'.regs .rdi _ rfl).trans Ls
  · -- No chunk: to `.LBB507_317`'s analogue.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ (.inr ⟨hpc', ?_⟩)
    have h0 : (BitVec.ofNat 64 X.C &&& BitVec.ofNat 64 X.C) = BitVec.ofNat 64 0 := by
      have := hc'.1
      simp only [SBool.eval, Sym.eval, LC, CmpOp.apply, BinOp.apply, low_W64, ext_W64, beq_iff_eq] at this
      exact this
    rw [BitVec.and_self] at h0
    have hC0 : X.C = 0 := by
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      omega
    exact ⟨mid hm' rfl rfl rfl X.C fun c h1 h2 ↦ by omega, (hm'.regs .r11 _ rfl).trans Lend⟩
  · -- The loop from chunk `0`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ ?_
    have hj00 : X.j0 = 0 := by
      have := hc'.2.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at this
      rw [Ej0] at this
      have := congrArg BitVec.toNat this
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hC0 : X.C ≠ 0 := by
      have := hc'.1
      simp only [SBool.eval, Sym.eval, LC, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at this
      intro e
      rw [e] at this
      exact absurd this (by decide)
    refine .done _ (.inl ⟨hpc', ⟨mid hm' rfl rfl rfl X.j0 fun c h1 h2 ↦ by omega, (hm'.regs .r11 _ rfl).trans Lend⟩, by omega, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hj00]
      refine (hm'.regs .r8 _ rfl).trans (Lcp.trans ?_)
      unfold centry
      rw [add_ofNat_zero]
    · rw [hj00]
      exact hm'.regs .rdi _ rfl
    · exact (hm'.regs .rax _ rfl).trans Ej0
    · exact (hm'.regs .rcx _ rfl).trans Lcp
    · exact (hm'.regs .rdx _ rfl).trans LC

/-! ## The `set_len` loop -/

omit [Host] in
theorem mapped_of_inRange {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  rw [addr_of_sub a q]
  exact hm _ hq

/-- A chunk's length word is data memory of `m`, apart from the frame and the TLS byte. -/
theorem BHyp.lenW_ok (h : BHyp rt S σ X m) {c : Nat} (hc : c < X.C) :
    Mapped m.dmem (X.lenW c) 8 ∧ (X.lenW c).toNat + 8 ≤ 2 ^ 64 ∧ Apart (X.F - 8#64) 176 (X.lenW c) 8 ∧
      ¬ InRange (X.lenW c) 8 X.tls := by
  have hcp := h.cpNw
  have hin : ∀ q, InRange (X.lenW c) 8 q → InRange X.cp (24 * X.C) q := fun q hq ↦ lenW_in X hc hcp hq
  refine ⟨fun i hi ↦ mapped_of_inRange h.cpMapped (hin _ (inRange_off0 hi (by decide))),
    lenW_noWrap X hc hcp, apart_of_not (by decide) (fun q hq hq' ↦ ?_) (by decide) (by decide), fun hq ↦ ?_⟩
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart h.apCp h.frameNw (by unfold NoWrap; omega) (hin q hq') hq
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart h.tlsCp h.tlsNw (by unfold NoWrap; omega) (hin _ hq)
      (inRange_of_toNat (Nat.le_refl _) (by omega))

/-- **A chunk set**: from `BMid0 .r10 X j` at `s`, memory `d` changed only at chunk `j`'s length word,
which holds `clen E j`, is `BMid0 .r10 X (j + 1)`. -/
theorem BMid0.step (h : BHyp rt S σ X m) {rS : Reg64} {j : Nat} {s d : MachineData} (hb : BMid0 rS X j m s)
    (hj0 : X.j0 ≤ j)
    (hj : j < X.C) (hk : Kept s.dmem d.dmem) (hs : SameOutside s.dmem d.dmem (InRange (X.lenW j) 8))
    (hw : WordAt d.dmem (X.lenW j) 8 (clen X.E j)) (hrsp : reg d .rsp = X.F) (hdf : d.df = false)
    (hrbx : reg d rS = X.sf) : BMid0 rS X (j + 1) m d := by
  have hcp := h.cpNw
  refine ⟨hrsp, hdf, fun q hq ↦ hk q (hb.kept q hq), fun q hq ↦ ?_, ?_, fun c h1 h2 ↦ ?_, hrbx⟩
  · rw [hs q fun h' ↦ hq (.inr (.inr ⟨j, hj0, hj, h'⟩))]
    exact hb.same q hq
  · rw [hs _ (h.lenW_ok hj).2.2.2]
    exact hb.tls
  · by_cases e : c = j
    · subst e
      exact hw
    · refine (hb.done c h1 (by omega)).of_agree fun i hi ↦ hs _ ?_
      exact lenW_apart X (by omega) hj e hcp (inRange_off0 hi (by decide))

/-- The walk's environment over chunk `c`'s length word, from a state `s` that `BMid0` describes. -/
theorem lenW_wf (h : BHyp rt S σ X m) {rS : Reg64} {j : Nat} {s : MachineData} (hb : BMid0 rS X j m s) {c : Nat}
    (hc : c < X.C) : (Env.ofMachine s [(X.F - 8#64, 176), (X.lenW c, 8)]).WF := by
  obtain ⟨hmc, hnw, hap, -⟩ := h.lenW_ok hc
  exact Env.wf_of ⟨⟨fun i hi ↦ hb.kept _ (h.frameMapped i hi), h.frameNw⟩,
    ⟨fun i hi ↦ hb.kept _ (hmc i hi), hnw⟩, trivial⟩ (List.Pairwise.cons (by simpa using hap)
      (List.pairwise_singleton _ _))

/-- **A chunk's length word written** by a walk at offset `0` of region 1 (the word), RSP the frame:
`BMid0.step` from the walk's leaf. -/
theorem lenW_leaf (h : BHyp rt S σ X m) {rS : Reg64} {j : Nat} {s : MachineData} (hb : BMid0 rS X j m s)
    (hj0 : X.j0 ≤ j)
    (hj : j < X.C) {S' : SState} {d : MachineData} (hm' : Match (Env.ofMachine s [(X.F - 8#64, 176), (X.lenW j, 8)]) S' d)
    {v : Sym} (hmem : S'.mem = [{ r := 1, off := 0, n := 8, v := v }])
    (hv : v.eval (Env.ofMachine s [(X.F - 8#64, 176), (X.lenW j, 8)]) = BitVec.ofNat 64 (clen X.E j))
    (hsp : S'.reg .rsp = some (.ptr 0 8)) (hbx : S'.reg rS = some (.reg rS)) : BMid0 rS X (j + 1) m d := by
  have hwf := lenW_wf h hb hj
  refine hb.step h hj0 hj (hm'.kept hwf) ?_ ?_ ((hm'.regs .rsp _ hsp).trans (fb_add8 _)) (hm'.df.trans hb.df)
    ((hm'.regs rS _ hbx).trans hb.rs)
  · refine get?_of_writes0 hm' hwf.toWFRo (fun w hw' ↦ ?_)
    rw [hmem, List.mem_singleton] at hw'
    subst hw'
    refine ⟨rfl, fun b sz hb' a h1 h2 ↦ ?_⟩
    cases hb'
    exact inRange_of_toNat h1 h2
  · exact wordAt_written1 hm' (r := 1) rfl (by decide) hmem hv clen_lt

/-- **The loop's first chunk** (`.LBB507_314`): chunk `j0` set; on to `.LBB507_316` with chunk
`j0 + 1`, or to `.LBB507_317` after the last. -/
theorem kb314_spec {kb : Nat} (hp : Placed kecBSeg kb) (h : BHyp rt S σ X m)
    {st : MachineState} (hst : K314 kb X m st) :
    Eventually (step1 Host.exe) (fun st' ↦ K316 kb X m (X.j0 + 1) st' ∨ K317 kb X m st') st := by
  obtain ⟨hpc, hb, hjC, hr8, hrdi, hrax, hrcx, hrdx⟩ := hst
  have hE := h.hE
  have hC := h.hC
  have hcp := h.cpNw
  have hlt : 16384 * X.j0 < X.E := lt_of_lt_chunksOf (hC ▸ hjC)
  have hCE : X.C ≤ 2 ^ 48 := by rw [hC]; unfold chunksOf; omega
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176), (X.lenW X.j0, 8)]
  have hwf : env.WF := lenW_wf h hb.toBMid0 hjC
  have hm0 : Match env b314S st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hb.rsp, fb_add8]
    · show reg st.data .r8 = X.lenW X.j0 + BitVec.ofInt 64 (-16)
      rw [hr8, lenW_ptr]
  have hr11 : env.regs .r11 = BitVec.ofNat 64 X.E := hb.r11
  have hrdi' : env.regs .rdi = BitVec.ofNat 64 (16384 * X.j0) := hrdi
  have hrax' : env.regs .rax = BitVec.ofNat 64 X.j0 := hrax
  have hrcx' : env.regs .rcx = X.cp := hrcx
  have hrdx' : env.regs .rdx = BitVec.ofNat 64 X.C := hrdx
  have hr8' : env.regs .r8 = centry X.cp X.j0 := hr8
  have hv : (Sym.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .r11) (.reg .rdi)) (.lit 16384))) (.lit 16384)
      (.bin .sub .W64 (.reg .r11) (.reg .rdi))).eval env = BitVec.ofNat 64 (clen X.E X.j0) := by
    have e1 := sub_ofNat_eq (a := X.E) (b := 16384 * X.j0) (by omega) (by omega)
    simp only [Sym.eval, SBool.eval, hr11, hrdi', e1]
    exact clen_ite hlt (by omega)
  have Ec : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r8) (.lit 24)) (.bin .add .W64 (.reg .rcx)
      (.bin .mul .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 2))) (.lit 8)))).eval env =
      decide (X.j0 + 1 = X.C) := by
    simp only [SBool.eval, Sym.eval]
    rw [hr8', hrcx', hrdx', centry_apply, add_apply, centry_add24, eqv_apply]
    simp only [centry_eq_iff (by omega) (i := X.j0 + 1) (j := X.C) (by omega) (Nat.le_refl _)]
  have hw := kecW314
  refine walk_then hp hw hwf.toWFRo ⟨trivial, trivial, trivial⟩ (by rw [hpc]) hm0 ⟨?_, ?_, trivial⟩
  · -- The last chunk.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ (.inr ⟨hpc', ⟨?_, (hm'.regs .r11 _ rfl).trans hr11⟩⟩)
    have e : X.j0 + 1 = X.C := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    rw [← e]
    exact lenW_leaf h hb.toBMid0 (Nat.le_refl _) hjC hm' rfl hv rfl rfl
  · -- The next chunk.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ ?_
    have e : X.j0 + 1 ≠ X.C := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    have hlt1 : 16384 * (X.j0 + 1) < X.E := lt_of_lt_chunksOf (hC ▸ (show X.j0 + 1 < X.C by omega))
    have hrem : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709535232) (BinOp.apply .sub .W64
        (env.regs .r11) (BinOp.apply .shl .W64 (env.regs .rax) (BitVec.ofNat 64 14))) =
        BitVec.ofNat 64 (X.E - 16384 * (X.j0 + 1)) := by
      rw [hr11, hrax', shl_apply _ _ (by decide), sub_ofNat_eq (by omega) (by omega),
        add_neg16384_apply (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    refine .done _ (.inl ⟨hpc', ⟨lenW_leaf h hb.toBMid0 (Nat.le_refl _) hjC hm' rfl hv rfl rfl,
      (hm'.regs .r11 _ rfl).trans hr11⟩, by unfold BCtx.j0; omega, by omega,
      ?_, (hm'.regs .rax _ rfl).trans hrem, (hm'.regs .rdi _ rfl).trans hrem, hm'.regs .rdx _ rfl, ?_⟩)
    · refine (hm'.regs .rsi _ rfl).trans ?_
      show BinOp.apply .add .W64 (env.regs .r8) (BitVec.ofNat 64 24) = _
      rw [hr8', add_apply, centry_add24]
    · refine (hm'.regs .rcx _ rfl).trans ?_
      show BinOp.apply .add .W64 (env.regs .rcx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.regs .rdx)
        (BinOp.apply .mul .W64 (env.regs .rdx) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [hrcx', hrdx', centry_apply]

/-- **A later chunk** (`.LBB507_316`): chunk `j` set; on to chunk `j + 1`, or to `.LBB507_317`
after the last. -/
theorem kb316_spec {kb : Nat} (hp : Placed kecBSeg kb) (h : BHyp rt S σ X m) {j : Nat}
    {st : MachineState} (hst : K316 kb X m j st) :
    Eventually (step1 Host.exe) (fun st' ↦ K316 kb X m (j + 1) st' ∨ K317 kb X m st') st := by
  obtain ⟨hpc, hb, hj0, hjC, hrsi, hrax, hrdi, hrdx, hrcx⟩ := hst
  have hE := h.hE
  have hC := h.hC
  have hcp := h.cpNw
  have hlt : 16384 * j < X.E := lt_of_lt_chunksOf (hC ▸ hjC)
  have hCE : X.C ≤ 2 ^ 48 := by rw [hC]; unfold chunksOf; omega
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176), (X.lenW j, 8)]
  have hwf : env.WF := lenW_wf h hb.toBMid0 hjC
  have hm0 : Match env b316S st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hb.rsp, fb_add8]
    · show reg st.data .rsi = X.lenW j + BitVec.ofInt 64 (-16)
      rw [hrsi, lenW_ptr]
  have hrax' : env.regs .rax = BitVec.ofNat 64 (X.E - 16384 * j) := hrax
  have hrdi' : env.regs .rdi = BitVec.ofNat 64 (X.E - 16384 * j) := hrdi
  have hrdx' : env.regs .rdx = BitVec.ofNat 64 16384 := hrdx
  have hrcx' : env.regs .rcx = centry X.cp X.C := hrcx
  have hrsi' : env.regs .rsi = centry X.cp j := hrsi
  have hv : b316V.eval env = BitVec.ofNat 64 (clen X.E j) := by
    simp only [b316V, Sym.eval, SBool.eval, hrax', hrdx', hrdi']
    exact clen_ite hlt (by omega)
  have Ec : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.reg .rsi)) (.reg .rcx))).eval env =
      decide (j + 1 ≠ X.C) := by
    simp only [SBool.eval, Sym.eval]
    rw [hrsi', hrcx', add_apply, BitVec.add_comm, centry_add24, eqv_apply, decide_not]
    simp only [centry_eq_iff (by omega) (i := j + 1) (j := X.C) (by omega) (Nat.le_refl _)]
  have hw := kecW316
  have hm2 : ∀ {S' : SState} {d : MachineData}, Match env S' d →
      S'.mem = [{ r := 1, off := 0, n := 8, v := b316V }] → S'.reg .rsp = some (.ptr 0 8) → S'.reg .r10 = some (.reg .r10) →
      S'.reg .r11 = some (.reg .r11) → KMid X (j + 1) m d :=
    fun hm' hmem hsp hbx h10 ↦ ⟨lenW_leaf h hb.toBMid0 (by omega) hjC hm' hmem hv hsp hbx,
      (hm'.regs .r11 _ h10).trans hb.r11⟩
  refine walk_then hp hw hwf.toWFRo ⟨trivial, trivial, trivial⟩ (by rw [hpc]) hm0 ⟨?_, ?_, trivial⟩
  · -- The next chunk.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ ?_
    have e : j + 1 ≠ X.C := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    have hlt1 : 16384 * (j + 1) < X.E := lt_of_lt_chunksOf (hC ▸ (show j + 1 < X.C by omega))
    have hrem : BinOp.apply .sub .W64 (env.regs .rax) (BitVec.ofNat 64 16384) =
        BitVec.ofNat 64 (X.E - 16384 * (j + 1)) := by
      rw [hrax', sub_ofNat_eq (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    refine .done _ (.inl ⟨hpc', hm2 hm' rfl rfl rfl rfl, by omega, by omega, ?_,
      (hm'.regs .rax _ rfl).trans hrem, (hm'.regs .rdi _ rfl).trans hrem, (hm'.regs .rdx _ rfl).trans hrdx',
      (hm'.regs .rcx _ rfl).trans hrcx'⟩)
    refine (hm'.regs .rsi _ rfl).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (env.regs .rsi) = _
    rw [hrsi', add_apply, BitVec.add_comm, centry_add24]
  · -- The last chunk.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ (.inr ⟨hpc', ?_⟩)
    have e : j + 1 = X.C := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    rw [← e]
    exact hm2 hm' rfl rfl rfl rfl

/-- **The loop to `.LBB507_317`'s analogue.** -/
theorem kb316_loop {kb : Nat} (hp : Placed kecBSeg kb) (h : BHyp rt S σ X m) :
    ∀ n j, X.C - j = n → ∀ st, K316 kb X m j st → Eventually (step1 Host.exe) (K317 kb X m) st
  | 0, j, hn, st, hst => absurd hst.2.2.2.1 (by omega)
  | n + 1, j, hn, st, hst => Eventually.bind (kb316_spec hp h hst) fun st' h' ↦ h'.elim
      (fun h1 ↦ kb316_loop hp h n (j + 1) (by omega) st' h1) (fun h2 ↦ .done _ h2)

/-- **`.LBB507_311`'s analogue to `.LBB507_317`'s**: every chunk from `j0` set. -/
theorem kto317 {kb kl : Nat} (hp : Placed kecBSeg kb) (hpl : Placed kecLSeg kl)
    (hH : X.H = 160) {st : MachineState} (h : BHyp rt S σ X st.data) (hpc : st.pc = Host.addrOf (kb + 0)) :
    Eventually (step1 Host.exe) (K317 kb X st.data) st :=
  Eventually.bind (kb311_spec hp hpl hH h hpc) fun _ h1 ↦ h1.elim
    (fun h1 ↦ Eventually.bind (kb314_spec hp h h1) fun st2 h2 ↦ h2.elim
      (fun h2 ↦ kb316_loop hp h _ _ rfl st2 h2) (fun h2 ↦ .done _ h2))
    (fun h1 ↦ .done _ h1)

/-- **`.LBB507_317`'s analogue**: the table's length stored, `dst` freed when its capacity is not
`0`; at `.LBB507_319`'s analogue. -/
theorem kb317_spec (hfree : FreeSpec rt S) {kb : Nat} (hp : Placed kecBSeg kb)
    (hH : X.H = 160) (h : BHyp rt S σ X m) {st : MachineState} (hst : K317 kb X m st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (kb + 48) ∧
      BAt0 rt S σ X m X.Freed1 (X.live1 σ.live) st'.data) st := by
  obtain ⟨hpc, hb⟩ := hst
  have hE := h.hE
  have hF := h.frame
  have hhn := h.hdrNw
  have e2 := X.lenA_toNat hhn
  have hpre := h.pre
  -- `free`'s GOT slot, kept from `m`.
  have hgs : GotSlots σ st.data.dmem := GotSlots.of_sameOutside hpre.2.2.2.2.1 hb.same h.gotW
  have hgot := hgs.1 "free" (by simp [runtimeSyms])
  have hlenG : ∀ i < 8, ¬ InRange X.lenA 8 (gotAddr "free" + BitVec.ofNat 64 i) := fun i hi h' ↦
    h.gotW "free" (by simp [runtimeSyms]) i hi (.inr (.inl h'))
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176), (X.lenA, 8), (gotAddr "free", 8)] (fun _ ↦ 0)
    (Host.addrOf (kb + 48)).toBitVec with roRegions := [2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ hb.kept _ (h.frameMapped i hi), h.frameNw⟩,
      ⟨fun i hi ↦ hb.kept _ (h.wKeep _ (h.len_W hi)).2.2.2, show X.lenA.toNat + 8 ≤ 2 ^ 64 by omega⟩,
      ⟨hgot.1.1, hgot.2.1⟩, trivial⟩ ?_
    have a01 : Apart (X.F - 8#64) 176 X.lenA 8 :=
      apart_of_not (by decide) (fun q hq h' ↦ h.notW_frame hq (.inr (.inl h'))) (by decide) (by decide)
    have a02 : Apart (X.F - 8#64) 176 (gotAddr "free") 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi ↦ h.gotF "free" (by simp [runtimeSyms]) i hi
    have a12 : Apart X.lenA 8 (gotAddr "free") 8 := apart_of_not_inRange (by decide) (by decide) hlenG
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact a01
      · exact a02
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm a01
      · exact a12
  have hm0 : Match env k317S st.data := by
    have hm1 := match_ofMachine_ro (m := st.data) (regions := [(X.F - 8#64, 176), (X.lenA, 8), (gotAddr "free", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (kb + 48)).toBitVec) (ro := [2]) (sregions := [176, 8, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.reg .r10, 1, -((160 + 24 : Nat) : Int)), (.label "free@GOTPCREL", 2, 0)])
      ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · exact hm1.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ by
        show st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 (0 + i)) =
          some (byteOf (Kraken.label! "free").toBitVec i)
        rw [Nat.zero_add]
        exact got_bytes hgs i hi
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hb.rsp, fb_add8]
    · show reg st.data .r10 = X.lenA + BitVec.ofInt 64 (-((160 + 24 : Nat) : Int))
      rw [hb.rs, ← hH]
      exact X.sf_lenA
    · show (Kraken.Labels.label! "free@GOTPCREL").toBitVec = gotAddr "free" + BitVec.ofInt 64 0
      rw [add_ofInt_zero]
      rfl
  have Ldcap : env.load 0 112 8 = BitVec.ofNat 64 X.dcap :=
    frame_load (o := 104) rfl rfl (hb.word h.wdcap (h.slot_notW (by omega)))
  have Ldptr : env.load 0 120 8 = X.dptr := by
    rw [frame_load (o := 112) rfl rfl (hb.word h.wdptr (h.slot_notW (by omega))), ofNat_toNat']
  have hdc : X.dcap < 2 ^ 64 := lt_of_wordAt h.wdcap
  have Ec : (SBool.cmp .eq .W64 (.load 0 112 8) (.lit 0)).eval env = decide (X.dcap = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [Ldcap, eq_apply hdc (by decide)]
  have hw := kecW317
  -- After the walk: the table's length `end`, memory otherwise as before but the return slot.
  have after : ∀ {S' : SState} {d : MachineData}, Match env S' d → ∀ L, S'.mem = L →
      (∀ w ∈ L, w = ⟨0, 0, 8, .retAddr⟩ ∨ w = ⟨1, 0, 8, .reg .r11⟩) →
      wroteAt 1 0 8 (.reg .r11) L = true →
      SameOutside st.data.dmem d.dmem (fun a ↦ InRange X.lenA 8 a ∨ InRange (X.F - 8#64) 8 a) ∧
        BMem X m.dmem d.dmem ∧ KeccakGkr.Frame rt σ σ (X.W1 S m) (fun _ ↦ False) m d := by
    intro S' d hm' L hmem hL hl
    rw [← hmem] at hL hl
    have hs := get?_of_writes0 hm' hwf (w317_R rfl hL)
    have hlen : WordAt d.dmem X.lenA 8 X.E := wordAt_written hm' (r := 1) rfl (by decide) hl hb.r11 (by omega)
    have hk : Kept m.dmem d.dmem := fun q hq ↦ hm'.kept_ro hwf q (hb.kept q hq)
    refine ⟨hs, BMem.of_317 h hb.toBMid0 hs hlen, frame_of_same hpre hk (fun q hq ↦ ?_) (fun q hq ↦ ?_) ?_⟩
    · rw [hs q fun h' ↦ hq (h'.elim (fun h' ↦ .inl (.inr (.inl h'))) fun h' ↦ .inr (h.ret_scratch h'))]
      exact hb.same q fun h' ↦ hq (.inl h')
    · rcases hq with hq | hq
      · exact (h.wKeep q hq).1
      · exact hpre.2.2.2.1 q (scratchRet_of_scratch hq)
    · intro l hl' i hi hq
      rcases hq with hq | hq
      · exact h.gotW l hl' i hi hq
      · exact hpre.2.2.2.2.2 l hl' i hi (scratchRet_of_scratch hq)
  refine walk_then hp hw hwf ⟨trivial, rfl, trivial⟩ (by rw [hpc]) hm0 ⟨?_, ?_, trivial⟩
  · -- `dst`'s capacity `0`: no `free`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ ⟨hpc', ?_⟩
    have e : X.dcap = 0 := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    obtain ⟨-, hmem, hfr⟩ := after hm' [⟨1, 0, 8, .reg .r11⟩] rfl (by simp) (by decide)
    refine ⟨(hm'.regs .rsp _ rfl).trans (fb_add8 _), hm'.df.trans hb.df, hmem,
      ⟨σ, hfr.mono (fun _ h ↦ h) (fun _ h ↦ h.elim), ?_⟩, fun q hq ↦ .inl hq⟩
    simp [BCtx.live1, e]
  · -- `free(dst)`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ ?_
    have e : X.dcap ≠ 0 := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    obtain ⟨hs, hmem, hfr⟩ := after hm' [⟨0, 0, 8, .retAddr⟩, ⟨1, 0, 8, .reg .r11⟩] rfl (by simp) (by decide)
    have hrsp' : rspOf st'.data = X.F - 8#64 := (hm'.regs .rsp _ rfl).trans (add_ofInt_zero _)
    refine free_step0 hfree h hpc'.1 hrsp' (hm'.df.trans hb.df) hmem ⟨σ, hfr, rfl⟩ (fun _ h ↦ h.elim)
      ((hm'.regs .rdi _ rfl).trans Ldptr) (h.dLive e) (fun q hq ↦ .inl ⟨e, hq⟩) fun st3 hpc3 _ hat ↦ .done _ ⟨?_, ?_⟩
    · exact hpc3.trans hpc'.2
    · have hl : σ.live.erase (X.dptr, 8 * X.dcap) = X.live1 σ.live := by simp [BCtx.live1, e]
      rw [hl] at hat
      exact hat.mono (fun q hq ↦ hq.elim (fun h ↦ h.elim) fun h ↦ ⟨e, h⟩) fun q hq ↦ .inl hq

/-- **`.LBB507_319`'s analogue**: the tasks' block freed when its capacity is not `0`; at the next
table's first block. -/
theorem kb319_spec (hfree : FreeSpec rt S) {kb : Nat} (hp : Placed kecBSeg kb)
    (h : BHyp rt S σ X m) {st : MachineState} (hpc : st.pc = Host.addrOf (kb + 48))
    (hat : BAt0 rt S σ X m X.Freed1 (X.live1 σ.live) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (kb + 54) ∧
      BAt0 rt S σ X m X.Freed (X.liveAfter σ.live) st'.data) st := by
  obtain ⟨σ1, hf, hl1⟩ := hat.rt
  have hF := h.frame
  have hgot := got_free hf
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176), (gotAddr "free", 8)] (fun _ ↦ 0)
    (Host.addrOf (kb + 54)).toBitVec with roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ hf.1 _ (h.frameMapped i hi), h.frameNw⟩, ⟨hgot.1.1, hgot.2⟩, trivial⟩ ?_
    have a01 : Apart (X.F - 8#64) 176 (gotAddr "free") 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi ↦ h.gotF "free" (by simp [runtimeSyms]) i hi
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      have := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at this
      omega
    subst hr0
    cases h1
    rcases (show r' = 1 by omega) with rfl
    cases h2
    exact a01
  have hm0 : Match env b319S st.data := by
    have hm1 := match_ofMachine_ro (m := st.data) (regions := [(X.F - 8#64, 176), (gotAddr "free", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (kb + 54)).toBitVec) (ro := [1]) (sregions := [176, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := []) (aliases := [(.label "free@GOTPCREL", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · exact hm1.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ by
        show st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 (0 + i)) =
          some (byteOf (Kraken.label! "free").toBitVec i)
        rw [Nat.zero_add]
        exact got_bytes hf.2.2.2.2.2 i hi
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hat.rsp, fb_add8]
    · show (Kraken.Labels.label! "free@GOTPCREL").toBitVec = gotAddr "free" + BitVec.ofInt 64 0
      rw [add_ofInt_zero]
      rfl
  have Ltcap : env.load 0 64 8 = BitVec.ofNat 64 X.tcap :=
    frame_load (o := 56) rfl rfl (h.wtcap.of_agree fun i hi ↦ hat.mem.frame _ (slot_in168 (by omega)))
  have Ltptr : env.load 0 72 8 = X.tptr := by
    rw [frame_load (o := 64) rfl rfl (h.wtptr.of_agree fun i hi ↦ hat.mem.frame _ (slot_in168 (by omega))),
      ofNat_toNat']
  have htc : X.tcap < 2 ^ 64 := lt_of_wordAt h.wtcap
  have Ec : (SBool.cmp .eq .W64 (.load 0 64 8) (.lit 0)).eval env = decide (X.tcap = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [Ltcap, eq_apply htc (by decide)]
  have hw := kecW319
  refine walk_then hp hw hwf ⟨trivial, rfl, trivial⟩ (by rw [hpc]) hm0 ⟨?_, ?_, trivial⟩
  · -- The tasks' capacity `0`: no `free`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ ⟨hpc', ?_⟩
    have e : X.tcap = 0 := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine ⟨(hm'.regs .rsp _ rfl).trans (fb_add8 _), hm'.df.trans hat.df, ?_,
      ⟨σ1, (hf.congr hd).mono (fun _ h ↦ h) (fun _ h ↦ .inl h), ?_⟩, fun q hq ↦ hq⟩
    · rw [show BMem X m.dmem st'.data.dmem = BMem X m.dmem st.data.dmem by rw [hd]]
      exact hat.mem
    · simp [BCtx.liveAfter, e, hl1]
  · -- `free` of the tasks' block.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ ?_
    have e : X.tcap ≠ 0 := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    have hs : ∀ q, ¬ InRange (X.F - 8#64) 8 q → st'.data.dmem.get? q = st.data.dmem.get? q := by
      refine get?_of_writes0 hm' hwf (fun w hw' ↦ ?_)
      change w ∈ [(⟨0, 0, 8, .retAddr⟩ : Write)] at hw'
      rw [List.mem_singleton] at hw'
      subst hw'
      refine ⟨rfl, fun b sz hb a h1 h2 ↦ ?_⟩
      cases hb
      exact inRange_of_toNat h1 h2
    have hpush : KeccakGkr.Frame rt σ1 σ1 (InRange (X.F - 8#64) 8) (fun _ ↦ False) st.data st'.data :=
      frame_of_same' hf (hm'.kept_ro hwf) hs (fun q hq ↦ h.scratch_not_own (h.ret_scratch hq) hf hat.freed)
        h.got_ret
    have hf' := (hf.trans hpush).mono (W' := X.W1 S m) (G' := X.Freed1)
      (fun q hq ↦ hq.elim id fun h' ↦ .inr (h.ret_scratch h')) (fun q hq ↦ hq.elim id fun h' ↦ h'.elim)
    have hrsp' : rspOf st'.data = X.F - 8#64 := (hm'.regs .rsp _ rfl).trans (add_ofInt_zero _)
    have hl : (X.tptr, 32 * X.tcap) ∈ X.live1 σ.live := by
      unfold BCtx.live1
      split
      · exact h.tLive e
      · exact List.mem_erase_of_ne (h.dt (by assumption) e) |>.mpr (h.tLive e)
    refine free_step0 hfree h hpc'.1 hrsp' (hm'.df.trans hat.df) (BMem.of_push h hat.mem hs) ⟨σ1, hf', hl1⟩
      hat.freed ((hm'.regs .rdi _ rfl).trans Ltptr) hl (fun q hq ↦ .inr ⟨e, hq⟩) fun st3 hpc3 _ hat3 ↦ .done _ ⟨?_, ?_⟩
    · exact hpc3.trans hpc'.2
    · have hl' : (X.live1 σ.live).erase (X.tptr, 32 * X.tcap) = X.liveAfter σ.live := by
        simp [BCtx.liveAfter, e]
      rw [hl'] at hat3
      exact hat3.mono (fun q hq ↦ hq.elim .inl fun h ↦ .inr ⟨e, h⟩) fun q hq ↦ hq

end

end ProverX64V3Clmul.Trace.Append
