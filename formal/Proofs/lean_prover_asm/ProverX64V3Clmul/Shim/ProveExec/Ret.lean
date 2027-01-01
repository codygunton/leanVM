module

public import ProverX64V3Clmul.Shim.ProveExec.End
public import ProverAsm.Runtime.LibcWitness.Steps

/-!
# An error exit of `cpu::prove_execution`, from the entry's state to the return

`HeadPre` is what the function's head needs at its entry `m`. `tail_ret` takes a state at `25` or `28` that an error
exit
reached from `m`, whatever it did before (`Frame`: it wrote only the stack and the result's first 32 bytes, and gave the
runtime nothing), through the frees (`free_run`) to the return, and says what is left since `m`.

The runtime's memory, the live blocks and the freed blocks are stated apart (`ErrPost`), so a contract of the whole
function in another form follows from it.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Statement.Commit
open ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Shim.Drop.Hints (ups)
open ProverX64V3Clmul.Shim.Drop.Trace (ra cpOf ncOf runAll RowsOk code1)

@[expose] public section

/-- **The run's and the lanes' blocks**: those that the code frees on an error (`RunMem.all`) and the unconstrained
reads' buffer, which `Err(UnconstrainedReads)` hands to the caller instead. -/
def RunMem.given (a : RunMem) (B : BitVec 64 → Nat) (d : DataMem) (ea : BitVec 64) : List Blk :=
  a.lane ++ ups a.pg a.np ++ a.buf ++ a.ur ++ runAll B d (off ea 56)

/-- **The entry of `cpu::prove_execution`, as its head needs it**, with `S + 2944` bytes of stack: the result at RDI,
the execution at RDX and the lanes' `Vec` at RCX, 296, 296 and 24 bytes, and their heap blocks (`Shim.Drop.Pre`: the
runtime's precondition, the direction flag clear, the objects data memory apart from each other, from the runtime, the
stack and the GOT slots, the blocks live, distinct, off the stack and off the objects); the execution's words
(`RunMem.At`) and its trace's rows as the drop reads them (`RowsOk`). -/
structure HeadPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : RunMem) (B : BitVec 64 → Nat)
    (m : MachineData) : Prop where
  run : Pre hF rt S σ [(reg m .rdx, 296), (reg m .rcx, 24), (reg m .rdi, 296)] (a.given B m.dmem (reg m .rdx)) m
  at_ : a.At m.dmem (reg m .rdx) (reg m .rcx)
  rows : RowsOk B m.dmem (off (reg m .rdx) 56)

/-- **What an error exit leaves**, from the entry `m` with the runtime at `σ` to the return `m'` with it at `σ'`, the
blocks `F` freed: memory changed only in the runtime's memory, the stack, the result's first 32 bytes and `F`, which may
be gone; the runtime owns only what it owned, what was unmapped, and `F`; every other live block is live, and no block
is new; the hole left alone, the direction flag clear. -/
structure ErrPost [Kraken.Labels] (rt : Runtime) (N : Nat) (σ σ' : RtState) (F : List Blk) (m m' : MachineData) :
    Prop where
  post : RtPostRel rt N σ σ' (fun p ↦ InRange (reg m .rdi) 32 p ∨ InBlocks F p) (InBlocks F) m m'
  own : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InBlocks F p
  keeps : ∀ b ∈ σ.live, b ∉ F → b ∈ σ'.live
  old : ∀ b ∈ σ'.live, b ∈ σ.live
  hole : HoleKept m m'
  df : m'.df = false

/-- The state `d` with the registers of `m`: what the frees' run takes as its entry. -/
def asEntry (m d : MachineData) : MachineData := { d with regs := m.regs }

/-- **An error exit's state at the frees** (`25`, the lanes' buffer to free, or `28`), reached from the entry `m`: RSP
the frame's, the pushed registers and the two words in the frame, the execution in R14, the number of unconstrained
reads in R15. -/
structure AtFree [Host] (k : Nat) (a : RunMem) (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = rspOf m - BitVec.ofNat 64 hF.P
  df : st.data.df = false
  words : ∀ x ∈ hF.saved,
    KeccakF.WordAt st.data.dmem (stackBelow m (hF.P + 8) + BitVec.ofNat 64 x.2) (m.regs.get64 x.1)
  slotE : ∀ j < 8, st.data.dmem.get? (stackBelow m (hF.P + 8) + BitVec.ofNat 64 (200 + j)) =
    some (Sym.byteOf (reg m .rdx) j)
  slotU : ∀ j < 8, st.data.dmem.get? (stackBelow m (hF.P + 8) + BitVec.ofNat 64 (152 + j)) =
    some (Sym.byteOf (off (reg m .rdx) 32) j)
  r14 : st.data.regs.get64 .r14 = reg m .rdx
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 a.urLen
  pc : (a.lanesCap ≠ 0 ∧ st.data.regs.get64 .rcx = reg m .rcx ∧ st.pc = Host.addrOf (k + 25)) ∨
    (a.lanesCap = 0 ∧ st.pc = Host.addrOf (k + 28))

end

/-! ## The run in two memories -/

public section

/-- **The run's words are the same** in two memories that agree on the execution, the lanes' `Vec` and the pages'
buffer. -/
theorem RunMem.At.congr {a : RunMem} {d d' : DataMem} {ea v : BitVec 64} (h : a.At d ea v) (hE : NoWrap ea 296)
    (hV : NoWrap v 24) (hB : ∀ b ∈ a.buf, NoWrap b.1 b.2) (h1 : ∀ q, InRange ea 296 q → d'.get? q = d.get? q)
    (h2 : ∀ q, InRange v 24 q → d'.get? q = d.get? q)
    (h3 : ∀ b ∈ a.buf, ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q) : a.At d' ea v := by
  have we : ∀ {o : Nat}, o + 8 ≤ 296 → wordOf d' (off ea o) 8 = wordOf d (off ea o) 8 := fun ho ↦
    wordOf_eq_of fun i hi ↦ h1 _ ((within_add hE ho (by decide)).inRange hE hi)
  have wv : ∀ {o : Nat}, o + 8 ≤ 24 → wordOf d' (off v o) 8 = wordOf d (off v o) 8 := fun ho ↦
    wordOf_eq_of fun i hi ↦ h2 _ ((within_add hV ho (by decide)).inRange hV hi)
  have e0 : ∀ x : BitVec 64, off x 0 = x := fun x ↦ BitVec.add_zero x
  exact
    { pagesCap := by have := we (o := 0) (by decide); rw [e0] at this; rw [this, h.pagesCap]
      pagesBuf := by rw [we (by decide), h.pagesBuf]
      np := by rw [we (by decide), h.np]
      page := fun i hi ↦ by
        have hc : a.pagesCap ≠ 0 := by have := h.le; omega
        have hb : (a.pagesBuf, 8 * a.pagesCap) ∈ a.buf := by
          rw [RunMem.buf, ite_eq_right hc]; exact List.mem_singleton_self _
        have hw : Within (off a.pagesBuf (8 * i)) 8 a.pagesBuf (8 * a.pagesCap) :=
          within_add (hB _ hb) (by have := h.le; omega) (by decide)
        rw [wordOf_eq_of fun j hj ↦ h3 _ hb _ (hw.inRange (hB _ hb) hj), h.page i hi]
      le := h.le
      urCap := by rw [we (by decide), h.urCap]
      urBuf := by rw [we (by decide), h.urBuf]
      urLen := by rw [we (by decide), h.urLen]
      lanesCap := by have := wv (o := 0) (by decide); rw [e0] at this; rw [this, h.lanesCap]
      lanesBuf := by rw [wv (by decide), h.lanesBuf] }

/-- **The trace's rows and blocks are the same** in two memories that agree on the execution and on the blocks. -/
theorem trace_same {B : BitVec 64 → Nat} {d d' : DataMem} {ea : BitVec 64} (hE : NoWrap ea 296)
    (hb : ∀ b ∈ runAll B d (off ea 56), NoWrap b.1 b.2) (hok : RowsOk B d (off ea 56))
    (h1 : ∀ q, InRange ea 296 q → d'.get? q = d.get? q)
    (h2 : ∀ b ∈ runAll B d (off ea 56), ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q) :
    RowsOk B d' (off ea 56) ∧ runAll B d' (off ea 56) = runAll B d (off ea 56) := by
  have hW : Within (off ea 56) 208 ea 296 := within_add hE (by decide) (by decide)
  have h := trace_congr (B := B) (d := d) (d' := d') (T := off ea 56)
    (fun o ho ↦ wordOf_eq_of fun i hi ↦
      h1 _ (((within_add (hW.noWrap hE) ho (by decide)).trans hW).inRange hE hi)) fun j hj i hi o ho ↦ by
      obtain ⟨hmem, hle⟩ := headers_mem hok hj (by omega)
      have hw : Within (off (off (cpOf d (ra (off ea 56) j)) (24 * i)) o) 8 (cpOf d (ra (off ea 56) j))
          (B (cpOf d (ra (off ea 56) j))) := by
        rw [off, off, add_add_ofNat]
        exact within_add (hb _ hmem) (by omega) (by decide)
      exact wordOf_eq_of fun t ht ↦ h2 _ hmem _ (hw.inRange (hb _ hmem) ht)
  exact ⟨h.2 hok, h.1⟩

/-- What the code frees is some of the given blocks, in order. -/
theorem all_sub (a : RunMem) (B : BitVec 64 → Nat) (d : DataMem) (ea : BitVec 64) :
    (a.all B d ea).Sublist (a.given B d ea) := by
  have hu : a.urFreed.Sublist a.ur := by
    unfold RunMem.urFreed
    split
    · exact List.Sublist.refl _
    · exact List.nil_sublist _
  exact ((List.Sublist.refl _).append hu).append (List.Sublist.refl _)

/-- With unconstrained reads, their buffer is none that the code frees. -/
theorem ur_kept {a : RunMem} {B : BitVec 64 → Nat} {d : DataMem} {ea : BitVec 64} (hn : (a.given B d ea).Nodup)
    (hu : a.urLen ≠ 0) {b : Blk} (hb : b ∈ a.ur) : b ∈ a.given B d ea ∧ b ∉ a.all B d ea := by
  have hg : b ∈ a.given B d ea := List.mem_append_left _ (List.mem_append_right _ hb)
  refine ⟨hg, fun h ↦ ?_⟩
  have h1 := List.nodup_append.mp hn
  unfold RunMem.all at h
  rw [show a.urFreed = [] from ite_eq_right hu, List.append_nil] at h
  rcases List.mem_append.mp h with h | h
  · exact (List.nodup_append.mp h1.1).2.2 b h b hb rfl
  · exact h1.2.2 b (List.mem_append_right _ hb) b h rfl

theorem mem_eraseAll_old {b : Blk} : ∀ {ds l : List Blk}, b ∈ eraseAll ds l → b ∈ l
  | [], _, h => h
  | d :: ds, l, h => List.mem_of_mem_erase (mem_eraseAll_old (ds := ds) (l := l.erase d) h)

end

/-! ## The entry's facts -/

public section
variable [Host] {rt : Runtime} {S : Nat} {σ σ1 : RtState} {a : RunMem} {B : BitVec 64 → Nat} {m d : MachineData}

/-- A byte of the call's stack or the return address: none of the runtime's, data memory. -/
theorem HeadPre.stack (h : HeadPre rt S σ a B m) {q : BitVec 64} (hq : scratchRet m (S + hF.P + 8) q) :
    ¬ σ.own q ∧ (m.dmem.get? q).isSome = true := ⟨h.run.pre.2.2.2.1 q hq, h.run.stk_mapped hq⟩

omit [Host] in
theorem scratch_ret {m : MachineData} {N : Nat} {q : BitVec 64} (h : scratch m N q) : scratchRet m N q :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

/-- **A byte of the execution or of the lanes' `Vec`** is not the result's. -/
theorem HeadPre.not_res (h : HeadPre rt S σ a B m) {q : BitVec 64}
    (hq : InRange (reg m .rdx) 296 q ∨ InRange (reg m .rcx) 24 q) : ¬ InRange (reg m .rdi) 296 q := by
  have hp := h.run.objsApart
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
  have hn : ∀ o ∈ [((reg m .rdx, 296) : Blk), (reg m .rcx, 24), (reg m .rdi, 296)], NoWrap o.1 o.2 := fun o ho ↦
    (h.run.obj o ho).2.1
  have hnr := hn (reg m .rdi, 296) (by simp)
  rcases hq with hq | hq
  · exact not_inRange_of_apart' (hn (reg m .rdx, 296) (by simp)) hnr hp.1.2 hq
  · exact not_inRange_of_apart' (hn (reg m .rcx, 24) (by simp)) hnr hp.2.1 hq

/-- A byte of a given block is not the result's. -/
theorem HeadPre.blk_not_res (h : HeadPre rt S σ a B m) {b : Blk} (hb : b ∈ a.given B m.dmem (reg m .rdx))
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ InRange (reg m .rdi) 296 q := by
  obtain ⟨e, hi⟩ := inRange_eq_add hq
  rw [e]
  exact (h.run.blocks b hb _ hi).2 (reg m .rdi, 296) (by simp)

omit [Host] in
theorem res32 {q : BitVec 64} (h : InRange (reg m .rdi) 32 q) : InRange (reg m .rdi) 296 q :=
  Nat.lt_of_lt_of_le h (by decide)

/-- **A run's value of a byte of an object or of a given block**: the entry's, if the run wrote only the stack and the
result and gave the runtime nothing. -/
theorem HeadPre.same (h : HeadPre rt S σ a B m) {W : BitVec 64 → Prop}
    (hf : Frame rt σ σ1 W (fun _ ↦ False) m d) (hW : ∀ p, W p → scratch m (S + hF.P + 8) p ∨ InRange (reg m .rdi) 32 p)
    {q : BitVec 64} (hq : InRange (reg m .rdx) 296 q ∨ InRange (reg m .rcx) 24 q ∨
      ∃ b ∈ a.given B m.dmem (reg m .rdx), InRange b.1 b.2 q) : d.dmem.get? q = m.dmem.get? q := by
  have hoff : ¬ σ.own q ∧ ¬ scratchRet m (S + hF.P + 8) q ∧ (m.dmem.get? q).isSome = true ∧
      ¬ InRange (reg m .rdi) 296 q := by
    rcases hq with hq | hq | ⟨b, hb, hq⟩
    · have := h.run.obj_off (o := (reg m .rdx, 296)) (by simp) hq
      exact ⟨this.1, this.2.1, this.2.2, h.not_res (.inl hq)⟩
    · have := h.run.obj_off (o := (reg m .rcx, 24)) (by simp) hq
      exact ⟨this.1, this.2.1, this.2.2, h.not_res (.inr hq)⟩
    · exact ⟨h.run.blk_own hb hq, h.run.blk_off hb hq, h.run.blk_mapped hb hq, h.blk_not_res hb hq⟩
  exact hf.get_eq hoff.1 (fun hw ↦ (hW q hw).elim (fun hs ↦ hoff.2.1 (scratch_ret hs))
    fun hr ↦ hoff.2.2.2 (res32 hr)) (fun h ↦ h) hoff.2.2.1

/-! ## The return -/

/-- **From the frees to the return**: `st` is at `25` or `28`, reached from the entry `m` by a run (`hf`) that wrote
only
the stack and the result's first 32 bytes, gave the runtime nothing and kept every live block. The code frees `a.all`
and returns to the entry's caller, the result's 32 bytes as in `st`. -/
theorem tail_ret {k k2 Sf : Nat} (hp : Placed (pe.take 69) k) (hp2 : Placed code1.code k2) (hS : Sf + 48 ≤ S)
    (hfree : FreeSpec rt Sf) (h : HeadPre rt S σ a B m) {st : MachineState} (hA : AtFree k a m st)
    {W : BitVec 64 → Prop} (hf : Frame rt σ σ1 W (fun _ ↦ False) m st.data)
    (hW : ∀ p, W p → scratch m (S + hF.P + 8) p ∨ InRange (reg m .rdi) 32 p) (hl : KeepsLive σ σ1)
    (ho : ∀ b ∈ σ1.live, b ∈ σ.live) (hh : HoleKept m st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ∃ σ', ErrPost rt (S + hF.P + 8) σ σ' (a.all B m.dmem (reg m .rdx)) m st'.data ∧
        ∀ q, InRange (reg m .rdi) 32 q → st'.data.dmem.get? q = st.data.dmem.get? q) st := by
  have hnE := (h.run.obj (reg m .rdx, 296) (by simp)).2.1
  have hnV := (h.run.obj (reg m .rcx, 24) (by simp)).2.1
  have hgb : ∀ b ∈ a.buf, b ∈ a.given B m.dmem (reg m .rdx) := fun b hb ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))
  have hgt : ∀ b ∈ runAll B m.dmem (off (reg m .rdx) 56), b ∈ a.given B m.dmem (reg m .rdx) := fun b hb ↦
    List.mem_append_right _ hb
  have hsub := all_sub a B m.dmem (reg m .rdx)
  -- the run's words and blocks, as at the entry
  have hat : a.At st.data.dmem (reg m .rdx) (reg m .rcx) := h.at_.congr hnE hnV
    (fun b hb ↦ (h.run.blk (hgb b hb)).2.2) (fun q hq ↦ h.same hf hW (.inl hq))
        (fun q hq ↦ h.same hf hW (.inr (.inl hq)))
    fun b hb q hq ↦ h.same hf hW (.inr (.inr ⟨b, hgb b hb, hq⟩))
  obtain ⟨hrows, hrun⟩ := trace_same hnE (fun b hb ↦ (h.run.blk (hgt b hb)).2.2) h.rows
    (fun q hq ↦ h.same hf hW (.inl hq)) fun b hb q hq ↦ h.same hf hW (.inr (.inr ⟨b, hgt b hb, hq⟩))
  have hall : a.all B st.data.dmem (reg m .rdx) = a.all B m.dmem (reg m .rdx) := by
    unfold RunMem.all; rw [hrun]
  -- the frees' entry: `st`'s memory with the entry's registers
  have hf0 : Frame rt σ σ1 W (fun _ ↦ False) m (asEntry m st.data) := hf.congr rfl
  have hpre : RtPre rt (S + hF.P + 8) σ1 (asEntry m st.data) :=
    RtPre.of_frame h.run.pre hf0 rfl (Nat.le_refl _) fun _ h ↦ h.elim
  have hown : ∀ {q : BitVec 64}, ¬ σ.own q → (m.dmem.get? q).isSome = true → ¬ σ1.own q := fun h1 h2 h3 ↦ by
    rcases hf.2.2.2.2.1 _ h3 with h | h | h
    · exact h1 h
    · exact not_isNone_of_isSome h2 h
    · exact h
  have V : Pre hF rt S σ1 (objsOf (reg m .rdx) (reg m .rcx))
      (a.all B (asEntry m st.data).dmem (reg m .rdx)) (asEntry m st.data) := by
    show Pre hF rt S σ1 _ (a.all B st.data.dmem (reg m .rdx)) _
    rw [hall]
    have hos : ∀ o ∈ objsOf (reg m .rdx) (reg m .rcx),
        o ∈ [((reg m .rdx, 296) : Blk), (reg m .rcx, 24), (reg m .rdi, 296)] := fun o ho ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
      exact ho.imp_right .inl
    exact
      { ok := h.run.ok
        pre := hpre
        df := .of h.run.df.align hA.df
        obj := fun o ho ↦ by
          obtain ⟨hm, hn, hs, hg⟩ := h.run.obj o (hos o ho)
          exact ⟨fun i hi ↦ hf.kept_at (hm i hi) (hs i hi).1 fun h ↦ h, hn,
            fun i hi ↦ ⟨hown (hs i hi).1 (hm i hi), (hs i hi).2⟩, hg⟩
        objsApart := h.run.objsApart.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))
        live := fun b hb ↦ hl b (h.run.live b (hsub.subset hb))
        nodup := h.run.nodup.sublist hsub
        blocks := fun b hb i hi ↦ ⟨(h.run.blocks b (hsub.subset hb) i hi).1,
          fun o ho ↦ (h.run.blocks b (hsub.subset hb) i hi).2 o (hos o ho)⟩ }
  have P : Pushed hF rt S σ1 (asEntry m st.data) st.data :=
    ⟨hA.rsp, fun _ h ↦ h, fun _ _ ↦ rfl, hA.words, RtPre.of_push (j := hF.P) (S := S + 8) (σ := σ1)
      (show RtPre rt (S + 8 + hF.P) σ1 (asEntry m st.data) by
        rw [show S + 8 + hF.P = S + hF.P + 8 by omega]; exact hpre) hA.rsp (fun _ h ↦ h) fun _ _ ↦ rfl⟩
  have H : HeadRun a B (reg m .rdx) (reg m .rcx) (asEntry m st.data) st.data := ⟨hat, hrows, hA.slotE, hA.slotU⟩
  refine (free_run V P H hp hp2 hS hfree rfl hA.df hA.r14 hA.r15 hA.pc).mono fun st' hD ↦ ?_
  obtain ⟨hpc, hrsp, ⟨σ', hpost, hlive, hdf⟩, hhole⟩ := hD
  have hall' : a.all B (asEntry m st.data).dmem (reg m .rdx) = a.all B m.dmem (reg m .rdx) := hall
  rw [hall'] at hpost hlive
  have hf2 : Frame rt σ1 σ' (scratch m (S + hF.P + 8)) (InBlocks (a.all B m.dmem (reg m .rdx))) (asEntry m st.data)
      st'.data := Frame.of_postRel hpost fun _ h ↦ h
  have hf3 := (hf0.trans hf2).mono (W' := fun p ↦ scratch m (S + hF.P + 8) p ∨ InRange (reg m .rdi) 32 p)
    (G' := InBlocks (a.all B m.dmem (reg m .rdx))) (fun p hp ↦ hp.elim (hW p) .inl) fun p hp ↦ hp.elim False.elim id
  refine ⟨?_, hrsp, σ', ⟨⟨⟨hpost.regs, hf3.1⟩, hf3.2.1, hf3.2.2.1, hf3.2.2.2.1.mono fun p hp ↦ ?_,
      fun p hp ↦ (hf3.2.2.2.2.1 p hp).imp_right (Or.imp_right .inr), hf3.2.2.2.2.2⟩, hf3.2.2.2.2.1,
      fun b hb hn ↦ ?_, fun b hb ↦ ?_, hh.trans hhole, hdf⟩, fun q hq ↦ ?_⟩
  · -- the return address, as at the entry
    rw [hpc]
    refine LibcWitness.retOf_congr rfl fun q hq ↦ ?_
    obtain ⟨hs, hns⟩ := ret_in h.run hq
    refine hf0.get_eq (h.stack hs).1 (fun hw ↦ ?_) (fun h ↦ h) (h.stack hs).2
    rcases hW q hw with hw | hw
    · exact hns hw
    · exact (h.run.obj_off (o := (reg m .rdi, 296)) (by simp) (res32 hw)).2.1 hs
  · rcases hp with hp | (hp | hp) | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl (.inl hp)))
    · exact .inr (.inr (.inl (.inr hp)))
    · exact .inr (.inr (.inr hp))
  · rw [hlive]; exact mem_eraseAll (hl b hb) hn
  · rw [hlive] at hb; exact ho b (mem_eraseAll_old hb)
  · have hr := h.run.obj_off (o := (reg m .rdi, 296)) (by simp) (res32 hq)
    refine hf2.get_eq (hown hr.1 hr.2.2) (fun hs ↦ hr.2.1 (scratch_ret hs)) (fun ⟨b, hb, hin⟩ ↦
      h.blk_not_res (hsub.subset hb) hin (res32 hq)) (hf0.kept_at hr.2.2 hr.1 fun h ↦ h)

end

end ProverX64V3Clmul.Shim.ProveExec
