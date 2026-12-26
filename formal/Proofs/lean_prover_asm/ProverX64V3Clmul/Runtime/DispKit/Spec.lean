module

public import ProverX64V3Clmul.Runtime.DispKit.Release
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# Inline pool dispatches: the kit's theorems (x86-64)

A site gives its numbers (`DispSite`) and its walks with their checks: `DispCode` (the head, the
dispatch lock and the job's words up to the opening store, the locks' release) and, for a site whose
inline path calls the trampoline, `InlCode` (the inline path and the clear). What the site does from the opening
store to the end of its wait for the workers is the pool's part (`PoolRun`). The kit proves:

- `disp_specK` (`DispSpecK`): from the head, under the pool's part and the trampoline's contract, to a
  stop entry or the dispatch's end (`AtDoneK`);
- `disp_spec_poolK` (`DispSpecPoolK`): as `disp_specK` for a site whose inline path is its own,
  to a stop entry, the dispatch's end or the inline path's head.

The dispatch's own code stops nowhere: each of its stop calls (`unwrap_failed` on a poisoned
dispatch or panic lock, `slice_index_fail` with no worker, `resume_unwind` of a worker's payload)
sits on a slow path whose condition the walks' checks name (`lockBad`, `unlockBad`) and the pool's
state refutes (`open_step`, `unlock_step`). The kit's theorems state this: `DispSpecKIn Stp` and
`DispSpecPoolKIn Stp` take the pool's part and the trampoline's contract with their stops in `Stp`
(`CallOrStop`) and stop only in `Stp`. `DispSpecK` and `DispSpecPoolK` are their instances at
`AtStop` (`SpecOrStop`).

The context's facts at the head (`HeadInv`) are the site's: `KeccakGkr.Prove.DispKitProve` derives
them for `Witness::prove`'s three sites from `ProvePre` and the run so far.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

section
variable [Kraken.Labels]

/-- **A site's walks on the pool's path**, with their checks: the head (`H`, its registers `rs`), and from `POOL`'s test on, but
for the wait (`O`: to the opening store, and the release). -/
structure DispCode (code : List Directive) (K : DispSite) where
  rs : List (Reg64 × Sym)
  H : HeadCode code K rs
  O : OpenCode code K rs H.pool

/-- **A site's inline path and clear**, with their checks: the inline path (`inlS` from
`K.inl`), the clear from the trampoline's return (`K.tback`) and from the clear (`K.clear`), the
registers `tr` the inline path keeps (callee-saved, named by the head's walk `rs`), those `itR`
that hold `IN_TASK`'s address there. The clear's walk from the trampoline's return has its own
cuts (`cutsT`), for a site whose return jumps to the clear that the inline path's walk stops at. -/
structure InlCode (code : List Directive) (K : DispSite) (rs : List (Reg64 × Sym)) where
  jt : List (Nat × Nat)
  cuts : List Nat
  /-- The cuts of the clear's walk from `K.tback`. -/
  cutsT : List Nat := cuts
  tr : List (Reg64 × DVal)
  itR : List Reg64
  lvI : List Leaf
  wI : run code jt cuts K.inl (inlS K.fsz) = some lvI
  okI : inlOk K tr lvI = true
  lvT : List Leaf
  wT : run code jt cutsT K.tback (clrS K itR) = some lvT
  okT : clrOk K tr lvT = true
  lvE : List Leaf
  wE : run code jt cuts K.clear (clrS K itR) = some lvE
  okE : clrOk K tr lvE = true
  okItR : itROk K tr itR = true
  okRs : rsOk K tr rs = true
  okSv : savedOk tr = true
  /-- No register holds the lock (`DispSite.lockRegs`): the inline path takes no lock, so the
  trampoline's entry cannot know one (`AtTramp.regs`). -/
  okLR : K.lockRegs = [] := by rfl

end

end

/-! ## The statements -/

@[expose] public section
variable [Host]

/-- **A call that returns or stops in `Stp`**: `SpecOrStop` with its stops `AtStop` replaced by
`Stp` (`specOrStop_iff`). -/
def CallOrStop (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st)
    ⟨m, entry⟩

theorem specOrStop_iff {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} : SpecOrStop entry P Q ↔ CallOrStop AtStop entry P Q :=
  Iff.rfl

/-- **A dispatch**: from the head, under the pool's part (`PoolRun`, `Sd` bytes of stack for the claims; asked, as `HeadThere`, for two
threads or more alone) and the trampoline's contract (`Si` bytes, `PreI` from `AtTramp`, in `DispPost`'s shape) with the output's
bytes `Bf` (none of the call's stack or the dispatch's shared bytes at the head) and the site's facts `Val`, each stopping
only in `Stp`, the machine reaches a stop in `Stp` or the dispatch's end. With no task the call
does not run: `Val` must then hold of the head's memory. A caller whose trampoline's contract asks
that the job's heap blocks lie off the trampoline's stack (`HeapOffStack`) discharges it with
`tramp_scratchRet`. -/
def DispSpecKIn (Stp : MachineState → Prop) {code : List Directive} {K : DispSite}
    (D : DispCode code K)
    (_I : InlCode code K D.rs) (k : Nat) (c : DispCtx) (n Sd Si : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  Placed code k → Sd + drainFrame + 8 ≤ c.S → Si + 8 ≤ c.S →
  ∀ (lines : Nat → BitVec 64 × Nat) (σc : RtState) (st : MachineState),
    (∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines st.data.dmem q) →
    (2 ≤ c.X.T → HeadThere K c σc lines st.data ∧ PoolRun Stp D.O k c n Sd σc lines Bf Val st.data) →
    CallOrStop Stp (Kraken.label! K.tramp)
      (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val) →
    (∀ st', AtTramp K k c n st.data st' → PreI σc lines st'.data) →
    (n = 0 → Val σc lines σc lines st.data st.data) →
    AtHeadK K k c σc lines n st →
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneK K k c σc lines Bf Val st.data σ' lines' st') st

/-- **A dispatch**, its calls' stops any stop entry: `DispSpecKIn AtStop`. -/
def DispSpecK {code : List Directive} {K : DispSite} (D : DispCode code K)
    (I : InlCode code K D.rs) (k : Nat) (c : DispCtx) (n Sd Si : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  DispSpecKIn AtStop D I k c n Sd Si Bf Val PreI

/-- **A dispatch's pool path** (for a site whose inline path is its own): as `DispSpecKIn` without
the trampoline, the machine reaches a stop in `Stp`, the dispatch's end after the join, or the
inline path's head (`AtInl`), which the site goes on from. -/
def DispSpecPoolKIn (Stp : MachineState → Prop) {code : List Directive} {K : DispSite}
    (D : DispCode code K) (k : Nat)
    (c : DispCtx) (n Sd : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop) : Prop :=
  Placed code k → Sd + drainFrame + 8 ≤ c.S →
  ∀ (lines : Nat → BitVec 64 × Nat) (σc : RtState) (st : MachineState),
    (∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines st.data.dmem q) →
    (2 ≤ c.X.T → HeadThere K c σc lines st.data ∧ PoolRun Stp D.O k c n Sd σc lines Bf Val st.data) →
    AtHeadK K k c σc lines n st →
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      (∃ σ' lines', AtDoneK K k c σc lines Bf Val st.data σ' lines' st') ∨
      AtInl K k c D.rs st.data st') st

/-- **A dispatch's pool path**, the pool's stops any stop entry: `DispSpecPoolKIn AtStop`. -/
def DispSpecPoolK {code : List Directive} {K : DispSite} (D : DispCode code K) (k : Nat)
    (c : DispCtx) (n Sd : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop) : Prop :=
  DispSpecPoolKIn AtStop D k c n Sd Bf Val

end

/-! ## The proofs -/

public section

variable [Host] {code : List Directive} {K : DispSite} {k : Nat} {c : DispCtx}
  {lines : Nat → BitVec 64 × Nat} {σc : RtState}
  {n : Nat} {sh : MachineState}

/-- **The pool between two dispatches**, closed, in memory that agrees with the head's on the pool's memory
and the statics. -/
theorem pool_of_agree (hh : AtHeadK K k c σc lines n sh) (hT : 2 ≤ c.X.T)
    {d : DataMem} (hag : ∀ q, PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q ∨
      ProverX64V3Clmul.Runtime.Statics q → d.get? q = sh.data.dmem.get? q) :
    (PoolAt c.X.p c.X.wp c.X.T d ∧ ∃ v, entryClosed ≤ v ∧ WordAt d (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) ∧
      ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → d.get? q = sh.data.dmem.get? q := by
  have P' := (hh.inv.pool hT).of_agree hT (σ' := σc) hag (hh.inv.pool hT).own
  exact ⟨⟨P'.pool, P'.closed⟩, fun q hq ↦ hag q (.inl ⟨hT, .inr (.inl hq)⟩)⟩

/-- **A call from the frame keeps the dispatch's fixed bytes** off `X`. -/
theorem call_keeps_fixed (hh : AtHeadK K k c σc lines n sh) {Bf : BitVec 64 → Prop}
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q) {m m' : MachineData}
    (hkm : Kept sh.data.dmem m.dmem) {S : Nat} {X : BitVec 64 → Prop}
    (hs2 : SameOutside m.dmem m'.dmem
      (fun q ↦ scratch m S q ∨ X q ∨ Bf q ∨ RtMem σc c.X.T lines m.dmem q))
    (hS : ∀ q, scratch m S q → K.Stk c q) {q : BitVec 64}
    (hf : c.X.Fixed sh.data.dmem q) (hX : ¬ X q) : m'.dmem.get? q = m.dmem.get? q := by
  have hI := hh.inv
  have hs : c.X.Shared lines sh.data.dmem q := DispPool.shared_of_fixed hf
  refine hs2 q fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact hI.stackX q ((hS q hx)) hs
  · exact hX hx
  · exact (hBf q hx).2 hs
  · rcases hx with hx | hx | ⟨i, hi, hin⟩
    · exact (hI.own q hs).1 hx
    · exact not_isNone_of_isSome (hkm q (hI.mapped q hs)) hx
    · exact hI.linesApart i hi q hin hf

/-- The frame's word at `itO` holds `IN_TASK`'s address where it does from the head on (`itH`),
from the head's slots and the head's frame words off the slots. -/
theorem itW_of (hh : AtHeadK K k c σc lines n sh) (hit : itH K = true)
    {d : DataMem}
    (hsl' : ∀ s ∈ K.hslots, s.2.1 = 8 →
      WordAt d (c.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c sh.data).toNat)
    (hfr : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      d.get? (c.base + BitVec.ofNat 64 (o + i)) = sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i))) :
    WordAt d (c.base + BitVec.ofNat 64 K.itO) 8 c.X.it.toNat := by
  simp only [itH, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hit
  rcases hit with ⟨hR, hs | ⟨hf, hnh⟩⟩
  · have h' := hsl' _ hs rfl
    simp only [DVal.eval] at h'
    exact h'
  · refine (((hh.itW.resolve_left hnh).resolve_left (not_mem_slots_of_free hf)).resolve_right
      (· hR)).of_agree fun i hi ↦ ?_
    rw [add_add_ofNat]
    exact hfr _ hf i hi

/-- **The inline path**: from its head, under the trampoline's contract with its stops in `Stp`,
to a stop in `Stp` or the dispatch's end. -/
theorem inl_done {Stp : MachineState → Prop} (D : DispCode code K) (I : InlCode code K D.rs)
    (hp : Placed code k)
    (hh : AtHeadK K k c σc lines n sh)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} {Si : Nat}
    (hSi : Si + 8 ≤ c.S)
    (htr : CallOrStop Stp (Kraken.label! K.tramp)
      (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val))
    (hpre : ∀ st', AtTramp K k c n sh.data st' → PreI σc lines st'.data)
    (hempty : n = 0 → Val σc lines σc lines sh.data sh.data) {st : MachineState}
    (h : AtInl K k c D.rs sh.data st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneK K k c σc lines Bf Val sh.data σ' lines' st') st := by
  have hI := hh.inv
  have hsl := D.O.okSl
  have hf := hI.fr
  have hrs : rsOk K K.callRegs D.rs = true := List.all_eq_true.mpr fun r hr ↦ by
    have := List.all_eq_true.mp D.O.okCR r hr
    simp only [Bool.and_eq_true] at this
    have h2 := this.2
    revert h2
    cases r.2.headSym K with
    | some s => exact id
    | none =>
      intro h2
      have h3 : (decide (r.2 = DVal.lock) && regIn K.lockRegs r.1) = true := h2
      rw [I.okLR] at h3
      simp [regIn] at h3
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8; have := hf.al
  have hS0 : ∀ q, K.Stk c q → ¬ c.X.Shared lines sh.data.dmem q := hI.stackX
  have hhs : ∀ s ∈ K.hslots, s ∈ K.slots := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp D.O.okHs s hs)
  have hsl8 : ∀ s ∈ K.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (K.fsz - 8) ∧ 0 < s.2.1 ∧ s.2.1 ≤ 8 := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp hsl s hs)
  have hfrIt : ∀ {o : Nat}, o < K.fsz → c.base + BitVec.ofNat 64 o ≠ c.X.it := fun ho e ↦
    hS0 _ (hI.fr.frame_stack ho) (shared_it e)
  have hstat : ∀ {d : DataMem} {sl : List (Nat × Nat × DVal)}, PubKeep K c sl sh.data d →
      ∀ {q : BitVec 64}, 2 ≤ c.X.T → ProverX64V3Clmul.Runtime.Statics q →
        d.get? q = sh.data.dmem.get? q := fun hk _ hT hq ↦ by
    obtain ⟨a, b, e⟩ := statics_shared hI hT hq
    exact hk.shared hI a b e
  refine Eventually.bind (inl_step hp hh hsl D.O.okHs D.O.okN hrs I.okRs I.wI I.okI h) fun s1 h1 ↦ ?_
  rcases h1 with ⟨ht, htr1⟩ | ⟨hn0, hpc1, hrsp1, hdf1, hd1, hregs1⟩
  · -- the trampoline
    have hPre := hpre s1 ht
    obtain ⟨dm, pcm⟩ := s1
    have hpc0 : pcm = Kraken.label! K.tramp := ht.pc
    subst hpc0
    have hkm : Kept sh.data.dmem dm.dmem := ht.keep.kept
    have hcell : WordAt dm.dmem c.X.cell 8 c.X.w0 := hI.pub.cellW.of_agree fun i hi ↦ by
      have hin : InRange c.X.cell 8 (c.X.cell + BitVec.ofNat 64 i) :=
        ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
      exact ht.keep.shared hI (.inr (.inr (.inr hin)))
        (fun hm ↦ (hI.pool hm.1).cellApart i hi hm.2) fun he' ↦ hI.pub.itCell (he' ▸ hin)
    have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
    refine Eventually.bind (htr dm ⟨ht.rdi, ht.rsi, ht.rdx, ht.pos,
      stackOk_of hf ht.rsp hSi (fun q hq ↦ hkm q (hI.stkMapped q hq)),
      by rw [ht.rsp, hbase]; omega, ht.df, hcell, hI.pub.w0, hPre⟩)
      fun s2 h2 ↦ ?_
    rcases h2 with ⟨hpc2, hrsp2, hpost⟩ | hstop
    swap
    · exact .done _ (.inl hstop)
    obtain ⟨hsv, hdf2, σ', lines', hst, hso, hval⟩ := hpost
    have hcallS : ∀ q, scratch dm Si q → K.Stk c q := fun q hq ↦
      (callee_low hf ht.rsp hSi hq).elim (fun h ↦ hf.frame_stk (low_frame hf h))
        fun h ↦ (hf.out_stack h).1
    have hfr2 : ∀ {o : Nat}, 16 ≤ o → o < K.fsz →
        s2.data.dmem.get? (c.base + BitVec.ofNat 64 o) = dm.dmem.get? (c.base + BitVec.ofNat 64 o) :=
      fun h16 ho ↦ by
        obtain ⟨f1, f2, f3⟩ := frame_hi hf h16 ho
        exact call_keeps hh hBf hkm hso (fun q hq ↦ callee_low hf ht.rsp hSi hq)
          (fun _ hq ↦ hq.elim) f1 f2 f3
    have hsl2 : ∀ s ∈ K.hslots, WordAt s2.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1
        (s.2.2.eval c sh.data).toNat := fun s hs ↦ (ht.keep.slots s hs).of_agree fun i hi ↦ by
      rw [add_add_ofNat]
      have := hsl8 s (hhs s hs)
      exact hfr2 (by omega) (by omega)
    have hff2 : ∀ o, frameFree K o 8 = true → ∀ i < 8,
        s2.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
          sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) := fun o hf i hi ↦ by
      have hf' := hf
      simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
      rw [hfr2 (by omega) (by omega)]
      exact frame_same hI ht.keep (by omega) (by omega) (offSlots_of_free hI.fr hsl hf hi)
    have hsl2' : ∀ s ∈ K.hslots, s.2.1 = 8 → WordAt s2.data.dmem (c.base + BitVec.ofNat 64 s.1) 8
        (s.2.2.eval c sh.data).toNat := fun s hs h8 ↦ by rw [← h8]; exact hsl2 s hs
    have hregs2 : ∀ r ∈ I.tr, reg s2.data r.1 = r.2.eval c sh.data := fun r hr ↦
      (hsv.1 r.1 (List.all_eq_true.mp I.okSv r hr)).trans (htr1 r hr)
    have hrsp2' : rspOf s2.data = c.base + 16#64 := by
      rw [hrsp2, ht.rsp, BitVec.add_assoc]
      rfl
    have hkS : ∀ q, K.Stk c q ∨ q = c.X.it → (sh.data.dmem.get? q).isSome → (s2.data.dmem.get? q).isSome :=
      fun q h hq ↦ hsv.2 q (fun hr ↦ by
        have hs : ¬ σc.own q ∧ (sh.data.dmem.get? q).isSome ∧
            ∀ i < c.X.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := by
          rcases h with h | rfl
          · exact ⟨hI.stkOwn q h, hI.stkMapped q h, fun i hi hl ↦ hI.stackX q h (.inl (.inr (.inr ⟨i, hi, hl⟩)))⟩
          · have hfx : c.X.Fixed sh.data.dmem c.X.it := .inr (.inl (inRange_self _))
            exact ⟨(hI.own _ (DispPool.shared_of_fixed hfx)).1, hI.mapped _ (DispPool.shared_of_fixed hfx),
              fun i hi hl ↦ hI.linesApart i hi _ hl hfx⟩
        rcases hr with hr | hr | ⟨i, hi, hl⟩
        · exact hs.1 hr
        · exact not_isNone_of_isSome (hkm q hs.2.1) hr
        · exact hs.2.2 i hi hl) (hkm q hq)
    refine Eventually.bind (clear_step hp hh I.okItR I.wT I.okT (hpc2.trans ht.retA) hrsp2'
      hkS (fun h ↦ itW_of hh h hsl2' hff2) hregs2 hsl2' hff2)
      fun s3 h3 ↦ .done _ (.inr ⟨σ', lines', ?_⟩)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h3
    have hpa : 2 ≤ c.X.T → (PoolAt c.X.p c.X.wp c.X.T s3.data.dmem ∧
          ∃ v, entryClosed ≤ v ∧ WordAt s3.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) ∧
        ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → s3.data.dmem.get? q = sh.data.dmem.get? q :=
      fun hT ↦ pool_of_agree hh hT fun q hq ↦ by
        have PP := hI.pool hT
        rcases hq with hq | hq
        · rw [e6 q fun e ↦ PP.itApart (e ▸ hq),
            call_keeps_fixed hh hBf hkm hso hcallS (.inl ⟨hT, hq⟩) (fun h ↦ h)]
          exact ht.pool q hT hq
        · rw [e6 q fun e ↦ hI.pub.itStatics (e ▸ hq),
            call_keeps_fixed hh hBf hkm hso hcallS (.inr (.inr (.inl hq))) (fun h ↦ h)]
          exact hstat ht.keep hT hq
    exact done_of hh hkm ht.keep.same ht.keep.frame hst hsv.2 hso
      (fun q hq ↦ callee_low hf ht.rsp hSi hq) (fun _ hq ↦ hq.elim) hval e5 e6 (fun q hq ↦ .inl hq)
      (fun q hq _ ↦ e6 q fun e ↦ hq (.inl e))
      (fun s hs ↦ (hsl2 s hs).of_agree fun i hi ↦ by
        have := hsl8 s (hhs s hs)
        rw [add_add_ofNat]
        exact e6 _ (hfrIt (by omega)))
      e7 (fun hT ↦ (hpa hT).1) (fun hT ↦ (hpa hT).2) e1 e2 (e3.trans hdf2) e4
  · -- no task
    have hkd1 : Kept sh.data.dmem s1.data.dmem := fun q hq ↦ by rw [hd1]; exact h.keep.kept q hq
    have hsl1 : ∀ s ∈ K.hslots, WordAt s1.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1
        (s.2.2.eval c sh.data).toNat := fun s hs ↦ by rw [hd1]; exact h.keep.slots s hs
    have hff1 : ∀ o, frameFree K o 8 = true → ∀ i < 8,
        s1.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
          sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) := fun o hf i hi ↦ by
      have hf' := hf
      simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
      rw [hd1]
      exact frame_same hI h.keep (by omega) (by omega) (offSlots_of_free hI.fr hsl hf hi)
    have hsl1' : ∀ s ∈ K.hslots, s.2.1 = 8 → WordAt s1.data.dmem (c.base + BitVec.ofNat 64 s.1) 8
        (s.2.2.eval c sh.data).toNat := fun s hs h8 ↦ by rw [← h8]; exact hsl1 s hs
    refine Eventually.bind (clear_step hp hh I.okItR I.wE I.okE hpc1 hrsp1 (fun q _ h ↦ hkd1 q h)
      (fun h ↦ itW_of hh h hsl1' hff1) hregs1 hsl1' hff1) fun s3 h3 ↦ .done _ (.inr ⟨σc, lines, ?_⟩)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h3
    have hpa : 2 ≤ c.X.T → (PoolAt c.X.p c.X.wp c.X.T s3.data.dmem ∧
          ∃ v, entryClosed ≤ v ∧ WordAt s3.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) ∧
        ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → s3.data.dmem.get? q = sh.data.dmem.get? q :=
      fun hT ↦ pool_of_agree hh hT fun q hq ↦ by
        have PP := hI.pool hT
        rcases hq with hq | hq
        · rw [e6 q fun e ↦ PP.itApart (e ▸ hq), hd1]
          exact h.pool q hT hq
        · rw [e6 q fun e ↦ hI.pub.itStatics (e ▸ hq), hd1]
          exact hstat h.keep hT hq
    exact done_of hh (m := sh.data) (m' := sh.data) (S := 0) (X := fun _ ↦ False) (Bf := Bf)
      (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (rtStep_refl hI) (fun _ _ h ↦ h)
      (fun _ _ ↦ rfl) (fun q hq ↦ absurd (show _ < 0 from hq) (Nat.not_lt_zero _))
      (fun _ hq ↦ hq.elim) (hempty hn0) (fun q hq ↦ e5 q (hkd1 q hq)) (W3 := PubSet K c sh.data)
      (fun q hq ↦ (e6 q fun e ↦ hq (.inl e)).trans (by rw [hd1]; exact h.keep.same q hq))
      (fun _ h ↦ h)
      (fun q hq hin ↦ (e6 q fun e ↦ hq (.inl e)).trans (by rw [hd1]; exact h.keep.frame q hq hin))
      (fun s hs ↦ (hsl1 s hs).of_agree fun i hi ↦ by
        have := hsl8 s (hhs s hs)
        rw [add_add_ofNat]
        exact e6 _ (hfrIt (by omega)))
      e7 (fun hT ↦ (hpa hT).1) (fun hT ↦ (hpa hT).2) e1 e2 (e3.trans hdf1) e4

/-- **A dispatch**, stopping only where its calls do. -/
theorem disp_specKIn (Stp : MachineState → Prop) (D : DispCode code K) (I : InlCode code K D.rs)
    (k : Nat) (c : DispCtx) (n Sd Si : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) :
    DispSpecKIn Stp D I k c n Sd Si Bf Val PreI := by
  intro hp hSd hSi lines σc st hBf hrun htr hpreI hempty hh
  refine Eventually.bind (head_step D.H hp hh) fun s1 h1 ↦ ?_
  rcases h1 with hi | hpl
  · exact inl_done D I hp hh hBf hSi htr hpreI hempty hi
  · obtain ⟨H, hr⟩ := hrun hpl.T2
    exact pool_end D.O hp hh H hSd hBf hr D.O.wO D.O.okO hpl

/-- **A dispatch.** -/
theorem disp_specK (D : DispCode code K) (I : InlCode code K D.rs) (k : Nat) (c : DispCtx)
    (n Sd Si : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) :
    DispSpecK D I k c n Sd Si Bf Val PreI :=
  disp_specKIn AtStop D I k c n Sd Si Bf Val PreI

/-- **A dispatch's pool path**, stopping only where the pool's part does. -/
theorem disp_spec_poolKIn (Stp : MachineState → Prop) (D : DispCode code K) (k : Nat) (c : DispCtx)
    (n Sd : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop) :
    DispSpecPoolKIn Stp D k c n Sd Bf Val := by
  intro hp hSd lines σc st hBf hrun hh
  refine Eventually.bind (head_step D.H hp hh) fun s1 h1 ↦ ?_
  rcases h1 with hi | hpl
  · exact .done _ (.inr (.inr hi))
  · obtain ⟨H, hr⟩ := hrun hpl.T2
    exact (pool_end D.O hp hh H hSd hBf hr D.O.wO D.O.okO hpl).mono fun _ h ↦ h.elim .inl fun h' ↦ .inr (.inl h')

/-- **A dispatch's pool path.** -/
theorem disp_spec_poolK (D : DispCode code K) (k : Nat) (c : DispCtx) (n Sd : Nat)
    (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop) :
    DispSpecPoolK D k c n Sd Bf Val :=
  disp_spec_poolKIn AtStop D k c n Sd Bf Val

end

#guard_axioms disp_specKIn
#guard_axioms disp_specK
#guard_axioms disp_spec_poolKIn
#guard_axioms disp_spec_poolK
#guard_axioms tramp_scratchRet

end ProverX64V3Clmul.DispKit
