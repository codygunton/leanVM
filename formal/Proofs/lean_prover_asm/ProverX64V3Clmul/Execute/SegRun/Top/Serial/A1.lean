module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.W2
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PreAlloc
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksA
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksA

/-!
# `segments::run`'s serial part (x86-64): iteration 1, the cursors' block

- `sc_malloc`: `malloc` between two templates without windows (`AfterAlloc` at its return);
- `iter1_alloc`: from iteration 1 (`Iter1`, 126) to `malloc`'s return (139, `Iter1Buf`): RAX is the block of
  `8` bytes for each stream, or null. The test of RAX is the next walk's (`a1m`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState walkEmits interpMark Stream)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk execInterp)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim leaf_of leaf_rsp)

@[expose] public section

/-- **At `malloc`'s return**, the objects still at `x`: ghost `j` is the result for `n` bytes; a block handed out
joined the function's own blocks `own`. -/
def AfterAlloc [Host] (c : Ctx) (it : BitVec 64) (x : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr) (n j : Nat)
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  BaseG c it g ∧ m.df = false ∧ ∃ (σ' : RtState) (own' : List Region),
    ((g j = 0#64 ∧ own' = own) ∨ (g j ≠ 0#64 ∧ own' = (g j, n) :: own)) ∧
      Sofar c σ' (bl ++ own') tb m.dmem ∧
      SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads x es bl tb (c.virt m.dmem)

/-- **What iteration 1 knows of the model**: the walk from `s` stopped at the mark's state `y`, whose mark
`mk` is the stream `sm` with the entries' slice `e`; the walk from there ended at `t`; the ghosts hold
`at1`'s words (61, 62) and the streams' count (64). -/
structure It1 [Kraken.Labels] (c : Ctx) (s y t : WalkState GPow) (mk : Nat) (e : BitVec 64 × Nat)
    (sm : Stream) (g : Nat → BitVec 64) : Prop where
  walk1 : Walk (execInterp c.plan) .first s (.ok (true, y))
  mark : interpMark c.plan y.2.1.pc = some mk
  stream : y.2.1.streams[mk]? = some sm
  entries : t.2.1.entries = y.2.1.entries
  present : sm.entries.isSome = (e.1 != 0)
  size : ∀ a, sm.entries = some a → a.size = e.2
  ghosts : MkG y mk e g
  walk2 : Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (true, t))
  fp : (g 61).toNat / 2 ^ 32 = t.2.1.fp
  nextFree : (g 62).toNat % 2 ^ 32 = t.2.1.nextFree
  count : (g 64).toNat = t.2.1.streams.size
  pos : 0 < t.2.1.streams.size

/-- The steps at iteration 1: the two walks' emits after `es'`. -/
def it1Es [Kraken.Labels] (c : Ctx) (s y : WalkState GPow) (mk : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) : List ProverAsm.Model.Trace.Emit :=
  c.es0 ++ es' ++ walkEmits c.plan c.prog .first s.2.2 s.1 s.2.1 ++
    walkEmits c.plan c.prog (.at y.2.1.pc mk 1) y.2.2 y.1 y.2.1

/-- **At the return of the cursors' `malloc`** (139): ghost 57 is the stream's length, 65 the block. -/
def Iter1Buf [Host] (c : Ctx) (it : BitVec 64) (s : WalkState GPow)
    (es' : List ProverAsm.Model.Trace.Emit) (st : MachineState) : Prop :=
  ∃ (y t : WalkState GPow) (mk : Nat) (e : BitVec 64 × Nat) (sm : Stream) (g : Nat → BitVec 64)
    (bl : List Region) (tb : Option GPowHdr), It1 c s y t mk e sm g ∧
      g 57 = (if e.1 = 0#64 then 0#64 else BitVec.ofNat 64 e.2) ∧
      At2 c.k c.m0 frameSize (Out c) NoH a1m
        (AfterAlloc c it t (it1Es c s y mk es') bl [] tb (8 * t.2.1.streams.size) 65) g st

end

public section

/-- The facts of the model stay where their ghosts do. -/
theorem It1.congr [Kraken.Labels] {c : Ctx} {s y t : WalkState GPow} {mk : Nat} {e : BitVec 64 × Nat}
    {sm : Stream} {g g' : Nat → BitVec 64} (h : It1 c s y t mk e sm g)
    (hg : ∀ j ∈ [47, 51, 55, 56, 58, 61, 62, 64], g' j = g j) : It1 c s y t mk e sm g' where
  walk1 := h.walk1
  mark := h.mark
  stream := h.stream
  entries := h.entries
  present := h.present
  size := h.size
  ghosts :=
    { pc := by rw [hg 47 (by decide)]; exact h.ghosts.pc
      fp := by rw [hg 47 (by decide)]; exact h.ghosts.fp
      nextFree := by rw [hg 58 (by decide)]; exact h.ghosts.nextFree
      mark := by rw [hg 51 (by decide)]; exact h.ghosts.mark
      ents := by rw [hg 55 (by decide)]; exact h.ghosts.ents
      len := by rw [hg 56 (by decide)]; exact h.ghosts.len }
  walk2 := h.walk2
  fp := by rw [hg 61 (by decide)]; exact h.fp
  nextFree := by rw [hg 62 (by decide)]; exact h.nextFree
  count := by rw [hg 64 (by decide)]; exact h.count
  pos := h.pos

/-- A contract as one whose run may stop, at no state. -/
theorem spec_orNever [Host] {e : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : Spec e P Q) (m : MachineData) (hm : P m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ False) ⟨m, e⟩ :=
  (h m hm).mono fun _ h' ↦ .inl h'

/-- Eight times a count below `2 ^ 61`, as `leaq (,%r,8)` computes it. -/
theorem mul8_toNat {a : BitVec 64} {n : Nat} (ha : a.toNat = n) (hn : 40 * n ≤ 2 ^ 64) :
    (BinOp.apply .mul .W64 a (BitVec.ofNat 64 8)).toNat = 8 * n := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [ha]
  omega

variable [Host] {c : Ctx} {it : BitVec 64} {σ : RtState} {bl own : List Region} {tb : Option GPowHdr}
  {st : MachineState} {s x : WalkState GPow} {es' es : List ProverAsm.Model.Trace.Emit}

/-- **`malloc(n)` between two templates without windows**: from the leaf `S` (its machine `st1`) of a walk at
`A` to `B` at its return, RAX the ghost `j`. -/
theorem sc_malloc (hL : Layout c) (hmal : MallocSpec c.rt (c.S + walkFrame))
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) {A B : Cut2} {i' ret' : Nat}
    {regs' : List (Reg64 × Sym)} {words' : List Write} (hBe : B = sc i' regs' words' (ret := ret'))
    {g : Nat → BitVec 64} (hg : BaseG c it g) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g st) (hAr : A.regions g = baseRegions c)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt st.data.dmem))
    (hso : Sofar c σ (bl ++ own) tb st.data.dmem) (hdf : st.data.df = false) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt c.k g st.data) S st1.data)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {lim0 : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim0 = true) (hlim0 : FrLim lim0)
    (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call "malloc" i')) {n : Nat} (hn : 0 < n)
    (hrdi : (reg st1.data .rdi).toNat = n) {σs : List (Nat × Sym)} {j : Nat}
    {lim : List (Nat × Nat × Nat)} (hσ : ∀ q ∈ σs, 45 ≤ q.1) (hj : 45 ≤ j)
    (hok : callOk2 σs [(.rax, j)] [] A B 13 S lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (covered σs (exOf [(.rax, j)] []) A B) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 frameSize (Out c) NoH B
      (AfterAlloc c it x es bl own tb n j)
      (gC σs [(.rax, j)] [] (A.envAt c.k g st.data) st2.data) st2) st1 := by
  have h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hAr]; rfl
  have hl := leaf_of hA h0 hso hm hw hlim0
  have hrsp1 := leaf_rsp h0 hm hrsp
  have hso1 := hl.sofar
  have h1 := h.onStack hL hso hso1 hl.kept hl.out
  set E := A.envAt c.k g st.data
  have hEr : ∀ {r : Nat} {b : BitVec 64} {k : Nat}, E.regions[r]? = some (b, k) →
      (baseRegions c)[r]? = some (b, k) := fun {r b k} hr ↦ by
    have hr' : (A.regions g)[r]? = some (b, k) := hr
    rwa [hAr] at hr'
  -- the template's regions: data memory, neither the runtime's nor on the callee's stack
  have hmapped : ∀ (r : Nat) (b : BitVec 64) (k : Nat), E.regions[r]? = some (b, k) →
      ∀ i < k, (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
    fun r b k hr i hi ↦ hl.kept _ (hA.wf.mapped r b k hr i hi)
  have happ : ∀ (r : Nat) (b : BitVec 64) (k : Nat), E.regions[r]? = some (b, k) → ∀ i < k,
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratch st1.data (c.S + walkFrame) (b + BitVec.ofNat 64 i) := fun r b k hr i hi ↦ by
    by_cases hr' : r ∈ wIdx
    · have hno := not_out_of_wIdx hr' (hEr hr) hi
      exact ⟨fun ha ↦ hno (hso1.out_of_own ha), fun ha ↦ hno (hso1.out_of_calleeScratch hL hrsp1 ha)⟩
    · have hs := serial_static hL hso1 h1 (hEr hr) hr' hi
      exact ⟨hs.1.1, fun ha ↦ hs.2.1 (scratchRet_of_scratch (scratch_callee hrsp1 ha))⟩
  have hPc : RtPre c.rt (c.S + walkFrame) σ st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧
      st1.data.df = false :=
    ⟨hso1.rtPre_callee hrsp1, by rw [hrdi]; exact hn, hm.df.trans hdf⟩
  have hi : B.i = i' := by rw [hBe]; rfl
  refine (At2.callS (Stp := fun _ ↦ False) (B := B) (P' := AfterAlloc c it x es bl own tb n j)
    (H' := NoH) hA hm hpc (spec_orNever (hmal σ)) hPc hi (σ := σs) (res := [(.rax, j)]) (resM := [])
    (p := 13) (lim := lim) (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (c.S + walkFrame) a ∨ False ∨
      (st1.data.dmem.get? a).isNone) hok fun st2 hpost ↦ ?_).mono fun _ h' ↦ h'.elim id False.elim
  obtain ⟨⟨σ', ha⟩, hdf2⟩ := hpost
  rw [hrdi] at ha
  obtain ⟨own', hown, hso2, hpre2⟩ := h1.malloc hL htb0 hso1 hrsp1 ha
  set g' := gC σs [(.rax, j)] [] E st2.data with hg'd
  have hgl : ∀ i < 45, g' i = g i := fun i hi' ↦ by
      rw [hg'd, gC_gok σs [(.rax, j)] [] E st2.data i (Bool.eq_false_iff.mpr fun hc ↦ by
        have : i = j := by simpa [exOf] using hc
        omega)]
      unfold sv
      have : σs.lookup i = none := by
        rw [List.lookup_eq_none_iff]
        intro q hq
        have := hσ q hq
        simp only [bne_iff_ne, ne_eq]
        omega
      rw [this]
      rfl
  have hg' : BaseG c it g' := Merge.baseG_of_low hg hgl
  have ej : g' j = reg st2.data .rax := by
    have hf : [(Reg64.rax, j)].find? (fun q ↦ q.2 == j) = some (Reg64.rax, j) := by simp
    rw [hg'd]
    unfold gC
    rw [hf]
  have hRB : ∀ r < 13, (B.envAt c.k g' st2.data).regions[r]? = (baseRegions c)[r]? := fun r _ ↦ by
    show (B.regions g')[r]? = _
    rw [hBe, hg'.regions i' regs' words' [] [] [] [] [] ret' [] [] [], List.map_nil, List.append_nil]
  have hlen : B.rs.length ≤ 13 := by rw [hBe]; exact Nat.le_refl _
  refine ⟨hso1.allocEff hL hrsp1 ha.1 hmapped happ, (fun q hq ↦ by cases hq), fresh2_none hlen,
    (fun q hq ↦ by rw [hBe] at hq; cases hq), fun q hq ↦ ?_, fun a ha' ↦ ?_, hg', hdf2, σ', own', ?_,
    hso2, hpre2⟩
  · -- the bounds: the spills' and the constants' alignment
    have hq' : q ∈ spillAligned ++ [] := by rw [hBe] at hq; exact hq
    rw [List.append_nil] at hq'
    exact spill_ok hg' hL ((hRB 0 (by decide)).trans rfl) ((hRB 10 (by decide)).trans rfl)
      ((hRB 11 (by decide)).trans rfl) q hq'
  · -- the frame
    exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) hcv
      (fun _ h ↦ h) a ha').elim .inl fun h ↦ .inr (.inl h)
  · rw [ej]
    exact hown

/-- **Iteration 1's first allocation**: from 126 to the return of the cursors' `malloc` (139). -/
theorem iter1_alloc (hp : Placed code c.k) (hL : Layout c)
    (hmal : MallocSpec c.rt (c.S + walkFrame)) (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (h : Iter1 c it s es' st) :
    Eventually (step1 Host.exe) (fun st' ↦ Iter1Buf c it s es' st') st := by
  obtain ⟨y, t, mk, e, sm, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, σ, bl, tb, hA⟩ := h
  have hI : It1 c s y t mk e sm g := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨hg, hdf, hso, hpre⟩ := hA.p
  have hwR : w2n.regions g = baseRegions c := by
    have h : w2n.regions g = _ := hg.regions _ _ _ [] _ _ _ _ _ _ _ _
    exact h.trans (List.append_nil _)
  obtain ⟨hw, hrsp, hdi, hok, hcv⟩ := w2n_leaf
  refine At2.walk hp hA wW2n ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hrdi : (reg st1.data .rdi).toNat = 8 * t.2.1.streams.size := by
    have e1 : reg st1.data .rdi = BinOp.apply .mul .W64 (g 64) (BitVec.ofNat 64 8) :=
      hm1.regs .rdi _ hdi
    rw [e1]
    exact mul8_toNat h11 hpre.streams_le
  refine (sc_malloc hL hmal htb0 (own := []) (B := a1m) rfl hg hA hwR hpre
    (by rw [List.append_nil]; exact hso) hdf hm1 hrsp hw limM_fr hpc1 (Nat.mul_pos (by decide) h12)
    hrdi (fun q hq ↦ by rw [List.mem_singleton] at hq; subst hq; decide) (by decide) hok hcv).mono
    fun st' h ↦ ?_
  set E := w2n.envAt c.k g st.data
  have gk : ∀ j, (exOf [(Reg64.rax, 65)] []).contains j = false →
      gC [(57, lenSym)] [(.rax, 65)] [] E st'.data j = (sv [(57, lenSym)] j).eval E := fun j hj ↦
    gC_gok [(57, lenSym)] [(.rax, 65)] [] E st'.data j hj
  refine ⟨y, t, mk, e, sm, _, bl, tb, hI.congr fun j hj ↦ ?_, ?_, h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact gk _ (by decide)
  · refine (gk 57 (by decide)).trans ?_
    have e55 : E.vars 55 = e.1 := h7.ents
    have e56 : E.vars 56 = BitVec.ofNat 64 e.2 := h7.len
    show lenSym.eval E = _
    simp only [lenSym, Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64,
      BitVec.and_self, beq_iff_eq, e55, e56]
    by_cases he : e.1 = 0#64 <;> simp [he]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
