module

public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Access

/-!
# `Segment::over` (x86-64): the walks' environment

`oenv F sa st rs ro`: the environment of a machine state `st` of `over`'s body: region 0 the frame
(the 184 bytes at `F`: a callee's return address, the 120 bytes of locals, the six pushes, the
return address), region 1 the segment (272 bytes at `sa`), then the regions `rs`, those of `ro`
read-only. RSP is `F + 8` in the body.

- `Base F sa d`: the frame and the segment data memory in `d`, not wrapping, apart.
- `oenv_wf`: the environment is well formed when `Base` holds and each further region is mapped,
  does not wrap, is apart from the frame and the segment, and the further regions are read-only
  unless there is one.
- `Same st0 st`: what a run without writes keeps: memory, RSP, RDI, the registers `ks`, XMM0 and
  XMM3, the direction flag.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool.Fixups
open ProverAsm.Runtime (RunCfg)

@[expose] public section

/-- The environment of `st` in `over`'s body: the frame at `F`, the segment at `sa`, then `rs`,
`ro` read-only. -/
abbrev oenv (F sa : BitVec 64) (st : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (vars : Nat → BitVec 64 := fun _ ↦ 0) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine st ((F, 184) :: (sa, 272) :: rs) vars ret with roRegions := ro }

/-- The frame and the segment: data memory, not wrapping, apart, the run `E`'s. -/
structure Base (E : RunCfg) (F sa : BitVec 64) (d : DataMem) : Prop where
  frame : Mapped d F 184
  frameNw : NoWrap F 184
  seg : Mapped d sa 272
  segNw : NoWrap sa 272
  apart : Apart F 184 sa 272
  own : ∀ d q, InRange F 184 q ∨ InRange sa 272 q → E.Rd d q ∧ E.Wr d q

/-- A region apart from the frame and the segment, mapped, not wrapping, the run `E`'s to read. -/
def Off (E : RunCfg) (F sa : BitVec 64) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop :=
  Mapped d b n ∧ NoWrap b n ∧ Apart F 184 b n ∧ Apart sa 272 b n ∧ ∀ i < n, E.Rd d (b + BitVec.ofNat 64 i)

end

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem Base.kept {E : RunCfg} {F sa : BitVec 64} {d d' : DataMem} (h : Base E F sa d) (hk : Kept d d') :
    Base E F sa d' :=
  ⟨fun i hi ↦ hk _ (h.frame i hi), h.frameNw, fun i hi ↦ hk _ (h.seg i hi), h.segNw, h.apart, h.own⟩

omit [Kraken.Labels] in
theorem Off.kept {E : RunCfg} {F sa b : BitVec 64} {n : Nat} {d d' : DataMem} (h : Off E F sa d b n)
    (hk : Kept d d') (hrd : ∀ i < n, E.Rd d' (b + BitVec.ofNat 64 i)) : Off E F sa d' b n :=
  ⟨fun i hi ↦ hk _ (h.1 i hi), h.2.1, h.2.2.1, h.2.2.2.1, hrd⟩

omit [Kraken.Labels] in
/-- **The environment is well formed.** -/
theorem oenv_wf {E : RunCfg} {F sa : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (hb : Base E F sa st.dmem)
    (hrs : ∀ e ∈ rs, Off E F sa st.dmem e.1 e.2)
    (hro : rs.length ≤ 1 ∨ ∀ r, 2 ≤ r → r ≤ rs.length + 1 → r ∈ ro) :
    (oenv F sa st rs ro vars ret).WFRo := by
  have hget : ∀ r b n, (oenv F sa st rs ro vars ret).regions[r]? = some (b, n) →
      (r = 0 ∧ b = F ∧ n = 184) ∨ (r = 1 ∧ b = sa ∧ n = 272) ∨
        (2 ≤ r ∧ r ≤ rs.length + 1 ∧ (b, n) ∈ rs) := by
    intro r b n h
    simp only [Env.ofMachine] at h
    rcases r with _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
    · simp only [List.getElem?_cons_succ] at h
      exact .inr (.inr ⟨by omega, by have := (List.getElem?_eq_some_iff.mp h).1; omega,
        List.mem_of_getElem? h⟩)
  have hsym : ∀ {a x c y}, Apart a x c y → Apart c y a x := fun h ↦ by
    unfold Apart at h ⊢; omega
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' hw hne h h' ↦ ?_⟩
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, he⟩
    · exact hb.frameNw
    · exact hb.segNw
    · exact (hrs _ he).2.1
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, he⟩
    · exact hb.frame
    · exact hb.seg
    · exact (hrs _ he).1
  · rcases hget r b n h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, he⟩ <;>
      rcases hget r' b' n' h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h1', h2', he'⟩
    · exact absurd rfl hne
    · exact hb.apart
    · exact (hrs _ he').2.2.1
    · exact hsym hb.apart
    · exact absurd rfl hne
    · exact (hrs _ he').2.2.2.1
    · exact hsym (hrs _ he).2.2.1
    · exact hsym (hrs _ he).2.2.2.1
    · exfalso
      rcases hro with hl | hr
      · omega
      · exact hw (hr r h1 h2)

omit [Kraken.Labels] in
/-- **The environment is well formed**, the further regions pairwise apart. -/
theorem oenv_wfA {E : RunCfg} {F sa : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (hb : Base E F sa st.dmem)
    (hrs : ∀ e ∈ rs, Off E F sa st.dmem e.1 e.2)
    (hpw : rs.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) : (oenv F sa st rs ro vars ret).WFRo := by
  have hsym : ∀ {a x c y}, Apart a x c y → Apart c y a x := fun h ↦ by
    unfold Apart at h ⊢; omega
  have hall : (oenv F sa st rs ro vars ret).regions.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
    show ((F, 184) :: (sa, 272) :: rs).Pairwise _
    refine List.pairwise_cons.2 ⟨fun e he ↦ ?_, List.pairwise_cons.2 ⟨fun e he ↦ (hrs e he).2.2.2.1, hpw⟩⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact hb.apart
    · exact (hrs e he).2.2.1
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' _ hne h h' ↦ ?_⟩
  · have hm := List.mem_of_getElem? h
    simp only [Env.ofMachine, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm
    · exact hb.frameNw
    · exact hb.segNw
    · exact (hrs _ hm).2.1
  · have hm := List.mem_of_getElem? h
    simp only [Env.ofMachine, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm
    · exact hb.frame
    · exact hb.seg
    · exact (hrs _ hm).1
  · obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨hi', e'⟩ := List.getElem?_eq_some_iff.1 h'
    have hp := List.pairwise_iff_getElem.1 hall
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hp r r' hi hi' hlt
      rw [e, e'] at this
      exact this
    · have := hp r' r hi' hi hlt
      rw [e, e'] at this
      exact hsym this

omit [Kraken.Labels] in
/-- **The environment's regions are the run's**, the further ones `rs` as `RAcc` says. -/
theorem oenv_inA {E : RunCfg} {F sa : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (hb : Base E F sa st.dmem)
    (hrs : RAcc E st.dmem ro rs) : OIn E (oenv F sa st rs ro vars ret) := by
  have hin : ∀ {b : BitVec 64} {n i : Nat}, i < n → InRange b n (b + BitVec.ofNat 64 i) := fun {b n i} hi ↦ by
    show (b + BitVec.ofNat 64 i - b).toNat < n
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  intro r b n h i hi
  match r, h with
  | 0, h => cases h; exact (hb.own _ _ (.inl (hin hi))).imp_right fun h _ ↦ h
  | 1, h => cases h; exact (hb.own _ _ (.inr (hin hi))).imp_right fun h _ ↦ h
  | r + 2, h => exact hrs r b n h i hi

omit [Kraken.Labels] in
/-- **The environment's regions are the run's**, the further ones only read. -/
theorem oenv_in {E : RunCfg} {F sa : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (hb : Base E F sa st.dmem)
    (hrs : ∀ e ∈ rs, Off E F sa st.dmem e.1 e.2) (hro : ∀ r < rs.length, r + 2 ∈ ro) :
    OIn E (oenv F sa st rs ro vars ret) :=
  oenv_inA hb fun r _ _ h i hi ↦ ⟨(hrs _ (List.mem_of_getElem? h)).2.2.2.2 i hi,
    fun hn ↦ absurd (hro r (List.getElem?_eq_some_iff.1 h).1) hn⟩

/-- RSP at the frame's offset `8`. -/
theorem oenv_rsp {F sa : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (h : rspOf st = F + 8#64) :
    reg st .rsp = (Sym.ptr 0 8).eval (oenv F sa st rs ro vars ret) := by
  show rspOf st = F + BitVec.ofInt 64 8
  rw [h]; rfl

/-- RDI the segment. -/
theorem oenv_rdi {F sa : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (h : reg st .rdi = sa) :
    reg st .rdi = (Sym.ptr 1 0).eval (oenv F sa st rs ro vars ret) := by
  show reg st .rdi = sa + BitVec.ofInt 64 0
  rw [h, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Kraken.Labels] in
/-- The base of region `r + 2`. -/
theorem oenv_base {F sa : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) : (oenv F sa st rs ro vars ret).base (r + 2) = b := by
  simp [Env.base, Env.ofMachine, hr]

/-- A leaf's RSP: the frame's offset `8`. -/
theorem oleaf_rsp {F sa : BitVec 64} {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (oenv F sa st rs ro vars ret) S st') (h : S.reg .rsp = some (.ptr 0 8)) :
    rspOf st' = F + 8#64 := by
  rw [rspOf, hm.regs .rsp _ h]; rfl

/-- A leaf's RDI: the segment. -/
theorem oleaf_rdi {F sa : BitVec 64} {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (oenv F sa st rs ro vars ret) S st') (h : S.reg .rdi = some (.ptr 1 0)) :
    reg st' .rdi = sa := by
  show st'.regs.get64 .rdi = sa
  rw [hm.regs .rdi _ h]
  show sa + BitVec.ofInt 64 0 = sa
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
