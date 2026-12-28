module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.Setup

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the quotient's edges

- `Pre.edge`: a walk with one leaf at the next cut: memory changed only in the frame's writes, the
  ghosts' values `V` to `V'`;
- `Pre.inv_pre`: at the call of `F64::inv` (8727), its precondition, from the machine on its segment
  (`SegOn.call`) and the stack it needs;
- `Pre.call`: the call, then the cut `F`: RAX the inverse of RDI, memory changed besides in the
  callees' stack below the frame.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (NoH)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : IC}

namespace IC

/-! ## A walk to the next cut -/

/-- **A walk with one leaf, at the next cut**: the edge's check, its writes in `dirtyRs`, memory
`M` kept by the frame's writes, the ghosts' values `V` to `V'`. -/
theorem Pre.edge (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k) {A B : Cut2} {M : MachineData → Prop}
    {V V' : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k A (Q M V) g st) {cs : List (SBool × Bool)} {S : SState}
    (hw : run SegmentsSegment.code jt [B.i] A.i A.S = some [⟨cs, S, .at B.i⟩])
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 2 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true) (hArs : A.rs = rsF) (hBrs : B.rs = rsF)
    (hBb : B.bounds = bds) (hBal : B.aliases = []) (hlim : ∀ q ∈ lim, q ∈ dirtyRs)
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    (hM : ∀ d d', M d → SameOutside d.dmem d'.dmem r.WrF → M d')
    (hV : ∀ d, r.Gh g → Fixed r.m 8 g → V g → V' (gOf σ (A.envAt k g d))) (hAro : 1 ∈ A.ro := by decide) :
    r.Reach ρ k B (Q M V') st := by
  refine At2.walkE hR hp hA (cut_in hR hI hArs hAro hA.p.1 _) hw ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hg, -, hM0, hv⟩ := hA.p
  exact .done _ ⟨_, P.next hA hm hpc hok hcov hBrs hBb hBal hσ
    ⟨hM _ _ hM0 (mem_edge hg hArs hm hA.wf (writes_of hok) hlim), hV _ hg hA.fixed hv⟩⟩

omit [Host] in
/-- `MemF` across the frame's writes. -/
theorem memF_step {d d' : MachineData} (h : r.MemF d) (h' : SameOutside d.dmem d'.dmem r.WrF) :
    r.MemF d' := fun p hp ↦ (h' p hp).trans (h p hp)

omit [Host] in
/-- `MemO` across the frame's writes. -/
theorem memO_step {d d' : MachineData} (h : r.MemO d) (h' : SameOutside d.dmem d'.dmem r.WrF) :
    r.MemO d' := fun p hp ↦ (h' p fun h ↦ hp (.inl h)).trans (h p hp)

/-! ## `F64::inv` -/

/-- **`F64::inv`'s precondition** from a call on the segment's machine with `S` bytes of stack,
`F64::inv`'s within them. -/
theorem inv_pre {rt : Runtime} {S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs}
    {s : ProverAsm.Model.Segments.SegMem ProverAsm.Model.Hints.GPow} {pg : Nat → BitVec 64}
    {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr} {m1 : MachineData}
    (SC : SegCallPre rt S σ sa h s pg pgt ga n gh tb m1) (hS : Field.Inv.invStack ≤ S) :
    Field.Inv.InvPre m1 := by
  have hst := SC.rt.1
  have hn := hst.1
  have HC : HintsConsts σ m1 Field.Inv.invStack :=
    SC.consts.of_agree (fun _ _ ↦ rfl) hn (by omega) (by omega) (le_refl _)
  obtain ⟨hl, hfr, hfa⟩ := HC
  have hsp : Field.Inv.spillLabel ∈ lookupLabels := by simp [lookupLabels]
  obtain ⟨hb, hal, hca⟩ := hl _ hsp
  exact ⟨ProverX64V3Clmul.Runtime.StackOk.mono hst hS, SC.align, hfr.1, hfa.1, hfa.2.1.symm, hb, hal,
    hca.1, hca.2.1.symm⟩

/-- `F64::inv`'s stack below `R - 8` lies in `Ob`. -/
theorem Pre.inv_stack (P : r.Pre) {d : MachineData} (hr : rspOf d = r.c.R - 8#64) {p : BitVec 64}
    (h : InRange (rspOf d - BitVec.ofNat 64 Field.Inv.invStack) Field.Inv.invStack p) : r.Ob p := by
  obtain ⟨h1, h2, e8, -⟩ := P.nums
  have hS := P.stack
  have e : (rspOf d - BitVec.ofNat 64 Field.Inv.invStack).toNat =
      r.c.R.toNat - 8 - Field.Inv.invStack := by
    rw [hr, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
  rw [P.ob_iff]
  omega

omit [Host] in
/-- `gC` of the call keeps every ghost but RAX's `47`. -/
theorem gC_keep [Kraken.Labels] {env : Env} {d2 : MachineData} {j : Nat} (h : j ≠ 47) :
    gC [] [(.rax, 47)] [] env d2 j = env.vars j := by
  simp [gC, beq_false_of_ne (Ne.symm h), sv, Sym.eval]

omit [Host] in
/-- `gC` of the call: ghost `47` is RAX after. -/
theorem gC_rax [Kraken.Labels] {env : Env} {d2 : MachineData} :
    gC [] [(.rax, 47)] [] env d2 47 = d2.regs.get64 .rax := by
  simp [gC]

/-- **The call of `F64::inv`**: from `A2` with memory `MemF`, the cut `F` with memory `MemO`, RAX
`F64::inv` of the leaf's RDI (`nRed`), the ghosts' values `V` kept. -/
theorem Pre.call (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hInv : InvE ρ)
    {V V' : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k A2 (Q r.MemF V) g st)
    (hV : ∀ d (g' : Nat → BitVec 64), r.Gh g → V g → (∀ j, j ≠ 47 → g' j = g j) →
      g' 47 = inv64 (nRed.eval (A2.envAt k g d)) → V' g') :
    r.Reach ρ k F (Q r.MemO V') st := by
  refine At2.walkE hR hp hA (cut_in hR hI rfl (by decide) hA.p.1 _) wA2 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hok, hcov, hrdi, hrsp⟩ := ok_call
  obtain ⟨hg, hdf, hM, hv⟩ := hA.p
  obtain ⟨b0, b1⟩ := base_f (k := k) (B := A2) rfl (g := g) (d := st.data)
  obtain ⟨hR, -, e8, -⟩ := P.nums
  have hr1 : rspOf st1.data = r.c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A2.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [b0, hg.base, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  -- The walk to the call: the return slot, in the frame.
  have hw1 : SameOutside st.data.dmem st1.data.dmem r.WrF :=
    mem_edge hg rfl hm hA.wf (by simp only [callOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2)
      (by intro q hq; simp only [limR, List.mem_singleton] at hq; subst hq; simp [dirtyRs])
  have hM1 : r.MemF st1.data := memF_step hM hw1
  have hk1 : Kept r.m.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have SC : SegCallPre r.c.rt r.c.S r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      st1.data :=
    SegOn.call P.on P.fr P.pre.rsp P.pre.align hr1 hdf1 hk1 fun p hp ↦
      hM1 p fun hw ↦ hp (P.wrF_frame hw).1
  refine (At2.callR hA (Rc := r.Ob) hm hpc hInv ⟨inv_pre SC P.stack, hI.invIn hr1 SC.rt.1 P.stack⟩ rfl hok fun st2 hq ↦ ?_).monoR
    fun st2 h ↦ ⟨_, h⟩
  obtain ⟨hrax, hsame, hsv, hdf2⟩ := hq
  have hsame' : SameOutside st1.data.dmem st2.data.dmem r.Ob := fun p hp ↦
    hsame p fun h ↦ hp (P.inv_stack hr1 h)
  obtain ⟨c0, c1⟩ := base_f (k := k) (B := F) rfl
    (g := gC [] [(.rax, 47)] [] (A2.envAt k g st.data) st2.data) (d := st2.data)
  have hne : ∀ j ∈ ghKeys, j ≠ 47 := by decide
  have hk : ∀ j ∈ ghKeys, gC [] [(.rax, 47)] [] (A2.envAt k g st.data) st2.data j = g j :=
    fun j hj ↦ gC_keep (hne j hj)
  have hc : f3 (gC [] [(.rax, 47)] [] (A2.envAt k g st.data) st2.data) 40 41 42 = r.cF := by
    rw [← hg.c]
    simp only [f3]
    rw [hk 40 (by decide), hk 41 (by decide), hk 42 (by decide)]
  have hg' : r.Gh (gC [] [(.rax, 47)] [] (A2.envAt k g st.data) st2.data) :=
    ⟨(hk 17 (by decide)).trans hg.base, (hk 62 (by decide)).trans hg.lk,
      (hk 13 (by decide)).trans hg.k0, (hk 23 (by decide)).trans hg.k1,
      (hk 14 (by decide)).trans hg.k2, hc, (hk 43 (by decide)).trans hg.code⟩
  have hbd := P.bounds_ok (c0.trans hg'.base) (c1.trans hg'.lk)
  refine ⟨⟨fun a ha ↦ hsame' a fun h ↦ ha (.inr (.inl h)), fun a h ↦ .inl h,
      fun r' b n hb i hi ↦ P.outer (B := A2) rfl hg hb i hi, hsv.2, hsv.1⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (B := F) (by decide),
    fun q hq ↦ absurd hq List.not_mem_nil, hbd,
    fun a ha ↦ .inl (covered_all (gC_gok [] [(.rax, 47)] [] _ _) hcov (ha.elim id False.elim)),
    hg', hdf2.trans hdf1, fun p hp ↦ (hsame' p fun h ↦ hp (.inr h)).trans (hM1 p fun h ↦ hp (.inl h)),
    hV st.data _ hg hv (fun j hj ↦ gC_keep hj) ?_⟩
  rw [gC_rax]
  exact hrax.trans (congrArg inv64 (hm.regs .rdi _ hrdi))

end IC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv
