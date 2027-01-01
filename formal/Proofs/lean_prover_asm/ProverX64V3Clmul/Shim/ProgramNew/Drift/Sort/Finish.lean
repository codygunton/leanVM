module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Depth
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `drift::sort`'s ends

`ret_post`: a leaf at the return, the slice a permutation of `xs`: `SortBcPost` (`DoneD`).
`tail_post`: a leaf at the final `quicksort`, a tail call with RSP and the callee-saved registers the
entry's, on the whole slice: by `quicksort`'s contract, its return is `drift::sort`'s, `DoneD`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart)

set_option Elab.async false

@[expose] public section

/-- **Where a run of `drift::sort` ends**: its return, `SortBcPost`. -/
def DoneD [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Ent) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ SortBcPost rt S σ xs m0 st.data

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- A byte of the frame is of the entry's scratch stack. -/
theorem frame_scratch (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {a : BitVec 64} (ha : Kit.FrameByte F m0 a) :
    scratch m0 S a := by
  obtain ⟨hS0, -⟩ := hb.stack
  have h1 := ha.1
  have h2 := ha.2
  unfold scratch
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
  omega

/-- **What a leaf from a cut may have changed since the entry**, as `RtPost` names it. -/
theorem out_cases (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) A P g st)
    (hcA : FrameCut A) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) [(0, 0, F)] a ∨ Hv m0 g a ∨ Out σ S m0 a ∨ (m0.dmem.get? a).isNone) :
    σ.own a ∨ scratch m0 S a ∨ SlScr m0 xs.length a ∨ (m0.dmem.get? a).isNone := by
  obtain ⟨hS0, -⟩ := hb.stack
  have hvs : ∀ {a}, Kit.VS m0 a → SlScr m0 xs.length a := fun h => by rwa [Kit.VS, hb.2.2.1] at h
  rcases h with h | h | h | h
  · exact .inr (.inl (frame_scratch hb hS (Kit.dirty_frame hA hcA h)))
  · exact .inr (.inr (.inl (hvs h)))
  · rcases h with h | h | h
    · exact .inl h
    · refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h ⊢
      omega
    · exact .inr (.inr (.inl (hvs h)))
  · exact .inr (.inr (.inr h))

omit [Host] in
/-- The dirty range of a frame cut is the frame's. -/
theorem dirty_inLim {A : Cut2} (hcA : FrameCut A) {env : Env} {a : BitVec 64}
    (h : InLim env A.dirty a) : InLim env [(0, 0, F)] a := by
  obtain ⟨q, hq, rest⟩ := h
  obtain rfl := hcA.2 q hq
  exact ⟨_, List.mem_singleton_self _, rest⟩

/-- **The return**: `SortBcPost`, the slice a permutation of `xs`. -/
theorem ret_post (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A)
    (hm : Match (A.envAt k g st.data) Sy s.data)
    (hpc : s.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hok : exitOk F A.toCut Sy (.var 16) [(0, 0, F)] = true) {ys : List Ent}
    (hv : ElemsAt EntAt 32 s.data.dmem (reg m0 .rdi) ys) (hperm : ys.Perm xs) : DoneD rt S σ xs m0 s := by
  obtain ⟨hdf, hinv, hhole, -, -, -⟩ := hA.p
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  have hw : writesWithin Sy [(0, 0, F)] = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hso := hm.sameOutside_within hA.wf hw
  refine ⟨e1, e2, ys, ?_, hv, hperm, (ProverAsm.Bus.X64.Coarsen.df_leaf hm).trans hdf,
    hhole.trans (HoleKept.of_sameOutside hso fun a ha =>
      hA.kept _ ((Kit.dirty_frame hA hcA ha).ok hb hS).2.1), hA.kept.trans (hm.kept_ro hA.wf)⟩
  refine LibcWitness.rtPost_frame hb.1 e3 (hA.kept.trans (hm.kept_ro hA.wf))
    (rt.inv_frame σ _ _ hinv fun a ha => hso a fun h => ((Kit.dirty_frame hA hcA h).ok hb hS).2.2.1 ha)
    (e4.mono fun a h => out_cases hb hS hA hcA ?_) fun l hl i hi h => ?_
  · rcases h with h | h
    · obtain ⟨q, hq, rest⟩ := h
      rcases List.mem_append.mp hq with hq | hq
      · exact .inl (dirty_inLim hcA ⟨q, hq, rest⟩)
      · exact .inl ⟨q, hq, rest⟩
    · exact .inr h
  · obtain ⟨hR, -⟩ := hb.regions
    exact h.elim (fun h => (hR _ (List.mem_cons_self ..)).2.2 l hl i hi h)
      fun h => (hR _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2 l hl i hi h


/-- The return address's 8 bytes are of the entry's scratch stack. -/
theorem ret_scratchRet (hb : Base rt S σ xs [] m0) {i : Nat} (hi : i < 8) :
    scratchRet m0 S (rspOf m0 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  unfold scratchRet
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The final `quicksort`, a tail call** on the whole slice, a permutation `W` of `xs` that fits the
scratch: RSP and the callee-saved registers the entry's, the frame written. Its return is
`drift::sort`'s. -/
theorem tail_post (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {L : Nat} (hqs : QsSpec rt S L) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A) (hbn : A.born = [])
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Kraken.Labels.label! qsLabel)
    (hrsp : Sy.reg .rsp = some (.ptr 0 784))
    (hcs : [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => Sy.reg q == some (.var q.idx)) = true)
    (hw : writesWithin Sy [(0, 0, F)] = true) {W : List Ent}
    (hv : ElemsAt EntAt 32 s.data.dmem (reg m0 .rdi) W) (hperm : W.Perm xs)
    (hrdi : reg s.data .rdi = reg m0 .rdi) (hrsi : reg s.data .rsi = reg m0 .rsi)
    (hrdx : reg s.data .rdx = reg m0 .rdx) (hrcx : reg s.data .rcx = reg m0 .rcx)
    (hr8 : (reg s.data .r8).toNat % 2 ^ 32 ≤ L) (hr9 : reg s.data .r9 = 0)
    (h14 : xs.length ≤ 2 ^ 14) (hk : xs.length ≤ (reg m0 .rcx).toNat) :
    Eventually (step1 Host.exe) (DoneD rt S σ xs m0) s := by
  obtain ⟨hdf, hinv, hhole, -, -, -⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := hb.stack
  have hww : writesWithin Sy (writable A) = true := by
    rw [show writable A = [(0, 0, F)] by simp [writable, hbn]]; exact hw
  have hk01 : Kept m0.dmem s.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hso := hm.sameOutside_within hA.wf hw
  have hrsp1 : rspOf s.data = rspOf m0 := by
    rw [show rspOf s.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 784 = _
    rw [Kit.base_of (B := A) (j := 17) (n := F + 8) hcA.1, ← hA.fixed.base]
    rfl
  have hbv : Kit.BornVS m0 A g := fun r hr => by rw [hbn] at hr; cases hr
  have hkeep := Kit.keeps_leaf hb hS hA hcA hbv hm hww
  have hinv1 := Kit.inv_leaf hb hS hA hcA hbv hm hww hinv
  have hd0 : rspOf s.data = rspOf m0 - BitVec.ofNat 64 0 := by rw [hrsp1]; simp
  have hn := hb.2.2.1
  have hlen := hperm.length_eq
  -- the bytes the leaf and the walks since the entry may have changed
  have hfr : ∀ p, ¬(σ.own p ∨ scratch m0 S p ∨ SlScr m0 xs.length p ∨ (m0.dmem.get? p).isNone) →
      s.data.dmem.get? p = m0.dmem.get? p := fun p hp =>
    (hso p fun h => hp (out_cases hb hS hA hcA (.inl h))).trans (hA.frame p fun h => hp (out_cases hb hS hA hcA
      (by
        rcases h with h | h | h | h
        · exact .inl (dirty_inLim hcA h)
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h)))))
  -- the return address
  have hret : retOf s.data = retOf m0 := by
    rw [retOf_eq_word, retOf_eq_word, hrsp1]
    unfold word
    rw [loadInt_congr (d := m0.dmem) fun i hi => ?_]
    have hsr := ret_scratchRet hb hi
    refine (hso _ fun h => ?_).trans (hA.frame _ fun h => ?_)
    · have := (Kit.dirty_frame hA hcA h).2
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega
    · have hvs : ¬Kit.VS m0 (rspOf m0 + BitVec.ofNat 64 i) := fun h => (Kit.VS.ok (F := F) hb h).2.1 hsr
      rcases h with h | h | h | h
      · have := (Kit.dirty_frame hA hcA (dirty_inLim hcA h)).2
        rw [toNat_add_ofNat _ _ (by omega)] at this
        omega
      · exact hvs h
      · rcases h with h | h | h
        · exact hb.1.2.2.2.1 _ hsr h
        · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
            ProverAsm.Commit.X64.toNat_sub_ofNat hS0, toNat_add_ofNat _ _ (by omega)] at h
          omega
        · exact hvs h
      · have hmap := hb.1.1.2.2 (S + i) (by omega)
        rw [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) = rspOf m0 + BitVec.ofNat 64 i by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
            ProverAsm.Commit.X64.toNat_sub_ofNat hS0, toNat_add_ofNat _ _ (by omega)]
          omega] at hmap
        rw [Option.isNone_iff_eq_none.mp h] at hmap
        cases hmap
  -- `quicksort`'s precondition
  have hscr : Kit.InVS m0 xs (reg m0 .rdx, 32 * (reg m0 .rcx).toNat) := .inr ⟨le_rfl, le_rfl⟩
  have hsl : Kit.InVS m0 xs (reg m0 .rdi, 32 * xs.length) := .inl ⟨le_rfl, le_rfl⟩
  have hPre : QsPre rt S σ L W s.data := by
    refine ⟨Kit.callee_rtPre (F := 0) hb (by omega) hd0 hk01 hkeep hinv1,
      (by call_rule (ProverAsm.Bus.X64.Coarsen.df_leaf hm).trans hdf), by rw [hrdi]; exact hv, by rw [hrsi, hn, hlen],
      by rw [hlen]; exact h14, by rw [hrdx, hrcx]; exact fun i hi => hk01 _ (hb.2.2.2.1 i hi),
      by rw [hrcx, hlen]; exact hk, hr8, .inl ⟨hr9, ?_⟩, by rw [hrdi, hlen]; exact hb.v_end⟩
    rw [hrdi, hrdx, hrcx, hlen]
    exact Kit.callee_regions (F := 0) hb hd0 (by omega)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact (Kit.InVS.ok hb hsl).1
        · exact (Kit.InVS.ok hb hscr).1)
      (List.pairwise_pair.mpr (List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..)))
  -- the callee-saved registers
  have hcs' : ∀ q, calleeSaved q = true → s.data.regs.get64 q = m0.regs.get64 q := fun q hq => by
    have := List.all_eq_true.mp hcs q (calleeSaved_mem hq)
    rw [beq_iff_eq] at this
    rw [hm.regs q _ this]
    exact hA.fixed.regs q
  obtain ⟨d, pc⟩ := s
  simp only at hpc
  subst hpc
  refine (hqs σ W d hPre).mono fun st2 ⟨e1, e2, ys, hpost, hys, hperm', hdf', hhole', hk'⟩ => ?_
  obtain ⟨hsv, hinv', hla', hso', -, hgot'⟩ := hpost
  refine ⟨e1.trans hret, e2.trans (by rw [hrsp1]), ys, ⟨⟨fun r hr => (hsv.1 r hr).trans (hcs' r hr),
    fun p _ hp => hk' p (hk01 p hp)⟩, hinv', hla', fun p hp => (hso' p fun h => hp ?_).trans (hfr p hp), fun _ h => .inl h,
    hgot'⟩, by rw [← hrdi]; exact hys, hperm'.trans hperm, hdf',
    (hhole.trans (HoleKept.of_sameOutside hso fun a ha =>
      hA.kept _ ((Kit.dirty_frame hA hcA ha).ok hb hS).2.1)).trans hhole', hk01.trans hk'⟩
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (by unfold scratch at h ⊢; rwa [hrsp1] at h))
  · exact .inr (.inr (.inl (by unfold SlScr at h ⊢; rwa [hrdi, hrdx, hrcx, hlen] at h)))
  · refine .inr (.inr (.inr ?_))
    cases h' : m0.dmem.get? p with
    | none => rfl
    | some _ =>
      have := hk01 p (by rw [h']; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
