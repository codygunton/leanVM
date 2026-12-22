module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldInv
public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldExec
public import ProverX64V3Clmul.Field.Powers
public meta import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldExec

/-!
# `slot_sumcheck`'s `fold`: the cuts' regions, the entry, `next`'s calls

- `regions_base`: a cut's regions, the frame, `out`, `malloc`'s GOT slot, then its own.
- `inLim_frame`: a walk's writes in the frame are on the entry's stack.
- `at_entry`: the caller's state at `fold`'s address is at `entryC`.
- `nextEff`: a call of `next` from the frame, as a callee's effect at a cut (`CallEff`).
- `Run.next`: the run across `next`.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldPre Area item pairAt FmAt NextPre NextPost nextTable)

set_option Elab.async false

@[expose] public section

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 400 labs

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T cp : BitVec 64}
  {tab : List E} {c : E} {m0 : MachineData}

omit [Kraken.Labels] in
/-- `a + o + o' = a + (o + o')`. -/
theorem add_add (a : BitVec 64) (o o' : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 o' = a + BitVec.ofNat 64 (o + o') := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- **A cut's regions**: the frame, `out`, `malloc`'s GOT slot, then its own. -/
theorem regions_base {A : Cut} {l : List (Nat × Nat)} (hrs : A.rs = baseRs ++ l)
    {g : Nat → BitVec 64} (hfix : Fixed m0 400 g) (hl : g 18 = gotAddr "malloc") :
    A.regions g = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] ++
      l.map fun q ↦ (g q.1, q.2) := by
  simp only [Cut.regions, hrs, baseRs, List.map_cons, List.cons_append, List.nil_append]
  rw [hfix.base_eq, show (5 : Nat) = Reg64.rdi.idx from rfl, hfix.regs .rdi, hl]

/-- **A walk's writes in the frame**, as numbers. -/
theorem inLim_frame (hn : Nums S m0 T cp tab) {env : Env} {l : List (BitVec 64 × Nat)}
    (hr : env.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] ++ l)
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0) {p : BitVec 64}
    (h : InLim env lim p) : ∃ q ∈ lim, (rspOf m0).toNat - 400 + q.2.1 ≤ p.toNat ∧
      p.toNat < (rspOf m0).toNat - 400 + q.2.2 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [hr, hl q hq] at hb
  simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  rw [fb_toNat hn] at h1 h2
  exact ⟨q, hq, h1, h2⟩

/-- A byte of the frame's first `400` is on the entry's stack, below its RSP. -/
theorem frame_scratch (hn : Nums S m0 T cp tab) {p : BitVec 64}
    (h1 : (rspOf m0).toNat - 400 ≤ p.toNat) (h2 : p.toNat < (rspOf m0).toNat) :
    scratch m0 (S + 400) p := by
  have := hn.r0
  rw [scratch_iff this]
  omega

/-- A walk's writes in the frame's first `400` bytes are on the entry's stack. -/
theorem inLim0_scratch (hn : Nums S m0 T cp tab) {env : Env} {l : List (BitVec 64 × Nat)}
    (hr : env.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] ++ l)
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 400) {p : BitVec 64}
    (h : InLim env lim p) : scratch m0 (S + 400) p := by
  obtain ⟨q, hq, h1, h2⟩ := inLim_frame hn hr (fun q hq ↦ (hl q hq).1) h
  have := (hl q hq).2
  have := hn.r0
  exact frame_scratch hn (by omega) (by omega)

/-- `InRange` in the frame, as numbers. -/
theorem inRange_fb (hn : Nums S m0 T cp tab) {o n : Nat} (ho' : o < 408) (ho : o + n ≤ 408)
    {p : BitVec 64} :
    InRange (Fb m0 + BitVec.ofNat 64 o) n p ↔
      (rspOf m0).toNat - 400 + o ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 400 + o + n := by
  have := hn.top; have := hn.r0
  rw [inRange_num (fb_add hn (by omega)) (by omega)]

/-- The stack's bottom, the entry's RSP less `S + 400`, as a number. -/
theorem bot_eq (hn : Nums S m0 T cp tab) :
    (rspOf m0 - BitVec.ofNat 64 (S + 400)).toNat + (S + 400) = (rspOf m0).toNat := by
  have := hn.r0
  rw [toNat_sub_of_le this]
  omega

/-- The frame's base as a number. -/
theorem fb_eq (hn : Nums S m0 T cp tab) : (Fb m0).toNat + 400 = (rspOf m0).toNat := by
  have := hn.r0
  rw [fb_toNat hn]
  omega

/-- The entry's stack and return address, as numbers. -/
theorem scratchRet_num (hn : Nums S m0 T cp tab) {p : BitVec 64} :
    scratchRet m0 (S + 400) p ↔ (rspOf m0 - BitVec.ofNat 64 (S + 400)).toNat ≤ p.toNat ∧
      p.toNat < (rspOf m0 - BitVec.ofNat 64 (S + 400)).toNat + (S + 408) := by
  have h1 := bot_eq hn
  have h2 := hn.top
  unfold scratchRet
  rw [inRange_num rfl (by omega)]

/-- The stack below the entry's RSP, as numbers. -/
theorem scratch_num (hn : Nums S m0 T cp tab) {p : BitVec 64} :
    scratch m0 (S + 400) p ↔ (rspOf m0 - BitVec.ofNat 64 (S + 400)).toNat ≤ p.toNat ∧
      p.toNat < (rspOf m0 - BitVec.ofNat 64 (S + 400)).toNat + (S + 400) := by
  have h1 := bot_eq hn
  have h2 := hn.top
  unfold scratch
  rw [inRange_num rfl (by omega)]

/-- The callees' stack, as numbers. -/
theorem callee_num (hn : Nums S m0 T cp tab) {p : BitVec 64} :
    InRange (rspOf m0 - BitVec.ofNat 64 (S + 400)) S p ↔
      (rspOf m0 - BitVec.ofNat 64 (S + 400)).toNat ≤ p.toNat ∧
      p.toNat < (rspOf m0 - BitVec.ofNat 64 (S + 400)).toNat + S := by
  have h1 := bot_eq hn
  have h2 := hn.top
  rw [inRange_num rfl (by omega)]

/-- **A range off the entry's stack is apart from the frame.** -/
theorem apart_fb_of (hn : Nums S m0 T cp tab) {b : BitVec 64} {n : Nat} (hn0 : 0 < n)
    (h : ∀ i < n, ¬ scratchRet m0 (S + 400) (b + BitVec.ofNat 64 i)) : Apart (Fb m0) 408 b n := by
  have h1 := bot_eq hn
  have h2 := fb_eq hn
  have htop := hn.top
  refine ProverX64V3Clmul.Field.Powers.apart_of_notIn (by decide) hn0
    (by unfold NoWrap; omega) fun i hi hin ↦ h i hi ?_
  generalize b + BitVec.ofNat 64 i = q at hin ⊢
  rw [inRange_num rfl (by omega)] at hin
  rw [scratchRet_num hn]
  omega

/-- The callees' stack is in the entry's. -/
theorem scratchRet_of_callee (hn : Nums S m0 T cp tab) {q : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 (S + 400)) S q) : scratchRet m0 (S + 400) q := by
  rw [callee_num hn] at h
  rw [scratchRet_num hn]
  omega

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T cp : BitVec 64}
  {tab : List E} {c : E} {m0 : MachineData}

/-- **The entry**: the caller's state at `fold`'s address is at the entry cut. -/
theorem at_entry {k : Nat} (hpre : FoldPre rt S σ T cp tab c m0) :
    At2 k m0 400 (Out S σ m0) (HB σ m0) entryC PE (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hn := hpre.nums
  have hlab : g0 m0 18 = gotAddr "malloc" := by
    show entryG _ _ _ _ = _; unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl
  have hfix : g0 m0 17 = Fb m0 := (entryG_low (labs := labs) (j := 17) (by decide)).trans rfl
  have hdi : g0 m0 Reg64.rdi.idx = reg m0 .rdi :=
    (entryG_low (labs := labs) (j := Reg64.rdi.idx) (by decide)).trans (fixedG_reg m0 400 .rdi)
  have hreg : (entryC.envAt k (g0 m0) m0).regions =
      [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] := by
    show (entryC.toCut.regions (g0 m0)) = _
    simp only [Cut.regions, entryC, Cut2.entry, Cut.entry, labs, gotLabs, List.map,
      List.mapIdx_cons, List.mapIdx_nil, List.cons_append, List.nil_append, List.map_cons]
    rw [hfix, hdi, show g0 m0 18 = _ from hlab]
  have hT := hn.r0
  have htop := hn.top
  have hfb := fb_toNat hn
  have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := hpre.rt.2.2.2.2.1
  have hgw := (hgs.1 "malloc" hm).2.1
  have hgo : ∀ i < 8, ¬ scratchRet m0 (S + 400) (gotAddr "malloc" + BitVec.ofNat 64 i) :=
    hpre.rt.2.2.2.2.2 "malloc" hm
  have hfnw : NoWrap (Fb m0) 408 := by unfold NoWrap; omega
  have hfg : Apart (Fb m0) 408 (gotAddr "malloc") 8 := apart_fb_of hn (by decide) hgo
  have hog : Apart (reg m0 .rdi) 24 (gotAddr "malloc") 8 :=
    ProverX64V3Clmul.Field.Powers.apart_of_notIn (by decide) (by decide) hpre.out.2.1
      (hpre.out.2.2.2.1 "malloc" hm)
  have hof := hn.o
  refine At2.entry2 (fsz := 400) (rest := [(Reg64.rdi.idx, 24)]) (labs := labs) (lw := labWords)
    (ret := 21) (ro := [2]) (P := PE) (m0 := m0) (k := k) (Env.wf_of_ro ?_ fun r r' b b' n n' hro hne h h' ↦ ?_) (fun w hw i hi ↦ ?_)
    (fun r b n hb i hi ↦ ?_) ⟨hlab, hpre.df⟩
  · show AllOf _ (entryC.envAt k (g0 m0) m0).regions
    rw [hreg]
    refine ⟨⟨fun i hi ↦ ?_, hfnw⟩, ⟨hpre.out.1, hpre.out.2.1⟩,
      ⟨fun i hi ↦ (hgs.1 "malloc" hm).1.1 i hi, hgw⟩, trivial⟩
    exact stack_mapped hpre (d := m0) (fun _ h ↦ h) (a := Fb m0) (by rw [hfb]; omega)
      (by rw [hfb]; omega) i hi
  · change (entryC.envAt k (g0 m0) m0).regions[r]? = some (b, n) at h
    change (entryC.envAt k (g0 m0) m0).regions[r']? = some (b', n') at h'
    rw [hreg] at h h'
    have hro' : r ∉ [2] := hro
    have hr : r < 2 := by
      have : r < 3 := by
        by_contra hc
        rw [List.getElem?_eq_none (by simp; omega)] at h
        cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'
      omega
    have hr' : r' < 3 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at h'
      cases h'
    have hbo := bot_eq hn
    have hfe := fb_eq hn
    have hos := hpre.out.2.2.1
    unfold Apart at hfg hog hos ⊢
    clear hof hfb hT hgo hgs hreg hlab hfix hdi
    interval_cases r <;> interval_cases r' <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h h' <;>
      obtain ⟨rfl, rfl⟩ := h <;> obtain ⟨rfl, rfl⟩ := h' <;>
      first | exact absurd rfl hne | (rcases hos with hos | hos <;> rcases hfg with hfg | hfg <;>
        rcases hog with hog | hog <;> omega)
  · simp only [labWords, gotWords, List.mapIdx_cons, List.mapIdx_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    show m0.dmem.get? ((entryC.envAt k (g0 m0) m0).base 2 + BitVec.ofNat 64 (0 + i)) =
      some (Sym.byteOf (Kraken.Labels.label! "malloc").toBitVec i)
    rw [show (entryC.envAt k (g0 m0) m0).base 2 = gotAddr "malloc" by simp [Env.base, hreg],
      Nat.zero_add, ProverX64V3Clmul.Field.Powers.get?_of_wordAt (hgs.1 "malloc" hm).1 hi,
      Sym.byteOf, Nat.pow_mul]
  · change (entryC.toCut.regions (g0 m0))[r]? = some (b, n) at hb
    rw [show entryC.toCut.regions (g0 m0) = (entryC.envAt k (g0 m0) m0).regions from rfl, hreg] at hb
    have hr : r < 3 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at hb
      cases hb
    have hS := hpre.hS
    interval_cases r <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · have hfi : (Fb m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 400 + i := fb_add hn hi
      rintro (h' | h')
      · exact hpre.rt.2.2.2.1 _ (by rw [scratchRet_iff hT htop, hfi]; omega) h'
      · rw [inRange_num (toNat_sub_of_le hT) (by omega), hfi] at h'
        omega
    · rintro (h' | h')
      · exact hpre.out.2.2.2.2 i hi h'
      · have hoi : (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i :=
          toNat_add_of_lt (by omega)
        rw [inRange_num (toNat_sub_of_le hT) (by omega), hoi] at h'
        omega
    · rintro (h' | h')
      · exact (hgs.1 "malloc" hm).2.2 i hi h'
      · exact hgo i hi (scratchRet_of_callee hn h')

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold
