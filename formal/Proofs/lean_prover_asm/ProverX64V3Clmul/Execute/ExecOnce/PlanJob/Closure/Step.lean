module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Base

/-!
# `Plan::new::{closure#0}` (x86-64): the edge rule

`At2.stepC`: a leaf at a cut `B` past the entry, from a cut `A` past the entry, under ghosts `σ`
from 22 on: `At2.next` with the base ghosts kept, the alignment fact, the windows fresh
(`fresh_tail`) and the writes covered (the frame's by `B`'s dirty range, a window's by the heap
part: a block's or a slot's).

- `BaseG.of`: the base ghosts at a cut;
- `align_ok`: the cuts' alignment fact;
- `RtNow.leafC`: the runtime after a leaf whose writes are in the frame, windows of the current
  blocks and the slots.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit (RtNow Heapish Clean Within)

public section

theorem edgeOk2_within {σ : List (Nat × Sym)} {A0 B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A0 B p S lim = true) :
    writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

theorem callOk2_within {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A0 B : Cut2} {p : Nat} {S : SState}
    {lim clim cp : List (Nat × Nat × Nat)} (h : callOk2 σ res resM A0 B p S lim clim cp = true) :
    writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

section
variable [Kraken.Labels] {c : CC}

/-- **The cuts' alignment fact**: the second iterator's first 16 bytes aligned. -/
theorem align_ok (he : c.Entry) {env : Env} {n : Nat} (h0 : env.regions[0]? = some (c.base, n)) :
    ∀ q ∈ baseBounds, (q.1.eval env).toNat < q.2 := by
  obtain ⟨h1, h2', -, h4⟩ := (CC.kit he).rsp_toNat
  have hr0 : c.S + 320 ≤ (rspOf c.m0).toNat := h1
  have hr1 : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := h2'
  have h4' : c.base.toNat = (rspOf c.m0).toNat - 320 := h4
  have hal : (rspOf c.m0).toNat % 16 = 8 := (CC.pre he).align
  intro q hq
  simp only [baseBounds, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [Env.base_eq h0, BitVec.ofInt_natCast, toNat_add_ofNat c.base _ (by rw [h4']; omega), h4',
    show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.reducePow]; omega

/-- A base region is clean, not empty. -/
theorem baseList_clean (he : c.Entry) {q : BitVec 64 × Nat} (hq : q ∈ baseList c) :
    Clean c.call q.1 q.2 ∧ 0 < q.2 := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
  exact base_clean he r (by simpa [baseList] using hr) _ _ (List.getElem?_eq_getElem hr)

end

theorem labels_base {B : Cut2} (hlab : B.labels = baseLabels) : B.S.labels = baseLabels := by
  simp only [Cut2.S, init, hlab]

section
variable [Host] {k : Nat} {c : CC}

/-- **The base regions' ghosts** at a cut past the entry. -/
theorem BaseG.of (he : c.Entry) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hlab : B.labels = baseLabels) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Kit.Out c.call) H B P g st) : BaseG c g := by
  have hr : ∀ r, r < 6 → (B.envAt k g st.data).regions[r]? =
      ([(g 17, frameSize + 8), (g Reg64.rdi.idx, 8), (g 18, 32), (g 19, 8), (g 20, 8),
        (g 21, 8)] : List _)[r]? := fun r hr => by
    show (B.regions g)[r]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)]
    rcases r with _ | _ | _ | _ | _ | _ | r <;> rfl
  refine ⟨hA.fixed.base_eq, (hA.fixed.regs .rdi).trans (CC.pre he).rdi, ?_, ?_, ?_, ?_⟩
  · have := hA.m.labels SegRun.Args.emptyTableLabel 2 (by rw [labels_base hlab]; rfl)
    rwa [Env.base_eq (hr 2 (by decide))] at this
  · have := hA.m.labels (gotLabel "malloc") 3 (by rw [labels_base hlab]; rfl)
    rwa [Env.base_eq (hr 3 (by decide))] at this
  · have := hA.m.labels (gotLabel "realloc") 4 (by rw [labels_base hlab]; rfl)
    rwa [Env.base_eq (hr 4 (by decide))] at this
  · have := hA.m.labels (gotLabel "free") 5 (by rw [labels_base hlab]; rfl)
    rwa [Env.base_eq (hr 5 (by decide))] at this

/-- **The runtime after a leaf** whose writes are in the frame, windows of the current blocks and
clean windows apart from the GOT slots (the slots). -/
theorem RtNow.leafC (he : c.Entry) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Kit.Out c.call) H B P g st) (hbg : BaseG c g) {σ' : RtState}
    {bl : List Region} (hrt : RtNow c.call σ' bl st.data) {S : SState} {d' : MachineData}
    (hm : Match (B.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)}
    (hW : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, q = (0, 0, frameSize) ∨ ∀ b n, (B.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ((∃ p ∈ bl, Within b n p) ∨ (Clean c.call b n ∧ GotApart b n))) :
    RtNow c.call σ' bl d' := by
  refine Kit.RtNow.keepW hrt (hm.sameOutside_within hA.wf hW) (hm.kept_ro hA.wf)
    fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  rcases hl q hq with rfl | h
  · have h0 : (B.envAt k g st.data).regions[0]? = some (c.base, frameSize + 8) := by
      show (B.regions g)[0]? = _
      rw [cut_regions hrs hbg]; rfl
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.base) (a := a) (n := frameSize + 8)
      (by dsimp only at h1; omega) (by dsimp only at h2; omega)
    exact (CC.kit he).safe_frame hrt.own hi
  · obtain ⟨hle, hw⟩ := h b sz hb
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hw with ⟨p, hp, hw⟩ | ⟨hcl, hg⟩
    · exact (Kit.RtNow.within hrt hp hw i hi).2.1
    · exact Kit.Entry.safe_clean_got hrt.own hcl hg hi

/-- **A leaf at a cut past the entry**: `At2.next` with the base ghosts, the alignment fact, the
windows fresh and the writes covered (the frame's by `B`'s dirty range, the windows' by the heap
part). -/
theorem At2.stepC (he : c.Entry) {A B : Cut2} {mB : List (Nat × Nat)}
    (hrsB : B.rs = baseRs ++ mB) (hroB : ∀ r < 6, r ∈ B.ro ↔ r ∈ baseRo)
    (hbdB : B.bounds = baseBounds) {j j' : Nat} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Kit.Out c.call) (heap c j) A P g st)
    (hbA : BaseG c g) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 6 S lim = true) (hσ : ∀ q ∈ σ, 22 ≤ q.1)
    (hcv : dirtyRs.all (covered σ [] A B) = true)
    (hl : ∀ q ∈ A.dirty ++ lim, q ∈ dirtyRs ∨ ∀ b n, (A.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, heap c j' g (b + BitVec.ofNat 64 i))
    (hW : ∀ r, 6 ≤ r → ∀ b n, (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      Mapped st'.data.dmem b n ∧ NoWrap b n ∧ 0 < n ∧ WinKind c B r b n)
    (hpair : ∀ r r2, 6 ≤ r → 6 ≤ r2 → r ≠ r2 → ∀ b n b2 n2,
      (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      (B.regions (gOf σ (A.envAt k g st.data)))[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
      Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 frameSize (Kit.Out c.call) (heap c j') B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hbB : BaseG c (gOf σ (A.envAt k g st.data)) := hbA.gOf hσ rfl
  have hv : GOk σ [] (A.envAt k g st.data) (gOf σ (A.envAt k g st.data)) := fun _ _ => rfl
  have h0 : (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[0]? =
      some (c.base, frameSize + 8) := by
    show (B.regions _)[0]? = _
    rw [cut_regions hrsB hbB]; rfl
  refine At2.next hA hm hpc hok (fresh_tail he hrsB hroB hbB hW hpair) hal ?_ ?_ hP
  · rw [hbdB]; exact align_ok he h0
  · intro a h
    rcases h with ⟨q, hq, hrest⟩ | h
    · rcases hl q hq with hd | hh
      · exact .inl (covered_all hv hcv ⟨q, hd, hrest⟩)
      · obtain ⟨b, sz, hb, h1, h2⟩ := hrest
        obtain ⟨hle, hh⟩ := hh b sz hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
        exact .inr (hh i hi)
    · exact .inr h

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
