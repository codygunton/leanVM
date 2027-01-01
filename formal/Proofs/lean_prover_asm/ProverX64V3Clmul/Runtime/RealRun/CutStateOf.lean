module

public import ProverX64V3Clmul.Runtime.RealRun.BuildPreOf
public import ProverX64V3Clmul.Runtime.RealRun.CutState
public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaimOf
public import ProverAsm.Layout.X64.Build.D3.Site
import ProverAsm.Heavy

/-!
# The checks at a cut of `build` give `At3`'s long fields

For the build's start `s0` and a later point `s`, as `Stop.quiet` shows them:

- `quiet_data`: `Stop.quiet` changes no state;
- **`pastLAt_of`**: `pastParts` gives `PastLAt`, with the ghosts of `CutState.lean`. The runtime's invariant at `s` is a model choice, a hypothesis;
- `loose_of`, `jobByte_of`: a region's bytes; `padIn_of`: the padding lanes.

`At3`'s other fields are the checks themselves: registers, words, numbers.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr

public section

/-- `Stop.quiet` changes no register and no memory. -/
theorem quiet_data (s : Stop) : s.quiet.data = s.data := by
  have h : s.quiet.thread = s.thread := by
    unfold Stop.thread Stop.quiet
    simp only [List.find?_map]
    have e : (fun t : Thread ↦ t.tid == s.tid) ∘ (fun t : Thread ↦ if t.tid == s.tid then t else { t with stackLo := 0, stackHi := 0 }) = fun t ↦ t.tid == s.tid := by
      funext t
      simp only [Function.comp]
      split <;> rfl
    rw [e]
    cases hf : s.threads.find? fun t ↦ t.tid == s.tid with
    | none => rfl
    | some t =>
      rw [Option.map_some, ite_eq_left (List.find?_some hf)]
  unfold Stop.data
  rw [h, Stop.quiet, dataRegions_threads]

section
variable [Kraken.Labels] {R : Rec} {s0 s : Stop} {rt : Runtime} {S : Nat} {q : BitVec 64} {fr : List (BitVec 64 × Nat)}

theorem lineMem_of (h : InRegions (lineRanges s0) q) : RtMem (s0.σP R) s0.threadCount s0.scratches.lines s0.data.dmem q := by
  obtain ⟨b, hb, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  exact .inr (.inr ⟨i, List.mem_range.mp hi, hin⟩)

theorem unmapped_rt (h : ¬ (s0.data.dmem.get? q).isSome) : RtMem (s0.σP R) s0.threadCount s0.scratches.lines s0.data.dmem q :=
  .inr (.inl (by rw [← Option.not_isSome, Bool.not_eq_true']; exact Bool.eq_false_iff.mpr h))

/-- **`looseB` gives `LooseF`** for each byte. -/
theorem loose_of {r : BitVec 64 × Nat} (hf : fits s0.dataRegions = true) (h : looseB R s0 fr r = true) (hq : InRange r.1 r.2 q) :
    LooseF (s0.σP R) s0.threadCount s0.scratches fr s0.data q := by
  simp only [looseB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_cases hm : (s0.data.dmem.get? q).isSome
  · by_cases ho : (s0.σP R).own q
    · exact .inl (.inl ho)
    rcases notOwn_cases ho with hc | ⟨b, hb, hin⟩ | hc
    · exact absurd (runtime_of hf h1 hq hm) hc
    · by_cases ht : b ∈ lineRanges s0 ++ fr
      · exact (List.mem_append.mp ht).elim (fun h ↦ .inl (lineMem_of ⟨b, h, hin⟩)) fun h ↦ .inr ⟨b, h, hin⟩
      · refine absurd ⟨b, ?_, hin⟩ (regionsApart_of h2 q ⟨r, List.mem_singleton_self _, hq⟩)
        refine List.mem_filter.mpr ⟨hb, ?_⟩
        rw [Bool.not_eq_true', Bool.or_eq_false_iff]
        refine ⟨Bool.eq_false_iff.mpr fun ha ↦ ?_, Bool.eq_false_iff.mpr fun h ↦ ht (List.contains_iff_mem.mp h)⟩
        rw [Bool.and_eq_true] at ha
        simp only [runtimeOrFreshB, Bool.and_eq_true] at h1
        have h1 := inRange_toNat (noWrap_of h1.1) hq
        have h2 := inRange_toNat (noWrap_of ha.1) hin
        rcases apart_of ha.2 with h' | h' <;> omega
    · exact absurd hc (regionsApart_of h3 q ⟨r, List.mem_singleton_self _, hq⟩)
  · exact .inl (unmapped_rt hm)

/-- **`JobByte`** for each byte of the region. -/
theorem jobByte_of {r : BitVec 64 × Nat} (hf : fits s0.dataRegions = true) (hS : S ≤ (s0.reg .rsp).toNat) (h : (jobByteParts R s0 s S r).all (·.2 ()) = true) (hT : s.threadCount = s0.threadCount)
    (ht : s.tbs = s0.tbs) (hq : InRange r.1 r.2 q) : Disp.JobByte S (s0.σP R) s0.threadCount s0.pool s0.workers s0.workerIdCell s0.scratches s0.data s.scratches.lines (s.σP R) s.data q := by
  simp only [jobByteParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := h
  have hin : InRegions [r] q := ⟨r, List.mem_singleton_self _, hq⟩
  have ha := regionsApart_of h2 q hin
  have hc := regionsApart_of h5 q hin
  simp only [inRegions_append, not_or] at ha hc
  refine ⟨isSome_of_mapped (mappedAt_of h1) hq, fun hp ↦ ?_, ⟨offOwn_of h3 hq, gotApart_byte (regionsApart_of h4) hin, fun i hi hs ↦ ?_⟩, fun ⟨h7, h8⟩ ↦ ?_⟩
  · rcases hp with (hp | hp | hp | hp | hp) | hp
    · exact ha.1.1.1 (poolMem_in hf hp)
    · exact ha.1.1.2 (dispatchStatics_in (.inl hp))
    · exact ha.1.1.2 (dispatchStatics_in (.inr (.inl hp)))
    · exact ha.1.1.2 (dispatchStatics_in (.inr (.inr hp)))
    · exact ha.1.2 (panic_in hp)
    · exact ha.2 (workerMem_in hf hp)
  · rw [hT] at hc
    exact hs.elim (fun h ↦ hc.1 ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, by rw [ht]; exact h⟩)
      fun h ↦ hc.2 ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by rw [hT]; exact hi), rfl⟩, h⟩
  · refine regionsApart_of h6 q hin ⟨_, List.mem_singleton_self _, ?_⟩
    have h7 : (s0.reg .rsp).toNat - S ≤ q.toNat := h7
    have h8 : q.toNat < (s0.reg .rsp).toNat := h8
    have hb := (s0.reg .rsp).isLt
    have e : (s0.reg .rsp - BitVec.ofNat 64 S).toNat = (s0.reg .rsp).toNat - S := by
      have hn : (BitVec.ofNat 64 S).toNat = S := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn]; exact hS), hn]
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; exact h7), e]
    omega

/-! ## The regions are the sets -/

omit [Kraken.Labels] in
theorem mem_filter_pos {T i : Nat} (h : i ∈ (List.range T).filter (0 < ·)) : 0 < i ∧ i < T := by
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.2, h.1⟩

theorem startMem_of (h : InRegions (startRanges R s) q) : StartMem (s.σP R) s.threadCount s.tbs q := by
  rw [startRanges, inRegions_append] at h
  rcases h with ⟨r, hr, hin⟩ | ⟨r, hr, hin⟩
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨h0, hi⟩ := mem_filter_pos hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl ⟨i, h0, hi, .inl hin⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact .inl ⟨i, h0, hi, .inr ⟨l, hl, hin⟩⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact .inr ⟨l, hl, hin⟩

theorem lateMem_of (h : InRegions (lateRanges R s) q) : LateMem (s.σP R) s.threadCount s.tbs q := by
  rw [lateRanges, inRegions_append] at h
  rcases h with h | ⟨r, hr, hin⟩
  · exact .inl (startMem_of h)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h0, hi⟩ := mem_filter_pos hi
    exact .inr ⟨i, h0, hi, hin⟩

/-- `PoolMem`, where each started worker's `Once` word is there. -/
theorem poolMem_of (hf : fits s.dataRegions = true) (hw : 2 ≤ s.threadCount → ∀ i < s.threadCount, s.started i = true → WordAt s.data.dmem (onceAddr s.workers i) 4 0) (h : InRegions (poolRanges s) q) :
    PoolMem s.pool s.workers s.threadCount s.data.dmem q := by
  unfold poolRanges at h
  split at h
  · rename_i hT
    rw [inRegions_append, inRegions_cons, inRegions_cons] at h
    refine ⟨hT, ?_⟩
    rcases h with (h | h | h) | ⟨r, hr, hin⟩
    · exact .inl h
    · exact .inr (.inl h)
    · obtain ⟨_, h, _⟩ := h; cases h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [List.mem_filter, List.mem_range] at hi
      refine .inr (.inr ⟨i, hi.1, hw hT i hi.1 hi.2, ?_⟩)
      rw [← threadOf_eq hf] at hin
      exact hin
  · obtain ⟨_, h, _⟩ := h; cases h

omit [Kraken.Labels] in
/-- `inRegionsB` at an offset of a region. -/
theorem inFree_of {rs : List (BitVec 64 × Nat)} {a : BitVec 64} {j : Nat} (h : inRegionsB rs (a.toNat + j) = true) : InRegions rs (a + BitVec.ofNat 64 j) := by
  rw [inRegionsB, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  rw [decide_eq_true_eq, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact ⟨r, hr, h⟩

omit [Kraken.Labels] in
theorem sameOff_of {free : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat} (h : sameOffB s0 s free r.1 r.2 = true) (hq : InRange r.1 r.2 q) :
    s.data.dmem.get? q = s0.data.dmem.get? q ∨ InRegions free q := by
  have := same_of h hq
  rw [add_ofNat_sub] at this
  refine this.imp And.left fun h ↦ ?_
  have := inFree_of h
  rwa [add_ofNat_sub] at this

omit [Kraken.Labels] in
/-- The threads are the same at both stops. -/
theorem tbs_eq (h : s.threads.map (·.fsBase) = s0.threads.map (·.fsBase)) : s.tbs = s0.tbs := by
  funext i
  unfold Stop.tbs
  rw [← List.getElem?_map, ← List.getElem?_map, h]

/-! ## `PastLAt` -/

/-- Where the memory may differ (`PastLAt.same`). -/
abbrev CutFree (R : Rec) (s0 : Stop) (S : Nat) (fr : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  DispatchMem S (s0.σP R) s0.pool s0.workers s0.threadCount s0.scratches s0.data q ∨ Fragment.InFrag s0.data 2888 q ∨ InRange (s0.tbs 0 + addrOf inTaskDtpoffLabel) 1 q ∨
    InRegions fr q ∨ TabB q

theorem cutFree_of (hf : fits s0.dataRegions = true) (hw : 2 ≤ s0.threadCount → ∀ i < s0.threadCount, s0.started i = true → WordAt s0.data.dmem (onceAddr s0.workers i) 4 0) (h : InRegions (cutFree R s0 S fr) q) :
    CutFree R s0 S fr q := by
  simp only [cutFree, poolLateRanges, inRegions_append, inRegions_cons] at h
  rcases h with ((((h | h | h | h | ⟨_, h, _⟩) | h | h) | h) | h) | h
  · exact .inl (.inl h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr h)))
  · cases h
  · exact .inl (.inr (.inr (.inr (.inl (.inl (poolMem_of hf hw h))))))
  · split at h
    · rename_i h2
      exact .inl (.inr (.inr (.inr (.inl (.inr ⟨h2, lateMem_of h⟩)))))
    · obtain ⟨_, h, _⟩ := h; cases h
  · obtain ⟨r, hr, hin⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, List.mem_range.mp hi, .inl hin⟩)))))
  · obtain ⟨r, hr, hin⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, List.mem_range.mp hi, .inr hin⟩)))))
  · exact .inr (.inr (.inr (.inl h)))

/-- **`PastLAt.same`**: the last three parts of `pastParts`. -/
theorem cutSame_of (hf : fits s0.dataRegions = true) (hw : 2 ≤ s0.threadCount → ∀ i < s0.threadCount, s0.started i = true → WordAt s0.data.dmem (onceAddr s0.workers i) 4 0)
    (m1 : (s0.dataRegions.all fun g ↦ (s0.ownRanges R).contains (BitVec.ofNat 64 g.base, g.size) || sameOffB s0 s (cutFree R s0 S fr) (BitVec.ofNat 64 g.base) g.size) = true)
    (m2 : ((s0.liveBV.getD []).all fun b ↦ sameOffB s0 s (cutFree R s0 S fr) b.1 b.2) = true) (m3 : (s0.tlsRanges.all fun b ↦ sameOffB s0 s (cutFree R s0 S fr) b.1 b.2) = true) :
    SameOutside s0.data.dmem s.data.dmem (CutFree R s0 S fr) := fun q hP ↦ by
  have free : ¬ InRegions (cutFree R s0 S fr) q := fun h ↦ hP (cutFree_of hf hw h)
  have ho : ¬ (s0.σP R).own q := fun h ↦ hP (.inl (.inr (.inl h)))
  have hm : (s0.data.dmem.get? q).isSome := by
    by_contra hm
    exact hP (.inl (.inr (.inr (.inl (by rw [← Option.not_isSome, Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hm)))))
  rcases notOwn_cases ho with hc | ⟨b, hb, hin⟩ | ⟨r, hr, hin⟩
  · obtain ⟨g, hg, hin, -⟩ := region_of hf hm
    have h := List.all_eq_true.mp m1 g hg
    rw [Bool.or_eq_true, List.contains_iff_mem] at h
    exact h.elim (fun h ↦ absurd ⟨_, h, hin⟩ hc) fun h ↦ (sameOff_of (r := (BitVec.ofNat 64 g.base, g.size)) h hin).resolve_right free
  · exact (sameOff_of (List.all_eq_true.mp m2 b hb) hin).resolve_right free
  · exact (sameOff_of (List.all_eq_true.mp m3 r hr) hin).resolve_right free

/-- **`PastLAt`** at the cut. `hinv`: the runtime's invariant, a model choice. -/
theorem pastLAt_of {a : BuildArgs} (hf : fits s0.dataRegions = true) (hinv : rt.Inv (s.σP R) s.data.dmem) (ha : a.taken = takenOf s0) (h : (pastParts R s0 s S (takenOf s0)).all (·.2 ()) = true) :
    PastLAt none rt S (s0.σP R) s0.threadCount s0.pool s0.workers s0.workerIdCell s0.scratches a (s0.tbs 0 + addrOf inTaskDtpoffLabel) s0.data s.scratches.lines (freedOf s0 s) TabB (s.σP R) s.data := by
  simp only [pastParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨r1, ⟨r2, -⟩, ⟨hT, hP, hW, hC⟩, ⟨r5, r6⟩, h7, h8, h9, h10, h11, ⟨h12, h12'⟩, ⟨⟨k1, k2⟩, k3⟩, m1, m2, m3⟩ := h
  have htb := tbs_eq (eq_of_beq r5)
  have thr : ∀ i < s0.threadCount, s.started i = s0.started i ∧ (s0.started i = true → s.threadRec i = s0.threadRec i ∧ (2 ≤ s0.threadCount → WordAt s0.data.dmem (onceAddr s0.workers i) 4 0)) := fun i hi ↦ by
    have h := List.all_eq_true.mp r6 i (List.mem_range.mpr hi)
    rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, fun hs ↦ (h.2.resolve_left (by rw [h.1, hs]; decide)).imp_right fun h h2 ↦ wordAt_of (h.resolve_left (Nat.not_lt.mpr h2))⟩
  have hthr : SameThreads (s0.σP R) (s.σP R) := by
    refine ⟨htb, funext fun i ↦ ?_⟩
    show (if i < s.threadCount ∧ s.started i = true then s.threadRec i else 0) = if i < s0.threadCount ∧ s0.started i = true then s0.threadRec i else 0
    rw [hT]
    by_cases hi : i < s0.threadCount ∧ s0.started i = true
    · rw [ite_eq_left hi, ite_eq_left ⟨hi.1, (thr i hi.1).1.trans hi.2⟩, ((thr i hi.1).2 hi.2).1]
    · rw [ite_eq_right hi, ite_eq_right fun h ↦ hi ⟨h.1, (thr i h.1).1.symm.trans h.2⟩]
  have hfr : ∀ b ∈ freedOf s0 s, b ∈ a.taken := fun b hb ↦ ha ▸ List.contains_iff_mem.mp (List.all_eq_true.mp h7 b hb)
  have hlive : ∀ b ∈ s0.liveBV.getD [], b ∈ s.liveBV.getD [] ∨ b ∈ lineRanges s0 ∨ b ∈ freedOf s0 s := fun b hb ↦ (goneOf_spec _ (s.liveBV.getD []) hb).imp_right fun h ↦ by
    by_cases hl : b ∈ lineRanges s0
    · exact .inl hl
    · exact .inr (List.mem_filter.mpr ⟨h, by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr fun h ↦ hl (List.contains_iff_mem.mp h)⟩)
  have htls : ∀ {q}, InRegions s0.tlsRanges q → InRegions s.tlsRanges q := fun ⟨b, hb, hin⟩ ↦ ⟨b, List.contains_iff_mem.mp (List.all_eq_true.mp h9 b hb), hin⟩
  have loose : ∀ q, LooseF (s0.σP R) s0.threadCount s0.scratches (freedOf s0 s) s0.data q →
      RtMem (s0.σP R) s0.threadCount s0.scratches.lines s0.data.dmem q ∨ InRegions a.taken q := fun q h ↦ h.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, hfr b hb, hin⟩
  -- what the runtime owns at the cut
  have own : ∀ q, (s.σP R).own q → LooseF (s0.σP R) s0.threadCount s0.scratches (freedOf s0 s) s0.data q := fun q ho ↦ by
    by_cases hm : (s0.data.dmem.get? q).isSome
    · by_cases ho0 : (s0.σP R).own q
      · exact .inl (.inl ho0)
      rcases notOwn_cases ho0 with hc | ⟨b, hb, hin⟩ | hc
      · obtain ⟨r, hr, hin⟩ := ho.1.1
        exact absurd (runtime_of hf (List.all_eq_true.mp h8 r hr) hin hm) hc
      · rcases hlive b hb with h | h | h
        · exact absurd ⟨b, h, hin⟩ ho.1.2
        · exact .inl (lineMem_of ⟨b, h, hin⟩)
        · exact .inr ⟨b, h, hin⟩
      · exact absurd (htls hc) ho.2
    · exact .inl (unmapped_rt hm)
  have lines : ∀ i < s0.threadCount, ∀ q, InRange (lineBlock (s.scratches.lines i)).1 (lineBlock (s.scratches.lines i)).2 q →
      LooseF (s0.σP R) s0.threadCount s0.scratches (freedOf s0 s) s0.data q := fun i hi q hq ↦ by
    have h := List.all_eq_true.mp h10 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by rw [hT]; exact hi), rfl⟩)
    rw [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · rw [h] at hq
      exact absurd hq (Nat.not_lt_zero _)
    · exact loose_of hf h hq
  have new : ∀ b ∈ (s.σP R).live, b ∉ (s0.σP R).live → ∀ q, InRange b.1 b.2 q → LooseF (s0.σP R) s0.threadCount s0.scratches (freedOf s0 s) s0.data q := fun b hb hn q hq ↦
    loose_of hf (List.all_eq_true.mp h11 b ((goneOf_spec _ (s0.liveBV.getD []) hb).resolve_left hn)) hq
  have kept : KeptOff (LooseF (s0.σP R) s0.threadCount s0.scratches (freedOf s0 s) s0.data) s0.data.dmem s.data.dmem := fun q hl hm ↦ by
    have ho : ¬ (s0.σP R).own q := fun h ↦ hl (.inl (.inl h))
    rcases notOwn_cases ho with hc | ⟨b, hb, hin⟩ | hc
    · obtain ⟨g, hg, hin, -⟩ := region_of hf hm
      have h := List.all_eq_true.mp k1 g hg
      rw [Bool.or_eq_true, List.contains_iff_mem] at h
      exact h.elim (fun h ↦ absurd ⟨_, h, hin⟩ hc) fun h ↦ isSome_of_mapped (mappedAt_of h) hin
    · rcases hlive b hb with h | h | h
      · exact isSome_of_mapped (liveMapped_of (σ := s.σP R) k2 b h).1 hin
      · exact absurd (.inl (lineMem_of ⟨b, h, hin⟩)) hl
      · exact absurd (.inr ⟨b, h, hin⟩) hl
    · obtain ⟨r, hr, hin⟩ := htls hc
      exact isSome_of_mapped (mappedAt_of (List.all_eq_true.mp k3 r hr)) hin
  have hready : PoolReady (s.σP R) s0.threadCount s0.pool s0.workers s0.workerIdCell { s0.scratches with lines := s.scratches.lines } s.data.dmem := by
    have h := poolReady_of r2
    rw [hT, hP, hW, hC] at h
    have e : s.scratches = { s0.scratches with lines := s.scratches.lines } := by
      show (⟨s.tbs, scratchOff, s.scratches.lines⟩ : Scratches) = ⟨s0.tbs, scratchOff, s.scratches.lines⟩
      rw [htb]
    rw [e] at h
    exact h
  have hstart : 2 ≤ s0.threadCount → ∀ i < s0.threadCount, WordAt s.data.dmem (onceAddr s0.workers i) 4 0 → WordAt s0.data.dmem (onceAddr s0.workers i) 4 0 ∧ threadOf s.data.dmem s0.workers i = threadOf s0.data.dmem s0.workers i := fun h2 i hi ho ↦ by
    rw [← hW] at ho
    have hs := started_of h12 ho
    rw [(thr i hi).1] at hs
    refine ⟨((thr i hi).2 hs).2 h2, ?_⟩
    rw [threadOf_eq hf, ← hW, threadOf_eq h12, ((thr i hi).2 hs).1]
  refine {
    rt := ⟨rtAt_of r1 hinv, fun b hb hl hn ↦ ((hlive b hb).resolve_right fun h ↦ h.elim (fun h ↦ hl h) fun h ↦ hn (hfr b h)), hready, fun q ⟨h2, hq⟩ ↦ .inl ⟨h2, hq.imp_right fun hq ↦ hq.imp_right fun ⟨i, hi, ho, hq⟩ ↦
        ⟨i, hi, (hstart h2 i hi ho).1, by
          have e := (hstart h2 i hi ho).2
          show InRange (threadOf s0.data.dmem s0.workers i + BitVec.ofNat 64 threadParker) 4 q
          rw [← e]
          exact hq⟩⟩,
      fun i hi q hq ↦ loose q (lines i hi q hq), fun b hb hn q hq ↦ loose q (new b hb hn q hq), fun q ho ↦ ?_, hthr⟩
    live := fun b hb hl hn ↦ (hlive b hb).resolve_right fun h ↦ h.elim (fun h ↦ hl h) hn
    own, lines, new
    hole := fun p hp _ ↦ hole_of h12 h12' p hp
    kept
    since := fun h2 ↦ {
      kept := fun q hl hm ↦ kept q (fun h ↦ hl (loose q h)) hm
      own := fun q ho ↦ loose q (own q ho)
      lines := fun i hi q hq ↦ loose q (lines i hi q hq)
      threads := hthr
      workers := ?_
      started := fun i hi ho ↦ .inl (hstart h2 i hi ho)
      -- the pool ready at the cut has the workers' numbers
      ids := fun _ ↦ hready.2.2.2.2.congr_tbs fun i hi ↦ by rw [← (hready.1.2.2.2.1 i hi).2.2.2.2.1, hthr.1] }
    same := cutSame_of hf (fun h2 i hi hs ↦ ((thr i hi).2 hs).2 h2) m1 m2 m3
    sub := hfr
    tab := fun _ h ↦ h }
  · rcases own q ho with (h | h | ⟨i, hi, h⟩) | ⟨b, hb, hin⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (inRegions_append.mpr (.inr (line_in hi h))))
    · exact .inr (.inr (inRegions_append.mpr (.inl ⟨b, hfr b hb, hin⟩)))
  · rw [wordOf_data h12, wordOf_data hf]
    have h : BitVec.ofNat 64 (wordVal s (s.pool + BitVec.ofNat 64 poolWorkers) 8) = BitVec.ofNat 64 (wordVal s0 (s0.pool + BitVec.ofNat 64 poolWorkers) 8) := hW
    have h := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordVal_lt h12 _), Nat.mod_eq_of_lt (wordVal_lt hf _), hP] at h

omit [Kraken.Labels] in
/-- **`At3.padIn`**. -/
theorem padIn_of {A : CutArgs} {F : BitVec 64} (h9 : 9 ≤ A.nLog) (h : padInB s A = true) :
    (D3.env3 F A.inp A.col A.pad A.nInputs A.nLog A.padLen).PadIn s.data.dmem := by
  intro hw i hi k hk
  have hw : (A.nInputs + 511) / 512 < 2 ^ A.nLog / 512 := hw
  have hi : i < 50 := hi
  rw [padInB, CutArgs.past, decide_eq_true hw, Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) k (List.mem_range.mpr hk)
  have e := ProverAsm.Model.KeccakGkr.Witness.blockLanesInto_col (shape := ⟨A.nLog, 12⟩) ⟨h9, (by decide : 0 < 12), (by decide : 12 ∣ 24)⟩ (slot := none) (fun _ h ↦ by cases h) ⟨fun _ ↦ 0, fun _ ↦ 0⟩ (s := i) (k := k)
    (show i < 25 * (24 / 12) from hi) hk
  simp only [D3.env3]
  rw [e]
  exact wordAt_of h

end

end

#guard_axioms pastLAt_of
#guard_axioms jobByte_of
#guard_axioms loose_of
#guard_axioms padIn_of

end ProverX64V3Clmul.Runtime.RealRun
