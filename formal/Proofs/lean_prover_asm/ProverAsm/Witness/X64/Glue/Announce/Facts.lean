module

public import ProverAsm.Witness.X64.Glue.Announce.Keep

/-!
# What every step of the announce fragment uses

- `Ok.stk`, `Ok.ff`, `Ok.r0`: the entry's stack, frame and RSP;
- `Far`: a byte off the stack and the frame, none of the runtime's at the entry and data memory then, which no
  step writes (`far_keep`): not the frame (region 0), not the slot (region 3, a byte of the proof's block, which
  the runtime handed out of its memory or of memory that was not data memory);
- `Ok.out_far`, `Ok.frag_far`: the outer memory and the frame are not far.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue

@[expose] public section

section
variable [Kraken.Labels] {x : Ctx}

/-- A byte the fragment never writes: off the stack and the frame, none of the runtime's at the entry, data
memory then. -/
def Far (x : Ctx) (a : BitVec 64) : Prop :=
  ¬ InRange (x.r0 - BitVec.ofNat 64 x.S) (x.S + 2888) a ∧ ¬ x.σ.own a ∧ (x.m0.dmem.get? a).isSome

theorem Ok.ff (hx : Ok x) : FragmentFrame x.σ x.pool x.wp x.T x.sc x.S 2888 runtimeSyms x.m0 := hx.pre.2.2.1

theorem Ok.rtPre (hx : Ok x) : RtPre x.rt x.S x.σ x.m0 := hx.pre.2.2.2.1

theorem Ok.stk (hx : Ok x) : StackOk x.m0 x.S := hx.rtPre.1

theorem Ok.S8 (hx : Ok x) : 8 ≤ x.S := by
  have := hx.sd
  unfold ProverAsm.Statement.TranscriptTier.duplexStack at this
  omega

/-- The entry's RSP: the stack below it, the frame above it, 16-aligned. -/
theorem Ok.r0 (hx : Ok x) : x.S ≤ x.r0.toNat ∧ x.r0.toNat + 2888 ≤ 2 ^ 64 ∧ x.r0.toNat % 16 = 0 :=
  ⟨hx.stk.1, hx.ff.2.1, hx.pre.2.1⟩

/-- The stack and the frame do not wrap. -/
theorem Ok.big_toNat (hx : Ok x) : (x.r0 - BitVec.ofNat 64 x.S).toNat = x.r0.toNat - x.S :=
  sub_toNat hx.r0.1

/-- The stack and the frame as addresses. -/
theorem Ok.big_iff (hx : Ok x) {a : BitVec 64} :
    InRange (x.r0 - BitVec.ofNat 64 x.S) (x.S + 2888) a ↔ x.r0.toNat - x.S ≤ a.toNat ∧ a.toNat < x.r0.toNat + 2888 := by
  have h := hx.r0
  rw [inRange_iff (by rw [hx.big_toNat]; omega), hx.big_toNat]
  omega

/-- A frame byte is not far. -/
theorem Ok.frag_far (hx : Ok x) {a : BitVec 64} (h : InFrag x.m0 2888 a) : ¬ Far x a := fun hf ↦ by
  rw [hx.ff.inFrag_iff] at h
  have := hx.S8
  have := hx.r0
  simp only [Ctx.r0] at *
  exact hf.1 (hx.big_iff.mpr ⟨by simp only [Ctx.r0]; omega, h.2⟩)

/-- A byte of the outer memory is not far. -/
theorem Ok.out_far (hx : Ok x) {a : BitVec 64} (h : x.Out a) : ¬ Far x a := fun hf ↦ by
  rcases h with h | h
  · exact hf.2.1 h
  · have h0 := hx.r0
    rw [inRange_iff (by rw [hx.big_toNat]; omega), hx.big_toNat] at h
    exact hf.1 (hx.big_iff.mpr ⟨h.1, by omega⟩)

omit [Kraken.Labels] in
/-- A byte that was not data memory at the entry is not far. -/
theorem unm_far {a : BitVec 64} (h : Unm x.m0 a) : ¬ Far x a := fun hf ↦ by
  unfold Unm at h
  have := hf.2.2
  rw [Option.isNone_iff_eq_none.mp h] at this
  cases this

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- The bytes of a range `(r, lo, hi)` of region 0 (the frame) or of a born region are not far. -/
theorem inLim_far (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8)) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ q ∈ lim, (q.1 = 0 ∨ q.1 ∈ A.born) ∧ q.2.2 ≤ sizeAt A.toCut q.1) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) lim a) : ¬ Far x a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hsz : q.2.2 ≤ sz := (sizeAt_of hb) ▸ (hlim q hq).2
  rcases (hlim q hq).1 with h0 | hborn
  · rw [h0, region0 hA hrs st.data, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw := hA.wf.noWrap 0 _ _ (region0 hA hrs st.data)
    refine hx.frag_far ?_
    unfold InFrag
    rw [inRange_iff hnw]
    omega
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hA.born q.1 hborn b sz hb i hi with h | h
    · exact hx.out_far h
    · exact unm_far (by unfold Unm; rw [h]; rfl)

/-- **A far byte is as at the entry**, after a walk from a cut whose writes and dirty ranges are in the frame or a
born region. -/
theorem far_keep (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out (fun _ _ ↦ False) A P g st)
    (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hd : ∀ q ∈ A.dirty, (q.1 = 0 ∨ q.1 ∈ A.born) ∧ q.2.2 ≤ sizeAt A.toCut q.1) {S : SState}
    {d : MachineData} (hm : Match (A.envAt k g st.data) S d) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true)
    (hlim : ∀ q ∈ lim, ((q.1 = 0 ∨ q.1 ∈ A.born) ∧ q.2.2 ≤ sizeAt A.toCut q.1) ∨ A.rs.length ≤ q.1)
    {a : BitVec 64} (ha : Far x a) : d.dmem.get? a = x.m0.dmem.get? a := by
  have h1 := hm.sameOutside_within hA.wf hw a fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
    rcases hlim q hq with h | h
    · exact inLim_far hx hA hrs (lim := [q]) (by simpa using h) ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩ ha
    · have : (A.envAt k g st.data).regions[q.1]? = none := by
        show (A.regions g)[q.1]? = none
        rw [Cut.regions_get]
        simp [List.getElem?_eq_none h]
      rw [this] at hb
      cases hb
  rw [h1]
  refine hA.frame a ?_
  rintro (h | h | h | h)
  · exact inLim_far hx hA hrs hd h ha
  · exact h
  · exact hx.out_far h ha
  · exact unm_far h ha

end

end

end ProverAsm.Witness.X64.Glue.Announce
