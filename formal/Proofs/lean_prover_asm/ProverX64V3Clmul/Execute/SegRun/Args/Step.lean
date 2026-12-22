module

public import ProverX64V3Clmul.Execute.SegRun.Args.Regions

/-!
# `Prediction::args` (x86-64): the edge rule of the function

`At2.step7`: a leaf at a cut `B` whose first seven regions are the base ones and whose dirty range is
the frame, from a cut `A` of the same shape, under ghosts `σ` from 22 on: `At2.next` with the base
ghosts kept, the alignment facts, the windows fresh (`fresh_tail`) and the writes covered (the
frame's by `B`'s dirty range, the heap's by the heap part). The step proofs give the windows' facts,
the aliases and the cut's facts.

- `env_base`: a cut's base regions in its environment;
- `frame_lim`: the frame's range at one cut is the frame's range at the next;
- `RtNow.leaf7`: the runtime after a leaf whose writes are in the frame and in heap windows.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable {c : Call} [Host] {k : Nat}

section
variable [Kraken.Labels]

/-- A cut's base regions in its environment. -/
theorem env_base {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (hb : BaseG c g) {d : MachineData} {r : Nat} (hr : r < 7) :
    (B.envAt k g d).regions[r]? = (baseList c)[r]? := by
  show (B.regions g)[r]? = _
  rw [cut_regions hrs hb, List.getElem?_append_left (by rw [baseList_len]; omega)]

theorem env_r0 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (hb : BaseG c g) {d : MachineData} :
    (B.envAt k g d).regions[0]? = some (c.base, frameSize + 8) := env_base hrs hb (by decide)

/-- **The frame's range** at one cut is the frame's range at the next. -/
theorem frame_lim {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = baseRs ++ mA)
    (hrsB : B.rs = baseRs ++ mB) {g g' : Nat → BitVec 64} (hbA : BaseG c g) (hbB : BaseG c g')
    {d d' : MachineData} {a : BitVec 64}
    (h : InLim (A.envAt k g d) [(0, 0, frameSize)] a) :
    InLim (B.envAt k g' d') [(0, 0, frameSize)] a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [env_r0 hrsA hbA] at hb
  cases hb
  exact ⟨_, List.mem_singleton_self _, _, _, env_r0 hrsB hbB, h1, h2⟩

end

/-- **The runtime after a leaf** whose writes are in the frame and in windows of the blocks. -/
theorem RtNow.leaf7 (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) H B P g st)
    {σ' : RtState} {bl : List (BitVec 64 × Nat)} (hrt : RtNow c σ' bl st.data) {S : SState}
    {d' : MachineData} (hm : Match (B.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)}
    (hW : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, q = (0, 0, frameSize) ∨ ∀ b n, (B.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∃ p ∈ bl, Within b n p) : RtNow c σ' bl d' := by
  refine RtNow.leaf hA hrt hm hW fun q hq b n hb => ?_
  rcases hl q hq with rfl | h
  · have h0 := hb
    rw [region0 hrs hA, Option.some.injEq, Prod.mk.injEq] at h0
    obtain ⟨-, rfl⟩ := h0
    exact ⟨by simp, writes_safe he hrs hA hrt (.inl rfl) hb⟩
  · obtain ⟨hle, p, hp, hw⟩ := h b n hb
    exact ⟨hle, fun i hi => (hrt.within hp hw i hi).2.1⟩

/-- **A leaf at a cut** of the function: `At2.next` with the base ghosts, the alignment facts, the
windows fresh and the writes covered. -/
theorem At2.step7 (he : Entry c) {A B : Cut2} {mA mB : List (Nat × Nat)}
    (hrsA : A.rs = baseRs ++ mA) (hrsB : B.rs = baseRs ++ mB)
    (hroB : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo) (hbdB : B.bounds = baseBounds)
    (hdA : A.dirty = [(0, 0, frameSize)]) (hdB : B.dirty = [(0, 0, frameSize)])
    {j j' : Nat} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 frameSize (Out c) (heap c j) A P g st)
    (hbA : BaseG c g) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 7 S lim = true) (hσ : ∀ q ∈ σ, 22 ≤ q.1)
    (hl : ∀ q ∈ lim, q = (0, 0, frameSize) ∨ ∀ b n, (A.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, Heapish c (b + BitVec.ofNat 64 i))
    (hW : ∀ r, 7 ≤ r → ∀ b n, (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      Mapped st'.data.dmem b n ∧ NoWrap b n ∧ 0 < n ∧ WinKind (c := c) B r b n)
    (hpair : ∀ r r2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 → ∀ b n b2 n2,
      (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      (B.regions (gOf σ (A.envAt k g st.data)))[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
      Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 frameSize (Out c) (heap c j') B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hbB : BaseG c (gOf σ (A.envAt k g st.data)) := hbA.gOf hσ rfl
  refine At2.next hA hm hpc hok (fresh_tail he hrsB hroB hbB rfl hW hpair) hal ?_ ?_ hP
  · rw [hbdB]
    exact align_ok he (env_r0 hrsB hbB) (env_base hrsB hbB (by decide))
      (env_base hrsB hbB (by decide)) (env_base hrsB hbB (by decide))
  · intro a h
    rcases h with h | h
    · rw [inLim_append, hdA] at h
      rcases h with h | ⟨q, hq, hrest⟩
      · exact .inl (by rw [hdB]; exact frame_lim hrsA hrsB hbA hbB h)
      · rcases hl q hq with rfl | hh
        · exact .inl (by rw [hdB]; exact frame_lim hrsA hrsB hbA hbB ⟨_, List.mem_singleton_self _, hrest⟩)
        · obtain ⟨b, sz, hb, h1, h2⟩ := hrest
          obtain ⟨hle, hh⟩ := hh b sz hb
          obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
          exact .inr (hh i hi)
    · exact .inr h

end

end ProverX64V3Clmul.Execute.SegRun.Args
