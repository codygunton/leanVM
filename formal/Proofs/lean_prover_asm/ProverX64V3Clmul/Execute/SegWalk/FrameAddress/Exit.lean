module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.CovEdge

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the exits

- `exit_end`: at an exit cut (the regions `rs`, the dirty ranges `dirtyRs`, RSP and the
  callee-saved registers as at the entry), the handler's end (`HandlerEnd`): a frame byte outside
  the handler's writes `fw` is in no dirty range, not the callees' outer memory and mapped, so it
  is the entry's;
- `ins_next`: from the cut after the cache insert (309), the walk to the next hint (250) and
  `HandlerNext` from the step the cut carries (`PS`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- **The facts after the cache insert**: the ghosts, the direction flag, and the machine stepped
to `s'` from the handler's entry. -/
def PS [Kraken.Labels] (c : HCtx) (o : Nat) (s' : SegMem GPow) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Gh c o g ∧ d.df = false ∧ ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga
    c.n c.gh c.tb c.W σ' h' s' tb' c.m0 d

end

public section

/-- An edge's writes are within its limit. -/
theorem edgeOk2_lim [Kraken.Labels] {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

theorem sub8_add (x : BitVec 64) (j : Nat) (h : 8 ≤ j) :
    x - 8#64 + BitVec.ofNat 64 j = x + BitVec.ofNat 64 (j - 8) := by
  rw [show BitVec.ofNat 64 j = 8#64 + BitVec.ofNat 64 (j - 8) by
    rw [← BitVec.ofNat_add]; congr 1; omega, ← BitVec.add_assoc, BitVec.sub_add_cancel]

variable [Host] {k : Nat} {c : HCtx} {o : Nat}

/-- **A frame byte outside the handler's writes is in no dirty range** of a cut over `rs`. -/
theorem not_dirty (H : HandlerPre c) {g : Nat → BitVec 64} (hg : Gh c o g) {B : Cut2}
    (hrs : B.rs = rs) {d : MachineData} {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) (hfw : ¬ fw c p) :
    ¬ InLim (B.envAt k g d) dirtyRs p := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  rw [regions_rs (k := k) hrs, hg.base, hg.sa, hg.q, hg.ga, hg.lk] at hb
  have hnwF : NoWrap (c.R - 8#64) (frameBytes + 8) := H.frame.noWrap
  have hnwS : NoWrap c.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
  have hpF : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (frameBytes + 8) :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  -- A range of the frame from `R - 8 + j`.
  have hin : ∀ j n, 8 ≤ j → j + n ≤ frameBytes + 8 → (c.R - 8#64).toNat + j ≤ p.toNat →
      p.toNat < (c.R - 8#64).toNat + j + n → InRange (c.R + BitVec.ofNat 64 (j - 8)) n p := by
    intro j n hj hjn hlo hhi
    have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R - 8#64) (i := j)
      (by unfold NoWrap at hnwF; omega)
    rw [sub8_add _ _ hj] at e
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold NoWrap at hnwF; omega), e]
    omega
  simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
  · refine hfw (.inl ?_)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · exact hfw (.inr (.inl (hin 200 errBytes (by decide) (by decide) h1 h2)))
  · exact hfw (.inr (.inr (hin 536 4 (by decide) (by decide) h1 (by omega))))
  · have hpS : InRange c.sa 272 p := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS]; omega
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnwS
      (H.frame.seg _ List.mem_cons_self) hp hpS

/-- **The handler's end at an exit cut**: RSP `R`, the callee-saved registers, the frame outside
`fw` as at the entry. -/
theorem exit_end (H : HandlerPre c) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = dirtyRs)
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) (hsv : ∀ r ∈ kept, B.S.reg r = some (.var r.idx))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH B P g st) (hg : Gh c o g) (hdf : st.data.df = false) :
    HandlerEnd c (fw c) kept st.data where
  rsp := by
    show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ hrsp]
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [(base_rs (k := k) hrs).1, hg.base]
    exact BitVec.sub_add_cancel _ _
  saved r hr := (hA.m.regs r _ (hsv r hr)).trans (hA.fixed.regs r)
  df := hdf
  keep p hp hfw := hA.frame p fun h ↦ by
    have hi : (p - (c.R - 8#64)).toNat < frameBytes + 8 := hp
    have hpe : c.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p := base_off _ _
    rcases h with h | h | h | h
    · rw [hd] at h
      exact not_dirty H hg hrs hp hfw h
    · exact h
    · exact out_frame H.toHFrame _ hi (by rw [hpe]; exact h)
    · have hm := H.frame.mapped _ hi
      rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, hpe] at hm
      exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h

/-- **From the cut after the cache insert to the next hint**: the walk's one leaf, at 250, with
no write; `HandlerNext` from the step `PS` carries. -/
theorem ins_next (hp : Placed code k) (H : HandlerPre c) {s' : SegMem GPow}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterIns (PS c o s') g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ st'.pc = Host.addrOf (k + 250) ∧ HandlerNext c (fw c) kept s' st'.data) st := by
  refine hA.walk hp wAfterIns ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hg, hdf, σ', h', tb', hs⟩ := hA.p
  have hsame : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦
    hm.sameOutside_within hA.wf (edgeOk2_lim ok_insNext.1) q fun ⟨_, hq, _⟩ ↦ by cases hq
  have hdf' : st'.data.df = false := hm.df.trans hdf
  have hg' : Gh c o (gOf [] (afterIns.envAt k g st.data)) := hg
  have hB : At2 k c.m0 8 (Out c) NoH exitNext (fun g _ ↦ Gh c o g)
      (gOf [] (afterIns.envAt k g st.data)) st' :=
    hA.next (B := exitNext) (σ := []) (p := 5) (lim := []) hm hpc ok_insNext.1
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by
        rw [show exitNext.bounds = [alignFact 4 16] from rfl, List.mem_singleton] at hq
        subst hq
        exact lk_bound H (Env.base_eq (by rw [regions_rs (k := k) rfl, hg'.lk]; rfl)))
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_insNext.2
        (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
      hg'
  exact .done _ ⟨hpc, { exit_end H rfl rfl rfl (fun r hr ↦ by
      simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) hB hg' hdf' with
    step := ⟨σ', h', tb', hs.of_same hsame⟩ }⟩

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
