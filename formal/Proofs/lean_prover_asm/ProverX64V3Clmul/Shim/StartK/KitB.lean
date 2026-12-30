module

public import ProverX64V3Clmul.Shim.StartK.Step
public import ProverX64V3Clmul.Shim.StartK.Eval
public import ProverX64V3Clmul.Shim.StartK.Entry
public import ProverX64V3Clmul.Shim.StartK.Exit

/-!
# `start`'s walk: writes into its own blocks, leaf callees

- `nextO`: `At2.next` with the leaf's writes also in the outer memory or where the entry had no
  data memory (`EdgeFast`'s `At2.nextFO`, with `edgeOk2`);
- `leaf_heap`, `edge_heap`: a leaf writing the frame, `res`, the output's words or the blocks
  `start` owns (`InTodo`) keeps `SBase`: those blocks are live, so none of the runtime's memory and
  apart from its GOT slots, and fresh, so none of the input's areas;
- `rtPost_pure`: a callee that writes only its object in the frame and its stack (`from_utf8`,
  `decode_op`) meets the runtime's `RtPost` with the runtime's state unchanged;
- `halves_bytes`: the two halves of a word, stored by two 32-bit moves, are its eight bytes.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Shim (RtNow TodoOk Ctx FreshB)

@[expose] public section

/-! ## An edge into outer or unmapped memory -/

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {S : SState} {rel : Option (BitVec 64 → Prop)}

/-- **A leaf at a cut whose writes may also reach outer memory or memory the entry did not map**:
`At2.next` with the bytes covered by the target's dirty ranges, the outer memory or what was not
data memory at the entry. -/
theorem nextO (hA : At2 k m0 fsz Out H A P g st rel)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p S lim = true)
    (hfr : Fresh2 m0 st'.data Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ H g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a ∨
        H' (gOf σ (A.envAt k g st.data)) a ∨ Out a ∨ Unm m0 a)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz Out H' B P' (gOf σ (A.envAt k g st.data)) st' rel := by
  have h := hA.next (H' := fun g a => H' g a ∨ Out a ∨ Unm m0 a) hm hpc hok hfr hal hbd hcov hP
  refine { h with frame := h.frame.mono fun a ha => ?_ }
  rcases ha with h1 | (h1 | h1 | h1) | h1 | h1
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))

end

/-! ## Writes into the blocks `start` owns -/

/-- A byte of one of the blocks `todo`. -/
def InTodo (todo : List HeapBlock) (a : BitVec 64) : Prop := ∃ b ∈ todo, InRange b.1 b.2 a

section
variable [Host] {c : SC}

/-- A byte of an owned block: none of the runtime's memory, no GOT slot's, fresh, data memory. -/
theorem inTodo_facts {σ : RtState} {todo : List HeapBlock} {d : DataMem}
    (hn : RtNow c.rc σ d) (ht : TodoOk c.rc σ todo d d) {a : BitVec 64} (ha : InTodo todo a) :
    ¬ σ.own a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i) ∧ c.rc.Fresh a ∧
      (d.get? a).isSome := by
  obtain ⟨b, hb, hin⟩ := ha
  obtain ⟨hl, hf, -, -⟩ := ht.2 b hb
  obtain ⟨hm, hnw, -⟩ := hn.2.1.2.2 b hl
  have hgot := hn.2.2.1.2.1 b hl
  obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hnw hin
  exact ⟨hn.2.1.1 b hl i hi, fun l hl' j hj he ↦ hgot l hl' j hj (he ▸ hin), hf i hi, hm i hi⟩

/-- **A leaf writing the frame, `res`, the output's words or the blocks `start` owns** keeps
`SBase`; memory outside its ranges is as it was. -/
theorem leaf_heap (h : SHyp c) {A : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 fsz c.Out H A P g st (rtRel c.σ₀.own)) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) {todo : List HeapBlock} (hb : SBase c todo st.data)
    (hlim : ∀ a, InLim (A.envAt c.k g st.data) lim a → c.Writable a ∨ InTodo todo a) :
    SBase c todo st1.data ∧ KeptRel (rtRel c.σ₀.own) c.m0.dmem st1.data.dmem ∧
      ∀ a, ¬ InLim (A.envAt c.k g st.data) lim a → st1.data.dmem.get? a = st.data.dmem.get? a := by
  have hk := hm.kept_ro hA.wf
  have hsame : ∀ a, ¬ InLim (A.envAt c.k g st.data) lim a →
      st1.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ hm.sameOutside_within hA.wf hw a ha
  have hdiff : ∀ a, st1.data.dmem.get? a ≠ st.data.dmem.get? a → c.Writable a ∨ InTodo todo a :=
    fun a hne ↦ hlim a (Classical.byContradiction fun hn ↦ hne (hsame a hn))
  have hkeep : ∀ a, ¬ c.Writable a → ¬ InTodo todo a → st1.data.dmem.get? a = st.data.dmem.get? a :=
    fun a h1 h2 ↦ Classical.byContradiction fun hne ↦ (hdiff a hne).elim h1 h2
  obtain ⟨hdf, ⟨σ, hn, ht, hlv⟩, hin, hhole, hag⟩ := hb
  have hto := TodoOk.self ht
  obtain ⟨hinv, ⟨hlo, hld, hlm⟩, ⟨hgw, hgl, hgp⟩, hown⟩ := hn
  have hn' : RtNow c.rc σ st.data.dmem := ⟨hinv, ⟨hlo, hld, hlm⟩, ⟨hgw, hgl, hgp⟩, hown⟩
  -- A byte the runtime owns is neither held nor an owned block's.
  have hownK : ∀ p, σ.own p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦
    hkeep p (fun hw' ↦ hw'.1.not_fresh (hown p hp)) fun ht' ↦ (inTodo_facts hn' hto ht').1 hp
  have hgotK : ∀ l ∈ runtimeSyms, ∀ i < 8, st1.data.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      st.data.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi ↦
    hkeep _ (fun hw' ↦ hw'.2.1 l hl i hi rfl) fun ht' ↦ (inTodo_facts hn' hto ht').2.1 l hl i hi rfl
  refine ⟨⟨hm.df.trans hdf, ⟨σ, ⟨c.rt.inv_frame σ _ _ hinv hownK, ⟨hlo, hld, fun b hb' ↦ ?_⟩,
      ⟨fun l hl ↦ ?_, hgl, hgp⟩, hown⟩, ⟨ht.1, fun b hb' ↦ ?_⟩, hlv⟩, fun p hp hm0 ↦ ?_,
      hhole.trans fun p _ hnone ↦ ?_, sBase_agree_step h hag fun a hne ↦ ?_⟩, hA.kept.trans hk, hsame⟩
  · obtain ⟨hmb, hnw, hne⟩ := hlm b hb'
    exact ⟨fun i hi ↦ hk _ (hmb i hi), hnw, hne⟩
  · obtain ⟨⟨hmw, hv⟩, hnw, hno⟩ := hgw l hl
    refine ⟨⟨fun i hi ↦ hk _ (hmw i hi), ?_⟩, hnw, hno⟩
    rw [ProverX64V3Clmul.Shim.wordOf_congr fun i hi ↦ hgotK l hl i hi]
    exact hv
  · obtain ⟨hl, hf, -, hpos⟩ := ht.2 b hb'
    exact ⟨hl, hf, fun _ _ ↦ rfl, hpos⟩
  · rw [← hin p hp hm0]
    obtain ⟨hno, -, -⟩ := h.areas p hp
    refine hkeep p (fun hw' ↦ hw'.2.2.1 hp) fun ht' ↦ ?_
    exact Ctx.not_fresh hm0 hno (inTodo_facts hn' hto ht').2.2.1
  · -- A byte that changed was data memory: held, or an owned block's.
    by_contra hne
    have hch : st1.data.dmem.get? p ≠ st.data.dmem.get? p := by
      intro he
      rw [he, Option.isNone_iff_eq_none.mp hnone] at hne
      exact hne rfl
    have hsome : (st.data.dmem.get? p).isSome := by
      rcases hdiff p hch with hw' | ht'
      · exact hA.kept.getRt hw'.1.2.1 hw'.1.1
      · exact (inTodo_facts hn' hto ht').2.2.2
    rw [Option.isNone_iff_eq_none.mp hnone] at hsome
    cases hsome
  · rcases hdiff a hne with hw' | ht'
    · exact .inl hw'
    · exact .inr (.inl (inTodo_facts hn' hto ht').2.2.1)

/-- **A leaf at a cut writing the frame, `res`, the output's words (`limF`, `limOk`) or the blocks
`start` owns (`limH`)**: `B`'s facts from `SBase` after the leaf. -/
theorem edge_heap (h : SHyp c) {A B : Cut2} (hrs : A.rs.take 6 = baseRs)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {todo : List HeapBlock} (hb : SBase c todo s.data) {S : SState}
    {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + B.i)) {σs : List (Nat × Sym)} {p : Nat}
    {limF limH : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A B p S (limF ++ limH) = true)
    (hlimF : limOk A limF = true)
    (hlimH : ∀ a, InLim (A.envAt c.k g s.data) limH a → InTodo todo a)
    (hcv : (A.dirty ++ limF).all (covered σs [] A B) = true)
    (hfr : Fresh2 c.m0 s1.data c.Out B (gOf σs (A.envAt c.k g s.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g s.data)) s1.data) =
      (B.envAt c.k (gOf σs (A.envAt c.k g s.data)) s1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g s.data)) s1.data)).toNat < q.2)
    (hP : SBase c todo s1.data →
      (∀ a, ¬ InLim (A.envAt c.k g s.data) (limF ++ limH) a →
        s1.data.dmem.get? a = s.data.dmem.get? a) →
      P' (gOf σs (A.envAt c.k g s.data)) s1.data) :
    AtS c B P' (gOf σs (A.envAt c.k g s.data)) s1 := by
  have hw : writesWithin S (limF ++ limH) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hlim : ∀ a, InLim (A.envAt c.k g s.data) (limF ++ limH) a → c.Writable a ∨ InTodo todo a :=
    fun a ha ↦ (inLim_append.mp ha).imp (writable_lim h h.got hrs hA.fixed hlimF) (hlimH a)
  obtain ⟨hb1, -, hsame⟩ := leaf_heap h hA hm hw hb hlim
  obtain ⟨-, ⟨σ, hn, ht, -⟩, -⟩ := hb
  refine nextO hA hm hpc hok hfr hal hbd (fun a ha ↦ ?_) (hP hb1 hsame)
  rcases ha with ha | ha
  · rcases inLim_append.mp ha with ha | ha
    · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcv (inLim_append.mpr (.inl ha)))
    · rcases inLim_append.mp ha with ha | ha
      · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcv (inLim_append.mpr (.inr ha)))
      · rcases (inTodo_facts hn (TodoOk.self ht) (hlimH a ha)).2.2.1 with hf | hf
        · exact .inr (.inr (.inl (.inl hf)))
        · exact .inr (.inr (.inr hf))
  · exact ha.elim

/-! ## A callee that keeps the runtime's state -/

/-- **A callee writing only bytes `W` of the frame and its stack** (below the frame's base, where
RSP is) meets `RtPost` with the runtime's state unchanged. -/
theorem rtPost_pure (h : SHyp c) {σ : RtState} {d1 d2 : MachineData} (hn : RtNow c.rc σ d1.dmem)
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base) {W : BitVec 64 → Prop}
    (hW : ∀ a, W a → c.Writable a) (hs : Saved d1 d2)
    (hso : SameOutside d1.dmem d2.dmem (fun a ↦ W a ∨ scratch d1 c.S a)) :
    RtPost c.rt c.S σ σ W d1 d2 := by
  have hpre := rtpre_of h hn hk hrsp
  have hBelow : ∀ a, scratch d1 c.S a → c.Below a := fun a ha ↦ by
    unfold scratch at ha
    rwa [hrsp] at ha
  obtain ⟨hinv, ⟨hlo, hld, hlm⟩, ⟨hgw, hgl, hgp⟩, hown⟩ := hn
  have hkeep : ∀ a, ¬ W a → ¬ scratch d1 c.S a → d2.dmem.get? a = d1.dmem.get? a :=
    fun a h1 h2 ↦ hso a fun h' ↦ h'.elim h1 h2
  refine ⟨rtPost_saved (R := σ.own) (Saved.toRel hs) fun _ h ↦ h, c.rt.inv_frame σ _ _ hinv fun p hp ↦ hkeep p (fun hw ↦ (hW p hw).1.not_fresh
      (hown p hp)) fun hsc ↦ below_not_fresh h (hBelow p hsc) (hown p hp),
    ⟨hlo, hld, fun b hb ↦ ?_⟩, hso.mono fun a ha ↦ ?_, fun p hp ↦ .inl hp, ⟨fun l hl ↦ ?_, hgl, hgp⟩, rfl, rfl⟩
  · obtain ⟨hmb, hnw, hne⟩ := hlm b hb
    exact ⟨fun i hi ↦ hs.2 _ (hmb i hi), hnw, hne⟩
  · rcases ha with ha | ha
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inl ha)
  · obtain ⟨⟨hmw, hv⟩, hnw, hno⟩ := hgw l hl
    refine ⟨⟨fun i hi ↦ hs.2 _ (hmw i hi), ?_⟩, hnw, hno⟩
    rw [ProverX64V3Clmul.Shim.wordOf_congr fun i hi ↦ hkeep _ (fun hw ↦ (hW _ hw).2.1 l hl i hi rfl)
      fun hsc ↦ hpre.2.2.2.2.2 l hl i hi (by
        unfold scratch at hsc
        unfold scratchRet InRange at *
        omega)]
    exact hv

/-- A range of the frame's is in the frame. -/
theorem inFrameOf (h : SHyp c) {o n : Nat} (hn0 : 0 < n) (hon : o + n ≤ fsz + 8) {a : BitVec 64}
    (ha : InRange (c.base + BitVec.ofNat 64 o) n a) : InRange c.base (fsz + 8) a := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hnw : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hx : (c.base + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64 := by omega
  rw [inRange_iff hx, hnw] at ha
  rw [inRange_iff (by omega)]
  omega

/-- A frame byte may be written. -/
theorem writable_inFrame (h : SHyp c) {a : BitVec 64} (ha : InRange c.base (fsz + 8) a) :
    c.Writable a := by
  have := h.rsp
  have hb := SC.base_toNat h
  obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (by unfold NoWrap; omega) ha
  exact writable_frame h hi

/-- **The frame's bytes from `o` as a callee's object**: data memory, not wrapping, apart from the
call's stack, none of the runtime's, no GOT slot's. -/
theorem objFrame (h : SHyp c) {σ : RtState} {d : MachineData} (hn : RtNow c.rc σ d.dmem)
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) (hrsp : rspOf d = c.base) {o n : Nat} (ho : 8 ≤ o) (hn0 : 0 < n)
    (hon : o + n ≤ fsz + 8) :
    Mapped d.dmem (c.base + BitVec.ofNat 64 o) n ∧ NoWrap (c.base + BitVec.ofNat 64 o) n ∧
      Apart (c.base + BitVec.ofNat 64 o) n (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8) ∧
      (∀ i < n, ¬ σ.own (c.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) ∧
      GotApart (c.base + BitVec.ofNat 64 o) n := by
  have := h.rsp
  have hb := SC.base_toNat h
  obtain ⟨hm, hnw, hno⟩ := callerObj_frame h hn hk hrsp ho hn0 hon _ (List.mem_singleton_self _)
  refine ⟨hm, hnw, ?_, fun i hi ↦ (hno i hi).1, fun l hl i hi hin ↦ ?_⟩
  · unfold Apart
    rw [hrsp, toNat_add_ofNat _ _ (by omega), BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact h.rtpre.2.2.2.2.2 l hl i hi (frame_scratch h (inFrameOf h hn0 hon hin))

/-- **A leaf writing only the frame, `res` or the output's words** keeps the blocks `start` owns. -/
theorem todo_same (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 c.k c.m0 fsz c.Out H A P g st (rtRel c.σ₀.own))
    {todo : List HeapBlock} (hb : SBase c todo st.data) {st1 : MachineState}
    {lim : List (Nat × Nat × Nat)} (hlim : limOk A lim = true)
    (hsame : ∀ a, ¬ InLim (A.envAt c.k g st.data) lim a → st1.data.dmem.get? a = st.data.dmem.get? a)
    {b : HeapBlock} (hbt : b ∈ todo) {i : Nat} (hi : i < b.2) :
    st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, ⟨σ, -, ht, -⟩, -⟩ := hb
  exact hsame _ fun hl ↦ (writable_lim h h.got hrs hA.fixed hlim hl).1.not_fresh ((ht.2 b hbt).2.1 i hi)

/-- A mapped word is the word `wordOf` reads. -/
theorem wordEq {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) :
    word d a = BitVec.ofNat 64 (wordOf d a 8) := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? d a 8 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast,
    LibcWitness.wordOf_eq_ofBytes]

theorem outpWords (h : SHyp c) {a : BitVec 64} (ha : InRange (at' c.outp 16) 16 a) :
    InRange c.outp 32 a := by
  obtain ⟨-, hnw, -⟩ := h.objs (c.outp, 32) (by simp [SC.outp])
  have hnw' : c.outp.toNat + 32 ≤ 2 ^ 64 := hnw
  unfold at' at ha
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at ha
  rw [inRange_iff (show NoWrap c.outp 32 from hnw')]
  omega

/-- **A read-only region's bytes** (`startRo`) at a cut past phase A: as at the entry, where they
were data memory. -/
theorem staticKept (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {r : BitVec 64 × Nat} (hro : r ∈ startRo) {i : Nat} (hi : i < r.2)
    (hm : (c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome) :
    s.data.dmem.get? (r.1 + BitVec.ofNat 64 i) = c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := by
  have hr : r ∈ staticRegions := by simp [staticRegions, hro]
  obtain ⟨-, -, hreg, hown⟩ := h.statics
  obtain ⟨-, -, hx⟩ := hreg r (List.mem_append_left _ hr)
  obtain ⟨hstk, hobj⟩ := hx i hi
  have hs : ¬ scratchRet c.m0 (c.S + fsz) (r.1 + BitVec.ofNat 64 i) := hstk
  refine hA.frame _ fun hx' ↦ ?_
  rcases hx' with hd | hH | hO | hU
  · rw [hdirty] at hd
    rcases dirty0_final h hrs hA.fixed hd with hs' | hw | hw
    · exact hs (inRange_mono hs' (by omega))
    · exact hobj (c.res, 296) List.mem_cons_self hw
    · rcases hw with hw | hw
      · exact hobj (c.outp, 32) (List.mem_cons_of_mem _ List.mem_cons_self) (outpWords h hw)
      · exact (h.sm _ hw).2.2.2.2.2.2 r hro (inRange_ofs _ hi)
  · exact hH
  · rcases hO with hO | hO | hO
    · exact (hown r (List.mem_append_left _ hr)).2 i hi hO
    · exact hs ((stack_scratch h).mp (below_stack h hO))
    · exact (h.sm _ hO).2.2.2.2.2.2 r hro (inRange_ofs _ hi)
  · unfold Unm at hU
    rw [Option.isNone_iff_eq_none.mp hU] at hm
    cases hm

/-- A static region's byte is in none of a leaf's writes (`limOk`). -/
theorem staticNotLim (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (hlim : limOk A lim = true) {r : BitVec 64 × Nat} (hr : r ∈ staticRegions) {i : Nat}
    (hi : i < r.2) : ¬ InLim (A.env g d ret) lim (r.1 + BitVec.ofNat 64 i) := fun hl ↦ by
  obtain ⟨-, -, hreg, -⟩ := h.statics
  obtain ⟨-, -, hx⟩ := hreg r (List.mem_append_left _ hr)
  obtain ⟨hstk, hobj⟩ := hx i hi
  have := h.rsp
  have hbt := SC.base_toNat h
  rcases lim_cases h hrs hfx hlim hl with ⟨t, ht, he⟩ | ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · refine hstk ?_
    show scratchRet c.m0 (c.S + fsz) _
    rw [← stack_scratch h, he, inRange_iff (by rw [low_toNat h]; omega), low_toNat h,
      toNat_add_ofNat _ _ (by omega), hbt]
    omega
  · obtain ⟨-, hnw, -⟩ := h.objs (c.res, 296) (by simp [SC.res])
    exact hobj (c.res, 296) List.mem_cons_self (he ▸ inRange_of hnw ht)
  · obtain ⟨-, hnw, -⟩ := h.objs (c.outp, 32) (by simp [SC.outp])
    exact hobj (c.outp, 32) (List.mem_cons_of_mem _ List.mem_cons_self)
      (he ▸ inRange_of hnw (show 16 + t < 32 by omega))

/-- **`from_utf8`'s width table at a call's leaf** of a cut past phase A, RSP the frame's base:
its bytes as at the entry, apart from the callee's stack. -/
theorem utf8At (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {todo : List HeapBlock} (hb : SBase c todo s.data) {S : SState}
    {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hlim : limOk A lim = true)
    (hrsp : rspOf s1.data = c.base) :
    ProverAsm.Statement.TablesAt s1.data c.S [(utf8WidthLabel, utf8WidthBytes)] := by
  intro t ht
  simp only [List.mem_singleton] at ht
  subst ht
  have hro : ((Kraken.label! utf8WidthLabel).toBitVec, 256) ∈ startRo := by simp [startRo]
  have hr : ((Kraken.label! utf8WidthLabel).toBitVec, 256) ∈ staticRegions := by
    simp [staticRegions, hro]
  have hlen : utf8WidthBytes.length = 256 := by decide +kernel
  obtain ⟨hc, -⟩ := h.statics
  obtain ⟨hbytes, hal⟩ := hc.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hreg, -⟩ := h.statics
  obtain ⟨hnw, -, hx⟩ := hreg _ (List.mem_append_left _ hr)
  have hsame := (leaf_base h h.got hrs hA hm hw hlim hb).2.2
  have e : ∀ i < 256, s1.data.dmem.get? ((Kraken.label! utf8WidthLabel).toBitVec + BitVec.ofNat 64 i) =
      c.m0.dmem.get? ((Kraken.label! utf8WidthLabel).toBitVec + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hsame _ (staticNotLim h hrs hA.fixed hlim hr (i := i) hi)]
    refine staticKept h hrs hdirty hA hro hi ?_
    rw [hbytes i (by rw [hlen]; exact hi)]
    rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  refine ⟨⟨fun i hi ↦ by rw [e i (by rw [← hlen]; exact hi)]; exact hbytes i hi, hal⟩,
    fun i hi ↦ ?_, by rw [hlen]; exact hnw, ?_⟩
  · rw [e i (by rw [← hlen]; exact hi), hbytes i hi]
    rfl
  · rw [hlen]
    unfold ProverAsm.Statement.stackOf
    rw [hrsp]
    have hsb : (c.base - BitVec.ofNat 64 c.S).toNat = c.base.toNat - c.S := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    refine apart_of_bytes hnw (by unfold NoWrap; omega) (by decide) (by omega) fun i hi hin ↦ ?_
    obtain ⟨t, ht, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hnw hin
    refine (hx t ht).1 ?_
    show scratchRet c.m0 (c.S + fsz) _
    rw [← he, ← stack_scratch h]
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), hsb]
    omega

/-- **A born region `6` in a block `start` owns, new at a cut** past phase A whose base regions
are `A`'s: data memory, not wrapping, apart from the base regions, the outer memory or memory the
entry did not map. -/
theorem fresh2_todo (h : SHyp c) {A B : Cut2} (hrsA : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 fsz c.Out H A P g st (rtRel c.σ₀.own)) (hrsB : B.rs.take 6 = baseRs) (hlen : B.rs.length = 7)
    (hborn : 6 ∈ B.born) {g' : Nat → BitVec 64} (hg' : ∀ k, k < 20 → g' k = g k) {d : MachineData}
    {todo : List HeapBlock} (hb : SBase c todo d) {b : BitVec 64} {n : Nat}
    (h6 : (B.regions g')[6]? = some (b, n)) (hn : 0 < n) (hnw : NoWrap b n)
    (hin : ∀ i < n, InTodo todo (b + BitVec.ofNat 64 i)) :
    Fresh2 c.m0 d c.Out B g' 6 := by
  obtain ⟨-, ⟨σ, hnow, ht, -⟩, -⟩ := hb
  have hf : ∀ i < n, c.rc.Fresh (b + BitVec.ofNat 64 i) ∧ (d.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
    fun i hi ↦ ⟨(inTodo_facts hnow (TodoOk.self ht) (hin i hi)).2.2.1,
      (inTodo_facts hnow (TodoOk.self ht) (hin i hi)).2.2.2⟩
  intro r hr b' n' hb'
  have hr6 : r = 6 := by
    by_contra hne
    rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb'
    cases hb'
  subst hr6
  rw [h6] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  refine ⟨fun i hi ↦ (hf i hi).2, hnw, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun hnb ↦ absurd hborn hnb,
    fun _ i hi ↦ ?_⟩
  · have hr2 : r2 < 6 := by
      by_contra hge
      have : r2 < 7 := by
        by_contra h7
        rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb2
        cases hb2
      omega
    -- `B`'s base region `r2` is `A`'s.
    have hbA : (A.envAt c.k g st.data).regions[r2]? = some (b2, n2) := by
      show (A.regions g)[r2]? = _
      rw [base_region hrsA hr2, ← hb2, base_region hrsB hr2]
      interval_cases r2 <;> simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some] <;> rw [hg' _ (by decide)]
    have hnw2 := hA.wf.1 r2 b2 n2 hbA
    have hn2 : 0 < n2 := by
      rw [base_region hrsB hr2] at hb2
      interval_cases r2 <;> simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2 <;> omega
    refine apart_of_bytes hnw hnw2 hn hn2 fun i hi hin' ↦ ?_
    obtain ⟨t, ht', he⟩ := ProverX64V3Clmul.Shim.inRange_exists hnw hin'
    exact (held_base h hrsA hlab hA hr2 hbA hi).not_fresh (he ▸ (hf t ht').1)
  · rcases (hf i hi).1 with ho | hu
    · exact .inl (.inl ho)
    · exact .inr (Option.isNone_iff_eq_none.mp hu)

/-- **A read-only region `6` of the input's areas, new at a cut** past phase A: data memory, not
wrapping, apart from the frame, `res` and the output, none of the outer memory. -/
theorem fresh2_R (h : SHyp c) {B : Cut2} (hrs : B.rs.take 6 = baseRs) (hlen : B.rs.length = 7)
    (hro : 6 ∈ B.ro) (hro' : 2 ∈ B.ro ∧ 4 ∈ B.ro ∧ 5 ∈ B.ro) (hborn : 6 ∉ B.born)
    {g' : Nat → BitVec 64} (hfx : Fixed c.m0 fsz g')
    {d : MachineData} (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) {b : BitVec 64} {n : Nat}
    (h6 : (B.regions g')[6]? = some (b, n)) (hn : 0 < n) (hnw : NoWrap b n)
    (hR : ∀ i < n, c.R (b + BitVec.ofNat 64 i) ∧ (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome) :
    Fresh2 c.m0 d c.Out B g' 6 := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  have hnwF : NoWrap c.base (fsz + 8) := by unfold NoWrap; omega
  -- No byte of the region is the frame's, `res`' or the output's.
  have hoff : ∀ {b2 : BitVec 64} {n2 : Nat}, NoWrap b2 n2 → 0 < n2 →
      (∀ p, InRange b2 n2 p → c.R p → False) → Apart b n b2 n2 := fun hnw2 hn2 hx ↦
    apart_of_bytes hnw hnw2 hn hn2 fun i hi hin ↦ by
      obtain ⟨j, hj, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hnw hin
      exact hx _ (inRange_of hnw2 hi) (he ▸ (hR j hj).1)
  intro r hr b' n' hb'
  have hr6 : r = 6 := by
    by_contra hne
    rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb'
    cases hb'
  subst hr6
  rw [h6] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  refine ⟨fun i hi ↦ hk.getRt (h.areas _ (hR i hi).1).1 (hR i hi).2, hnw, fun r2 b2 n2 hne hb2 hro'' ↦ ?_, fun _ i hi hout ↦ ?_,
    fun hb ↦ absurd hb hborn⟩
  · have hr2 : r2 < 6 := by
      by_contra hge
      have : r2 < 7 := by
        by_contra h7
        rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb2
        cases hb2
      omega
    rw [base_region hrs hr2] at hb2
    rcases hro'' with h' | h'
    · exact absurd hro h'
    interval_cases r2 <;> simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
    · rw [hfx.base_eq]
      exact hoff hnwF (by decide) fun p hp hRp ↦ (h.areas p hRp).2.1 (frame_scratch h hp)
    · rw [hfx.regs .rdi]
      exact hoff (nw_res h) (by decide) fun p hp hRp ↦ (h.areas p hRp).2.2.1 hp
    · exact absurd hro'.1 h'
    · rw [hfx.regs .rdx]
      exact hoff (nw_outp h) (by decide) fun p hp hRp ↦ (h.areas p hRp).2.2.2 hp
    · exact absurd hro'.2.1 h'
    · exact absurd hro'.2.2 h'
  · obtain ⟨hRp, -⟩ := hR i hi
    rcases hout with ho | hb | hsm
    · exact (h.areas _ hRp).1 ho
    · exact (h.areas _ hRp).2.1 ((stack_scratch h).mp (below_stack h hb))
    · exact (h.sm _ hsm).2.2.2.2.1 hRp

end

/-! ## Ghosts and conditions at a leaf -/

theorem gOfN [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat}
    (h : σ.lookup j = none) : gOf σ env j = env.vars j := by
  show (sv σ j).eval env = _
  unfold sv
  rw [h]
  rfl

theorem gOfS [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} {x : Sym}
    (h : σ.lookup j = some x) : gOf σ env j = x.eval env := by
  show (sv σ j).eval env = _
  unfold sv
  rw [h]
  rfl

theorem gCsv [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {env : Env} {d : MachineData} {j : Nat}
    (h1 : res.find? (fun q ↦ q.2 == j) = none) (h2 : resM.find? (fun q ↦ q.2.2 == j) = none) :
    gC σ res resM env d j = (sv σ j).eval env := by
  unfold gC
  rw [h1]
  simp only
  rw [h2]

theorem condUlt [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.cmp .ult .W64 a b).eval env = true) : BitVec.ult (a.eval env) (b.eval env) = true := by
  simpa [SBool.eval, CmpOp.apply] using h

theorem condEq [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.not (SBool.cmp .eq .W64 a b)).eval env = false) : a.eval env = b.eval env := by
  simpa [SBool.eval, CmpOp.apply] using h

theorem condNe [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.not (SBool.cmp .eq .W64 a b)).eval env = true) : a.eval env ≠ b.eval env := by
  simpa [SBool.eval, CmpOp.apply] using h

theorem lookupNone {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, j ≠ q.1) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨k, v⟩ := q
    have hk : j ≠ k := h (k, v) List.mem_cons_self
    simp only [List.lookup, beq_false_of_ne hk]
    exact ih fun q' h' ↦ h q' (List.mem_cons_of_mem _ h')

/-- A ghost's test against `0`. -/
theorem cnd0 [Kraken.Labels] {env : Env} {j : Nat} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval env = b) : env.vars j = 0#64 ↔ b = true := by
  rw [ev_eqlit0] at h
  rw [← h]
  exact decide_eq_true_iff.symm

/-- A ghost's test against `0`, negated. -/
theorem cnd0n [Kraken.Labels] {env : Env} {j : Nat} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.var j) (.lit 0)).not.eval env = b) :
    env.vars j = 0#64 ↔ b = false := by
  rw [ev_not, ev_eqlit0] at h
  rw [← h]
  simp only [Bool.not_eq_false', decide_eq_true_iff]
  rfl

/-! ## A word in two halves -/

theorem byteOf_trunc32 (x : BitVec 64) {t : Nat} (ht : t < 4) :
    byteOf (BitVec.ofNat 64 (x.toNat % 2 ^ 32)) t = byteOf x t := by
  unfold byteOf
  have hlt : x.toNat % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  interval_cases t <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.reducePow, Nat.reduceMul] <;> omega

theorem byteOf_shr32 (x : BitVec 64) (t : Nat) :
    byteOf (BitVec.ofNat 64 (x.toNat / 2 ^ 32)) t = byteOf x (t + 4) := by
  unfold byteOf
  have hlt : x.toNat / 2 ^ 32 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3
  omega


theorem ev_trunc32 [Kraken.Labels] (env : Env) (v : Sym) :
    (Sym.un .trunc .W32 v).eval env = BitVec.ofNat 64 ((v.eval env).toNat % 2 ^ 32) := by
  show UnOp.apply .trunc .W32 (v.eval env) = _
  apply BitVec.eq_of_toNat_eq
  have hlt : (v.eval env).toNat % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  show (ext .W32 (low .W32 (v.eval env))).toNat = _
  rw [toNat_ext, toNat_low]

theorem ev_shrw32 [Kraken.Labels] (env : Env) (v : Sym) :
    (Sym.bin .shr .W64 v (.lit 32)).eval env = BitVec.ofNat 64 ((v.eval env).toNat / 2 ^ 32) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  show BinOp.apply .shr .W64 (v.eval env) (BitVec.ofNat 64 32) = _
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  have hlt : (v.eval env).toNat / 2 ^ 32 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (v.eval env).isLt
  change ((v.eval env) >>> 32).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]

/-- **A word from its halves**: the low half's four bytes (a 32-bit truncation) and the high
half's (the word shifted right by `32`, truncated) are the word's eight. -/
theorem halves_bytes [Kraken.Labels] (env : Env) {d : DataMem} {a : BitVec 64} {v : Sym}
    (hlo : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) =
      some (byteOf ((Sym.un .trunc .W32 v).eval env) i))
    (hhi : ∀ i < 4, d.get? (a + BitVec.ofNat 64 (4 + i)) =
      some (byteOf ((Sym.un .trunc .W32 (.bin .shr .W64 v (.lit 32))).eval env) i)) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (v.eval env) i) := by
  intro i hi
  by_cases h4 : i < 4
  · rw [hlo i h4, ev_trunc32, byteOf_trunc32 _ h4]
  · have := hhi (i - 4) (by omega)
    rw [show 4 + (i - 4) = i by omega, ev_trunc32, ev_shrw32, byteOf_trunc32 _ (by omega),
      byteOf_shr32, show i - 4 + 4 = i by omega] at this
    exact this


theorem wordBytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : wordOf d a 8 = x.toNat :=
  (LibcWitness.wordAt_of_byteOf (d := d) (a := a) (x := x) fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact h i hi).2

/-- **A word a leaf wrote** in region `r` at `o`: the memory's `fieldOf`. -/
theorem written_word [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r : Nat} {b : BitVec 64} {n o : Nat} {v : Sym}
    (hb : env.regions[r]? = some (b, n)) (hon : o + 8 ≤ n)
    (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    fieldOf m.dmem (b + BitVec.ofNat 64 o) 0 = (v.eval env).toNat := by
  unfold fieldOf
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine wordBytes fun i hi ↦ ?_
  rw [addr_add, hm.mem r b n hb (o + i) (by omega)]
  unfold memByte
  rw [hw i hi]

/-- Adding `-8` (its 64-bit pattern) to `8 k`, `k ≥ 1`. -/
theorem addNeg8 {k : Nat} (hk : 1 ≤ k) (hk' : 8 * k < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (BitVec.ofNat 64 (8 * k)) =
      BitVec.ofNat 64 (8 * (k - 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h8 : (18446744073709551608 : Nat) = 2 ^ 64 - 8 := by decide
  rw [h8]
  generalize hN : (2 : Nat) ^ 64 = N at hk' ⊢
  rw [show N - 8 + 8 * k = N + 8 * (k - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
end

end ProverX64V3Clmul.Shim.StartK
